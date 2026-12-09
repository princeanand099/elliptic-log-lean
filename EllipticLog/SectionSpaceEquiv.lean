import ChallengeDefs
import EllipticLog.ShortWeierstrassReduction
import EllipticLog.GridDataAssembly
import EllipticLog.ConcreteEvalAndRowExpansion
import EllipticLog.OriginPeriodEval
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.InvariantFrame

/-!
# Clean Two-Way Short Weierstrass Dichotomy and Section Space Compatibility

This module provides two concrete, zero-`sorry` bridges connecting the public hypotheses of
`Challenge.thm_cm` / `Challenge.thm_general`, the geometric polar section space
`EllipticCurveInequality.polarSectionSubmodule`, and the concrete evaluation pipelines
`ConcreteEvalAndRowExpansion.concreteEvFormal` and `OriginPeriodEval.originEvFormal`:

1. **Two-Way Reduction Dichotomy (`short_weierstrass_dichotomy_cm`,
   `short_weierstrass_dichotomy_general`)**:
   - Routes period/torsion cases directly to `OriginPeriodEval.OriginPeriodGridPackage`
     (`x0 = 0`, zero `Y₀ ∈ F` obstruction).
   - Routes non-torsion cases directly to `GridDataAssembly.EllipticGridPackage` with `pkg.x0 = 0`.
2. **Section Space & Evaluation Map Compatibility (`polarToConcrete`,
   `polarSection_to_concreteSection`, `concreteEvFormal_comp_polarToConcrete`,
   `originEvFormal_comp_polarToConcrete`)**:
   - Constructs the explicit `ℂ`-linear embedding
     `polarToConcrete : polarSectionSubmodule A B w₀_pol hw₀_pol wR H →ₗ[ℂ] ConcreteSectionSpace m d_H wR hwR H`
     (together with its `3 * w₀` specialization `polarSection_to_concreteSection`), proving
     injectivity whenever `w₀_pol * (2 * a₀ + 3 * b) ≤ H → a₀ + b ≤ d_H`.
   - Proves exact commutation with both `ConcreteEvalAndRowExpansion.concreteEvFormal` and
     `OriginPeriodEval.originEvFormal`, so surjectivity of formal jet evaluation on
     `polarSectionSubmodule` immediately implies `Function.Surjective concreteEvFormal` and
     `Function.Surjective originEvFormal`.
-/

namespace EllipticLog.SectionSpaceEquiv

open Finset BigOperators Complex Filter Topology
open scoped Classical
open EllipticLog.TruncatedEvalMap
open EllipticLog.InvariantFrame
open EllipticLog.SimplexAsymptotics
open EllipticLog.EllipticCurveInequality
open EllipticLog.GridDataAssembly
open EllipticLog.ConcreteEvalAndRowExpansion
open EllipticLog.OriginPeriodEval

noncomputable section

/-! ## Section 1: Two-Way Reduction Dichotomy (`OriginPeriodEval` vs. `x0 = 0` Non-Torsion) -/

section ReductionDichotomy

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
  exact GridDataAssembly.four_A_cubed_add_27_B_sq_ne_zero A B L hg₂ hg₃ h1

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
      ((GridDataAssembly.weierstrassP_eq_iff L hu hv).mp hPeq).resolve_left huv
    have hP'eq : L.derivWeierstrassP u = L.derivWeierstrassP v := by
      have := L.derivWeierstrassP_add_coe v ⟨u - v, hdiff⟩
      simpa [add_sub_cancel] using this
    have hy_eq : y₁ = y₂ := ι.injective (by rw [hy₁, hy₂, hP'eq])
    have h2v : 2 * v ∉ L.lattice := by
      intro hmem
      have hsum : (u - v) + 2 * v ∈ L.lattice := L.lattice.add_mem hdiff hmem
      have : (u - v) + 2 * v = u + v := by ring
      rw [this] at hsum; exact huv hsum
    have hP'v_ne : L.derivWeierstrassP v ≠ 0 :=
      mt (GridDataAssembly.derivWeierstrassP_eq_zero_iff L hv).mp h2v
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
    have hdup := GridDataAssembly.weierstrassP_two_mul L A hg₂ hv h2v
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

private lemma naiveHeight_nonneg {K : Type*} [Field K] [DecidableEq K]
    [Height.AdmissibleAbsValues K]
    {W : WeierstrassCurve.Affine K} (P : W.Point) :
    0 ≤ P.naiveHeight := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  exact Height.zero_le_logHeight₁ _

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
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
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

/-- Non-CM non-torsion `EllipticGridPackage` with explicit `pkg.x0 = 0` witness. -/
theorem gridPackage_nonCM_nontors_x0_zero (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (u : ℝ) (hu_nontors : ∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice)
    (x_P y_P : ℚ) (hx_P : (x_P : ℂ) = L.weierstrassP u)
    (hy_P : (y_P : ℂ) = L.derivWeierstrassP u / 2) :
    ∃ pkg : GridDataAssembly.EllipticGridPackage A B L u 2, pkg.F = ⊥ ∧ pkg.x0 = 0 := by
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
      exact h2nu ((GridDataAssembly.derivWeierstrassP_eq_zero_iff L (hlat n hn le_rfl)).mp hP'0)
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
        rcases (GridDataAssembly.weierstrassP_eq_iff L hju hku).mp heq with hp | hm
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
  }, rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- CM non-torsion `EllipticGridPackage` with explicit `pkg.x0 = 0` witness. -/
theorem gridPackage_CM_nontors_x0_zero (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F)
    (α : ℂ) (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℝ) (hu_nontors : ∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice)
    (x_P y_P : F) (hx_P : (x_P : ℂ) = L.weierstrassP u)
    (hy_P : (y_P : ℂ) = L.derivWeierstrassP u / 2) :
    ∃ pkg : GridDataAssembly.EllipticGridPackage A B L u 1, pkg.F = F ∧ pkg.x0 = 0 := by
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF.1]; norm_num)
  have : NumberField F := {}
  have : (CMRationality.shortWeierstrassCurve F A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic F.subtype A B L hg₂ hg₃
  have : (CMRationality.shortWeierstrassCurve F A B).toAffine.IsElliptic := inferInstance
  have hα_int : IsIntegral ℤ α := GridDataAssembly.isIntegral_of_preserves_lattice L hαL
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
      exact h2z_not ((GridDataAssembly.derivWeierstrassP_eq_zero_iff L hz_not).mp hP'0)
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
        rcases (GridDataAssembly.weierstrassP_eq_iff L hz₁ hz₂).mp heq with hp | hm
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
  }, rfl, rfl⟩

/-- **Clean Two-Way CM Reduction Dichotomy (`short_weierstrass_dichotomy_cm`):**
Given the exact hypotheses of `Challenge.thm_cm`, produces an integral short Weierstrass model
`(A, B, L)` with `L.g₂ = -4 A`, `L.g₃ = -4 B`, and nonzero `c : ℚ`, routing period/torsion cases
to `OriginPeriodEval.OriginPeriodGridPackage` (`x0 = 0`, zero `Y₀ ∈ F` obstruction) and non-torsion
cases to `GridDataAssembly.EllipticGridPackage` with `pkg.x0 = 0`. -/
theorem short_weierstrass_dichotomy_cm
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (F : Subfield ℂ) (hCM : HasCMBy E F)
    (ω : RationalInvariantDifferential)
    (P : (E.baseChange F).toAffine.Point)
    (u : ℝ) (_hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex F.subtype P)) :
    ∃ (A B : ℤ) (L : PeriodPair) (c : ℚ),
      c ≠ 0 ∧ L.g₂ = -4 * (A : ℂ) ∧ L.g₃ = -4 * (B : ℂ) ∧
      (Nonempty (OriginPeriodEval.OriginPeriodGridPackage A B L ((c : ℝ) * u) 1) ∨
        ∃ pkg : GridDataAssembly.EllipticGridPackage A B L ((c : ℝ) * u) 1, pkg.x0 = 0) := by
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
  · -- Period / torsion branch → `OriginPeriodEval.OriginPeriodGridPackage`
    have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu_eq : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by
      dsimp [c, u']
      push_cast
      ring
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      rw [hcu_eq]
      exact hNu'
    exact ⟨A, B, L, c, hc, hg₂, hg₃,
      Or.inl ⟨OriginPeriodEval.originPeriodGridPackage_CM A B L F hF α hαF hαim hαL
        ((c : ℝ) * u) hcu_lat⟩⟩
  · -- Non-torsion branch → `GridDataAssembly.EllipticGridPackage` with `pkg.x0 = 0`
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
      obtain ⟨pkg, _, hx0⟩ :=
        gridPackage_CM_nontors_x0_zero A B L hg₂ hg₃ F hF α hαF hαim hαL
          u' hnontors x_P y_P hx_P hy_P
      exact ⟨A, B, L, c₀, hc₀, hg₂, hg₃, Or.inr ⟨pkg, hx0⟩⟩

/-- **Clean Two-Way General Reduction Dichotomy (`short_weierstrass_dichotomy_general`):**
Given the exact hypotheses of `Challenge.thm_general`, produces an integral short Weierstrass model
`(A, B, L)` with `L.g₂ = -4 A`, `L.g₃ = -4 B`, and nonzero `c : ℚ`, routing period/torsion cases
to `OriginPeriodEval.OriginPeriodGridPackage` (`x0 = 0`, zero `Y₀ ∈ F` obstruction) and non-torsion
cases to `GridDataAssembly.EllipticGridPackage` with `pkg.x0 = 0`. -/
theorem short_weierstrass_dichotomy_general
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ω : RationalInvariantDifferential)
    (P : E.toAffine.Point)
    (u : ℝ) (_hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex (Rat.castHom ℂ) P)) :
    ∃ (A B : ℤ) (L : PeriodPair) (c : ℚ),
      c ≠ 0 ∧ L.g₂ = -4 * (A : ℂ) ∧ L.g₃ = -4 * (B : ℂ) ∧
      (Nonempty (OriginPeriodEval.OriginPeriodGridPackage A B L ((c : ℝ) * u) 2) ∨
        ∃ pkg : GridDataAssembly.EllipticGridPackage A B L ((c : ℝ) * u) 2, pkg.x0 = 0) := by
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
  · -- Period / torsion branch → `OriginPeriodEval.OriginPeriodGridPackage`
    have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu_eq : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by
      dsimp [c, u']
      push_cast
      ring
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      rw [hcu_eq]
      exact hNu'
    exact ⟨A, B, L, c, hc, hg₂, hg₃,
      Or.inl ⟨OriginPeriodEval.originPeriodGridPackage_nonCM A B L ((c : ℝ) * u) hcu_lat⟩⟩
  · -- Non-torsion branch → `GridDataAssembly.EllipticGridPackage` with `pkg.x0 = 0`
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
      obtain ⟨pkg, _, hx0⟩ :=
        gridPackage_nonCM_nontors_x0_zero A B L hg₂ hg₃ u' hnontors x_P y_P hx_P hy_P
      exact ⟨A, B, L, c₀, hc₀, hg₂, hg₃, Or.inr ⟨pkg, hx0⟩⟩

end ReductionDichotomy

/-! ## Section 2: Explicit `ℂ`-Linear Map `polarToConcrete` & `polarSection_to_concreteSection` -/

section PolarToConcrete

/-- Extracts the `(a₀, b, a)` monomial coefficient of an element
`P ∈ MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)` (with `b = 0` from `.p`,
`b = 1` from `.q`, and `0` for `b ≥ 2`). -/
def polarMonomialCoeff {m : ℕ} {A B : ℂ}
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))
    (a₀ b : ℕ) (a : Fin m → ℕ) : ℂ :=
  let u := P.coeff (Finsupp.equivFunOnFinite.symm a)
  match b with
  | 0 => u.p.coeff a₀
  | 1 => u.q.coeff a₀
  | _ + 2 => 0

@[simp] lemma polarMonomialCoeff_add {m : ℕ} {A B : ℂ}
    (P Q : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))
    (a₀ b : ℕ) (a : Fin m → ℕ) :
    polarMonomialCoeff (P + Q) a₀ b a =
      polarMonomialCoeff P a₀ b a + polarMonomialCoeff Q a₀ b a := by
  unfold polarMonomialCoeff
  cases b with
  | zero => simp
  | succ b' =>
    cases b' with
    | zero => simp
    | succ _ => simp

@[simp] lemma polarMonomialCoeff_smul {m : ℕ} {A B : ℂ} (r : ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))
    (a₀ b : ℕ) (a : Fin m → ℕ) :
    polarMonomialCoeff (r • P) a₀ b a = r * polarMonomialCoeff P a₀ b a := by
  unfold polarMonomialCoeff
  have hcoeff : (r • P).coeff (Finsupp.equivFunOnFinite.symm a) =
      WeierstrassCoordRing.ofBase A B r * P.coeff (Finsupp.equivFunOnFinite.symm a) := by
    rw [MvPolynomial.coeff_smul, Algebra.smul_def]
    rfl
  rw [hcoeff]
  cases b with
  | zero => simp [WeierstrassCoordRing.ofBase]
  | succ b' =>
    cases b' with
    | zero => simp [WeierstrassCoordRing.ofBase]
    | succ _ => simp

/-- Explicit `ℂ`-linear map from `polarSectionSubmodule A B w₀_pol hw₀_pol wR H` into
`ConcreteEvalAndRowExpansion.ConcreteSectionSpace m d_H wR hwR H`, mapping each polar monomial
`x^{a₀} y^b ∏ X_i^{a_i}` (`b ∈ {0, 1}`) to its concrete coordinate `((a₀, b), a)`. -/
def polarToConcrete {m d_H : ℕ} (A B : ℂ)
    {w₀_pol : ℝ} (hw₀_pol : 0 ≤ w₀_pol)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ) :
    polarSectionSubmodule A B w₀_pol hw₀_pol wR H →ₗ[ℂ]
      ConcreteSectionSpace m d_H wR hwR H where
  toFun s c := polarMonomialCoeff s.1 (basisA0 c) (basisB c) (basisA c)
  map_add' s t := by
    ext c
    exact polarMonomialCoeff_add s.1 t.1 (basisA0 c) (basisB c) (basisA c)
  map_smul' r s := by
    ext c
    exact polarMonomialCoeff_smul r s.1 (basisA0 c) (basisB c) (basisA c)

/-- Specialization of `polarToConcrete` to the polar weight `3 * w₀` (`polarSectionSubmodule A B (3 * w₀) _ wR H`). -/
def polarSection_to_concreteSection {m d_H : ℕ} (A B : ℂ)
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ) :
    polarSectionSubmodule A B (3 * w₀) (by linarith) wR H →ₗ[ℂ]
      ConcreteSectionSpace m d_H wR hwR H :=
  polarToConcrete A B (by linarith) wR hwR H

/-- Any polar weight `w₀_pol` with `w₀ ≤ 2 * w₀_pol` guarantees `a₀ + b ≤ ⌊H / w₀⌋₊` whenever
`w₀_pol * (2 * a₀ + 3 * b) ≤ H` (`b : Fin 2`). -/
lemma degree_bound_of_two_mul_le {w₀ w₀_pol H : ℝ} (hw₀ : 0 < w₀)
    (hw_le : w₀ ≤ 2 * w₀_pol) (a₀ : ℕ) (b : Fin 2)
    (hle : w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H) :
    a₀ + b.val ≤ Nat.floor (H / w₀) := by
  have hab_nat : 2 * (a₀ + b.val) ≤ 2 * a₀ + 3 * b.val := by omega
  have hab_real : ((2 * (a₀ + b.val) : ℕ) : ℝ) ≤ ((2 * a₀ + 3 * b.val : ℕ) : ℝ) := by
    exact_mod_cast hab_nat
  have hw₀_pol_nn : 0 ≤ w₀_pol := by linarith
  have h1 : w₀ * ((a₀ + b.val : ℕ) : ℝ) ≤ H := by
    calc w₀ * ((a₀ + b.val : ℕ) : ℝ)
        ≤ (2 * w₀_pol) * ((a₀ + b.val : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hw_le (Nat.cast_nonneg _)
      _ = w₀_pol * ((2 * (a₀ + b.val) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hab_real hw₀_pol_nn
      _ ≤ H := hle
  exact Nat.le_floor ((le_div_iff₀ hw₀).mpr (by linarith))

/-- Specialization of `degree_bound_of_two_mul_le` to `w₀_pol = 3 * w₀`. -/
lemma degree_bound_of_three_mul {w₀ H : ℝ} (hw₀ : 0 < w₀) (a₀ : ℕ) (b : Fin 2)
    (hle : (3 * w₀) * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H) :
    a₀ + b.val ≤ Nat.floor (H / w₀) :=
  degree_bound_of_two_mul_le hw₀ (by linarith) a₀ b hle

/-- Every nonzero term of `s ∈ polarSectionSubmodule A B w₀_pol hw₀_pol.le wR H` has
affine exponent in `weightedSimplex wR hwR H` and elliptic exponents `(a₀, b)` satisfying
`a₀ + b ≤ d_H`. -/
lemma polarSection_support_bounds {m d_H : ℕ} {A B : ℂ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (s : polarSectionSubmodule A B w₀_pol hw₀_pol.le wR H)
    {d : Fin m →₀ ℕ} (hd : d ∈ s.1.support) :
    Finsupp.equivFunOnFinite d ∈ weightedSimplex wR hwR H ∧
    (∀ a₀ ∈ (s.1.coeff d).p.support, a₀ ≤ d_H) ∧
    (∀ a₀ ∈ (s.1.coeff d).q.support, a₀ + 1 ≤ d_H) := by
  have hne : s.1.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hwt := s.2 d hne
  have hsum_nn : 0 ≤ ∑ i : Fin m, wR i * (d i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hwR i).le (Nat.cast_nonneg _)
  have hpol_nn : 0 ≤ w₀_pol * (WeierstrassCoordRing.polarWeight (s.1.coeff d) : ℝ) :=
    mul_nonneg hw₀_pol.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_weightedSimplex hH]
    have hsum_eq : ∑ i : Fin m, wR i * ((Finsupp.equivFunOnFinite d) i : ℝ) =
        ∑ i : Fin m, wR i * (d i : ℝ) := rfl
    rw [hsum_eq]
    linarith
  · intro a₀ ha₀
    have hle_deg : a₀ ≤ (s.1.coeff d).p.natDegree :=
      Polynomial.le_natDegree_of_mem_supp a₀ ha₀
    have hle_pw : 2 * a₀ ≤ WeierstrassCoordRing.polarWeight (s.1.coeff d) := by
      unfold WeierstrassCoordRing.polarWeight
      exact le_trans (Nat.mul_le_mul_left 2 hle_deg) (le_max_left _ _)
    have hle_H : w₀_pol * ((2 * a₀ + 3 * (0 : Fin 2).val : ℕ) : ℝ) ≤ H := by
      have h1 : ((2 * a₀ + 3 * (0 : Fin 2).val : ℕ) : ℝ) ≤
          (WeierstrassCoordRing.polarWeight (s.1.coeff d) : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ).mpr hle_pw)
      nlinarith
    simpa using hd_H a₀ 0 hle_H
  · intro a₀ ha₀
    have hq_ne : (s.1.coeff d).q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.support_zero] at ha₀
      exact Finset.notMem_empty a₀ ha₀
    have hle_deg : a₀ ≤ (s.1.coeff d).q.natDegree :=
      Polynomial.le_natDegree_of_mem_supp a₀ ha₀
    have hle_pw : 2 * a₀ + 3 ≤ WeierstrassCoordRing.polarWeight (s.1.coeff d) := by
      unfold WeierstrassCoordRing.polarWeight
      have h1 : 2 * a₀ + 3 ≤ 2 * (s.1.coeff d).q.natDegree + 3 := by omega
      exact le_trans h1 (by simp [hq_ne])
    have hle_H : w₀_pol * ((2 * a₀ + 3 * (1 : Fin 2).val : ℕ) : ℝ) ≤ H := by
      have h1 : ((2 * a₀ + 3 * (1 : Fin 2).val : ℕ) : ℝ) ≤
          (WeierstrassCoordRing.polarWeight (s.1.coeff d) : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ).mpr hle_pw)
      nlinarith
    simpa using hd_H a₀ 1 hle_H

/-- `polarToConcrete` is injective whenever every polar monomial of weight `≤ H` has `a₀ + b ≤ d_H`. -/
theorem polarToConcrete_injective {m d_H : ℕ} (A B : ℂ)
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H) :
    Function.Injective (polarToConcrete (d_H := d_H) A B hw₀_pol.le wR hwR H) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  change s.1.coeff d = 0
  by_cases hd : d ∈ s.1.support
  · obtain ⟨ha_mem, hp_deg, hq_deg⟩ :=
      polarSection_support_bounds hw₀_pol hH wR hwR hd_H s hd
    apply WeierstrassCoordRing.ext
    · ext a₀
      rw [WeierstrassCoordRing.zero_p, Polynomial.coeff_zero]
      by_cases ha₀ : a₀ ∈ (s.1.coeff d).p.support
      · have hle : a₀ ≤ d_H := hp_deg a₀ ha₀
        have hc_mem : ((a₀, 0), Finsupp.equivFunOnFinite d) ∈ concreteBasisFinset m d_H wR hwR H := by
          unfold concreteBasisFinset
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_range]
          dsimp only
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha_mem⟩
        have h0 := congrFun hs ⟨((a₀, 0), Finsupp.equivFunOnFinite d), hc_mem⟩
        simpa [polarToConcrete, polarMonomialCoeff, basisA0, basisB, basisA] using h0
      · exact Polynomial.notMem_support_iff.mp ha₀
    · ext a₀
      rw [WeierstrassCoordRing.zero_q, Polynomial.coeff_zero]
      by_cases ha₀ : a₀ ∈ (s.1.coeff d).q.support
      · have hle : a₀ + 1 ≤ d_H := hq_deg a₀ ha₀
        have hc_mem : ((a₀, 1), Finsupp.equivFunOnFinite d) ∈ concreteBasisFinset m d_H wR hwR H := by
          unfold concreteBasisFinset
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_range]
          dsimp only
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ha_mem⟩
        have h0 := congrFun hs ⟨((a₀, 1), Finsupp.equivFunOnFinite d), hc_mem⟩
        simpa [polarToConcrete, polarMonomialCoeff, basisA0, basisB, basisA] using h0
      · exact Polynomial.notMem_support_iff.mp ha₀
  · exact MvPolynomial.notMem_support_iff.mp hd

/-- Image of a polar basis element `polarBasisElem A B a (a₀, b)` under `polarToConcrete` is the
corresponding standard basis vector `concreteBasis c`. -/
theorem polarToConcrete_polarBasisElem {m d_H : ℕ} (A B : ℂ)
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (idx : {s // s ∈ polarSectionIndexSet w₀_pol wR hwR H})
    (hc_mem : ((idx.1.2.1, idx.1.2.2.val), idx.1.1) ∈ concreteBasisFinset m d_H wR hwR H) :
    polarToConcrete (d_H := d_H) A B hw₀_pol.le wR hwR H
      ⟨polarBasisElem A B idx.1.1 idx.1.2,
        polarBasisElem_mem_polarSectionSubmodule A B hw₀_pol hwR hH idx⟩ =
      concreteBasis ⟨((idx.1.2.1, idx.1.2.2.val), idx.1.1), hc_mem⟩ := by
  ext c
  change polarMonomialCoeff (polarBasisElem A B idx.1.1 idx.1.2)
      (basisA0 c) (basisB c) (basisA c) =
    Pi.single (M := fun _ : ConcreteBasisIdx m d_H wR hwR H => ℂ)
      ⟨((idx.1.2.1, idx.1.2.2.val), idx.1.1), hc_mem⟩ (1 : ℂ) c
  unfold polarMonomialCoeff polarBasisElem
  rw [MvPolynomial.coeff_monomial]
  rcases c with ⟨⟨⟨a₀, b⟩, a⟩, hc⟩
  rcases idx with ⟨⟨a', ⟨a₀', b'⟩⟩, hidx⟩
  dsimp only [basisA0, basisB, basisA]
  by_cases ha : a' = a
  · subst ha
    simp only [↓reduceIte]
    fin_cases b'
    · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte]
      cases b with
      | zero =>
        simp only [Polynomial.coeff_X_pow]
        by_cases ha₀ : a₀ = a₀'
        · subst ha₀; simp
        · have hne : (⟨((a₀, 0), a'), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
              ⟨((a₀', 0), a'), hc_mem⟩ := by
            intro h
            have h1 := congrArg (fun x => x.1.1.1) h
            exact ha₀ h1
          simp [ha₀]
      | succ b₁ =>
        have hne : (⟨((a₀, b₁ + 1), a'), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
            ⟨((a₀', 0), a'), hc_mem⟩ := by
          intro h
          have h1 := congrArg (fun x => x.1.1.2) h
          exact Nat.succ_ne_zero b₁ h1
        rw [Pi.single_eq_of_ne hne]
        cases b₁ <;> simp
    · simp only [Fin.mk_one, Fin.val_one, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
      cases b with
      | zero =>
        have hne : (⟨((a₀, 0), a'), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
            ⟨((a₀', 1), a'), hc_mem⟩ := by
          intro h
          have h1 := congrArg (fun x => x.1.1.2) h
          exact Nat.zero_ne_one h1
        simp
      | succ b₁ =>
        cases b₁ with
        | zero =>
          simp only [Polynomial.coeff_X_pow]
          by_cases ha₀ : a₀ = a₀'
          · subst ha₀; simp
          · have hne : (⟨((a₀, 1), a'), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
                ⟨((a₀', 1), a'), hc_mem⟩ := by
              intro h
              have h1 := congrArg (fun x => x.1.1.1) h
              exact ha₀ h1
            simp [ha₀]
        | succ b₂ =>
          have hne : (⟨((a₀, b₂ + 2), a'), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
              ⟨((a₀', 1), a'), hc_mem⟩ := by
            intro h
            have h1 := congrArg (fun x => x.1.1.2) h
            dsimp only at h1
            omega
          simp
  · have hne_fs : Finsupp.equivFunOnFinite.symm a' ≠ Finsupp.equivFunOnFinite.symm a :=
      fun h => ha (Finsupp.equivFunOnFinite.symm.injective h)
    have hne : (⟨((a₀, b), a), hc⟩ : ConcreteBasisIdx m d_H wR hwR H) ≠
        ⟨((a₀', b'.val), a'), hc_mem⟩ := by
      intro h
      have h1 := congrArg (fun x => x.1.2) h
      exact ha h1.symm
    simp only [hne_fs, ↓reduceIte, Pi.single_eq_of_ne hne]
    cases b with
    | zero => simp
    | succ b₁ => cases b₁ <;> simp

end PolarToConcrete

/-! ## Section 3: Formal Evaluation Map Compatibility & Surjectivity Transfer -/

section EvalCompatibility

/-- Unified algebraic identity: summing `polarToConcrete s c • (C (F a₀ b) * G a)` over
`c : ConcreteBasisIdx` reproduces the `MvPolynomial (Fin m) (PowerSeries ℂ)` expansion of
`s ∈ polarSectionSubmodule`. -/
theorem sum_polarToConcrete_mvPoly_eq {m d_H : ℕ} {A B : ℂ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (F : ℕ → ℕ → PowerSeries ℂ)
    (G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ))
    (s : polarSectionSubmodule A B w₀_pol hw₀_pol.le wR H) :
    (∑ c : ConcreteBasisIdx m d_H wR hwR H,
        MvPolynomial.C (PowerSeries.C (polarToConcrete (d_H := d_H) A B hw₀_pol.le wR hwR H s c) *
          F (basisA0 c) (basisB c)) *
        G (Finsupp.equivFunOnFinite.symm (basisA c))) =
      ∑ d ∈ s.1.support,
        MvPolynomial.C
          ((∑ a₀ ∈ (s.1.coeff d).p.support,
              PowerSeries.C ((s.1.coeff d).p.coeff a₀) * F a₀ 0) +
           (∑ a₀ ∈ (s.1.coeff d).q.support,
              PowerSeries.C ((s.1.coeff d).q.coeff a₀) * F a₀ 1)) *
        G d := by
  let AB : Finset (ℕ × ℕ) :=
    (Finset.range (d_H + 1) ×ˢ Finset.range (d_H + 1)).filter (fun p => p.1 + p.2 ≤ d_H)
  have h1 :
      (∑ c : ConcreteBasisIdx m d_H wR hwR H,
          MvPolynomial.C (PowerSeries.C (polarToConcrete (d_H := d_H) A B hw₀_pol.le wR hwR H s c) *
            F (basisA0 c) (basisB c)) *
          G (Finsupp.equivFunOnFinite.symm (basisA c))) =
      ∑ a ∈ weightedSimplex wR hwR H,
        MvPolynomial.C
          (∑ ab ∈ AB, PowerSeries.C (polarMonomialCoeff s.1 ab.1 ab.2 a) * F ab.1 ab.2) *
        G (Finsupp.equivFunOnFinite.symm a) := by
    change ∑ c : {x // x ∈ concreteBasisFinset m d_H wR hwR H},
        MvPolynomial.C (PowerSeries.C (polarMonomialCoeff s.1 c.1.1.1 c.1.1.2 c.1.2) *
          F c.1.1.1 c.1.1.2) * G (Finsupp.equivFunOnFinite.symm c.1.2) = _
    rw [Finset.sum_coe_sort (concreteBasisFinset m d_H wR hwR H)
      (fun x => MvPolynomial.C (PowerSeries.C (polarMonomialCoeff s.1 x.1.1 x.1.2 x.2) *
        F x.1.1 x.1.2) * G (Finsupp.equivFunOnFinite.symm x.2))]
    unfold concreteBasisFinset
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← map_sum]
  rw [h1]
  -- Evaluate the inner sum over `AB` for each `a ∈ weightedSimplex`
  have hinner : ∀ a ∈ weightedSimplex wR hwR H,
      (∑ ab ∈ AB, PowerSeries.C (polarMonomialCoeff s.1 ab.1 ab.2 a) * F ab.1 ab.2) =
        (∑ a₀ ∈ (s.1.coeff (Finsupp.equivFunOnFinite.symm a)).p.support,
            PowerSeries.C ((s.1.coeff (Finsupp.equivFunOnFinite.symm a)).p.coeff a₀) * F a₀ 0) +
        (∑ a₀ ∈ (s.1.coeff (Finsupp.equivFunOnFinite.symm a)).q.support,
            PowerSeries.C ((s.1.coeff (Finsupp.equivFunOnFinite.symm a)).q.coeff a₀) * F a₀ 1) := by
    intro a _
    let d := Finsupp.equivFunOnFinite.symm a
    let u := s.1.coeff d
    -- Split `AB` by `b = 0`, `b = 1`, and `b ≥ 2`
    let AB0 : Finset (ℕ × ℕ) := AB.filter (fun p => p.2 = 0)
    let AB1 : Finset (ℕ × ℕ) := AB.filter (fun p => p.2 = 1)
    have hdisj : Disjoint AB0 AB1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      have h0 : p.2 = 0 := (Finset.mem_filter.mp hp0).2
      have h1 : p.2 = 1 := (Finset.mem_filter.mp hp1).2
      omega
    have hsub : AB0 ∪ AB1 ⊆ AB :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj]
      congr 1
      · -- `b = 0` sum
        have hAB0_eq : AB0 = (Finset.range (d_H + 1)).image (fun a₀ => (a₀, 0)) := by
          ext ⟨a₀, b⟩
          simp only [AB0, AB, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨ha₀, _⟩, _⟩, rfl⟩
            exact ⟨a₀, ha₀, rfl⟩
          · rintro ⟨a₀', ha₀', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨⟨ha₀', by omega⟩, by omega⟩, rfl⟩
        rw [hAB0_eq, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
        symm
        by_cases hd : d ∈ s.1.support
        · have hp_sub : u.p.support ⊆ Finset.range (d_H + 1) := by
            intro a₀ ha₀
            rw [Finset.mem_range]
            have := (polarSection_support_bounds hw₀_pol hH wR hwR hd_H s hd).2.1 a₀ ha₀
            omega
          rw [← Finset.sum_subset hp_sub]
          · refine Finset.sum_congr rfl fun a₀ _ => ?_
            rfl
          · intro a₀ _ ha₀
            have h0 : u.p.coeff a₀ = 0 := Polynomial.notMem_support_iff.mp ha₀
            simp [polarMonomialCoeff, u, d, h0]
        · have hu0 : u = 0 := MvPolynomial.notMem_support_iff.mp hd
          simp [u, hu0, polarMonomialCoeff, d]
      · -- `b = 1` sum
        have hAB1_eq : AB1 = (Finset.range d_H).image (fun a₀ => (a₀, 1)) := by
          ext ⟨a₀, b⟩
          simp only [AB1, AB, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨_, _⟩, hle⟩, rfl⟩
            exact ⟨a₀, by omega, rfl⟩
          · rintro ⟨a₀', ha₀', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
        rw [hAB1_eq, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
        symm
        by_cases hd : d ∈ s.1.support
        · have hq_sub : u.q.support ⊆ Finset.range d_H := by
            intro a₀ ha₀
            rw [Finset.mem_range]
            have := (polarSection_support_bounds hw₀_pol hH wR hwR hd_H s hd).2.2 a₀ ha₀
            omega
          rw [← Finset.sum_subset hq_sub]
          · refine Finset.sum_congr rfl fun a₀ _ => ?_
            rfl
          · intro a₀ _ ha₀
            have h0 : u.q.coeff a₀ = 0 := Polynomial.notMem_support_iff.mp ha₀
            simp [polarMonomialCoeff, u, d, h0]
        · have hu0 : u = 0 := MvPolynomial.notMem_support_iff.mp hd
          simp [u, hu0, polarMonomialCoeff, d]
    · intro ab hab hnot
      have hb0 : ab.2 ≠ 0 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hab, h⟩))
      have hb1 : ab.2 ≠ 1 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab, h⟩))
      rcases ab with ⟨a₀, b⟩
      rcases b with _ | _ | b'
      · exact absurd rfl hb0
      · exact absurd rfl hb1
      · simp [polarMonomialCoeff]
  rw [Finset.sum_congr rfl fun a ha => by rw [hinner a ha]]
  -- Reindex outer sum from `weightedSimplex` to `s.1.support`
  have hsub_supp : s.1.support.image Finsupp.equivFunOnFinite ⊆ weightedSimplex wR hwR H := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    exact (polarSection_support_bounds hw₀_pol hH wR hwR hd_H s hd).1
  rw [← Finset.sum_subset hsub_supp]
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h => Finsupp.equivFunOnFinite.injective h)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  · intro a _ ha_not
    have hd_not : Finsupp.equivFunOnFinite.symm a ∉ s.1.support := by
      intro hmem
      apply ha_not
      refine Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm a, hmem, ?_⟩
      exact Equiv.apply_symm_apply _ _
    have h0 : s.1.coeff (Finsupp.equivFunOnFinite.symm a) = 0 :=
      MvPolynomial.notMem_support_iff.mp hd_not
    simp [h0]

/-- Formal series expansion of `P ∈ MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)` in the
non-torsion Bosma–Lenstra formal coordinates `(F₀/F₂, F₁/F₂, λ (p_i/q_i) + ℓ(z) + u_i)`. -/
def polarFormalSeries {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    MvPolynomial (Fin m) (PowerSeries ℂ) :=
  let xS := F0Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  let yS := F1Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  ∑ d ∈ P.support,
    MvPolynomial.C ((P.coeff d).p.eval₂ PowerSeries.C xS +
      yS * (P.coeff d).q.eval₂ PowerSeries.C xS) *
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)

lemma polarFormalSeries_add {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P Q : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    polarFormalSeries A B lam X₁ Y₁ Z₁ p q (P + Q) =
      polarFormalSeries A B lam X₁ Y₁ Z₁ p q P + polarFormalSeries A B lam X₁ Y₁ Z₁ p q Q := by
  let xS := F0Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  let yS := F1Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  let evW : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) → PowerSeries ℂ := fun u =>
    u.p.eval₂ PowerSeries.C xS + yS * u.q.eval₂ PowerSeries.C xS
  have hevW0 : evW 0 = 0 := by simp [evW]
  have hevW_add : ∀ u v, evW (u + v) = evW u + evW v := by
    intro u v
    simp only [evW, WeierstrassCoordRing.add_p, WeierstrassCoordRing.add_q, Polynomial.eval₂_add]
    ring
  let S := P.support ∪ Q.support
  have hsub_add : (P + Q).support ⊆ S := MvPolynomial.support_add
  have hsub_P : P.support ⊆ S := Finset.subset_union_left
  have hsub_Q : Q.support ⊆ S := Finset.subset_union_right
  change ∑ d ∈ (P + Q).support, MvPolynomial.C (evW ((P + Q).coeff d)) * G d =
    (∑ d ∈ P.support, MvPolynomial.C (evW (P.coeff d)) * G d) +
    (∑ d ∈ Q.support, MvPolynomial.C (evW (Q.coeff d)) * G d)
  rw [Finset.sum_subset hsub_add (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.sum_subset hsub_P (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.sum_subset hsub_Q (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d := by simp
  rw [hadd, hevW_add, map_add, add_mul]

lemma polarFormalSeries_smul {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ) (r : ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    polarFormalSeries A B lam X₁ Y₁ Z₁ p q (r • P) =
      MvPolynomial.C (PowerSeries.C r) * polarFormalSeries A B lam X₁ Y₁ Z₁ p q P := by
  let xS := F0Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  let yS := F1Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  let evW : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) → PowerSeries ℂ := fun u =>
    u.p.eval₂ PowerSeries.C xS + yS * u.q.eval₂ PowerSeries.C xS
  have hevW0 : evW 0 = 0 := by simp [evW]
  have hsub : (r • P).support ⊆ P.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0
    apply hd
    rw [MvPolynomial.coeff_smul, h0, smul_zero]
  change ∑ d ∈ (r • P).support, MvPolynomial.C (evW ((r • P).coeff d)) * G d =
    MvPolynomial.C (PowerSeries.C r) * ∑ d ∈ P.support, MvPolynomial.C (evW (P.coeff d)) * G d
  rw [Finset.sum_subset hsub (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcoeff : (r • P).coeff d = WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) r * P.coeff d := by
    rw [MvPolynomial.coeff_smul, Algebra.smul_def]; rfl
  rw [hcoeff, ← mul_assoc, ← map_mul]
  congr 2
  simp only [evW, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
    WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_zero, zero_mul, add_zero, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  ring

/-- Formal jet evaluation linear map on `polarSectionSubmodule` corresponding to
`ConcreteEvalAndRowExpansion.concreteEvFormal`. -/
def polarEvFormal {m K J : ℕ} {w₀_pol : ℝ} (hw₀_pol : 0 ≤ w₀_pol)
    (wR : Fin m → ℝ) (H : ℝ)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H →ₗ[ℂ] (Fin K × Fin J → ℂ) where
  toFun s lj :=
    PowerSeries.coeff (idx lj.2).1
      ((polarFormalSeries A B (lam lj.1) (X lj.1) (Y lj.1) (Z lj.1) p q s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx lj.2).2))
  map_add' s t := by
    ext lj
    change PowerSeries.coeff (idx lj.2).1
        ((polarFormalSeries A B (lam lj.1) (X lj.1) (Y lj.1) (Z lj.1) p q (s.1 + t.1)).coeff _) = _
    rw [polarFormalSeries_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, map_add]
  map_smul' r s := by
    ext lj
    change PowerSeries.coeff (idx lj.2).1
        ((polarFormalSeries A B (lam lj.1) (X lj.1) (Y lj.1) (Z lj.1) p q (r • s.1)).coeff _) = _
    rw [polarFormalSeries_smul, MvPolynomial.coeff_C_mul, PowerSeries.coeff_C_mul]
    rfl

/-- **Exact Compatibility (`concreteEvFormal_comp_polarToConcrete`):**
`concreteEvFormal ∘ polarToConcrete = polarEvFormal` on `polarSectionSubmodule`. -/
theorem concreteEvFormal_comp_polarToConcrete {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    (concreteEvFormal (d_H := d_H) wR hwR H A B lam X Y Z p q idx).comp
        (polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H) =
      polarEvFormal hw₀_pol.le wR H A B lam X Y Z p q idx := by
  ext s lj
  rcases lj with ⟨l, j⟩
  let xS := F0Formal A B (X l) (Y l) (Z l) * F2Inv A B (X l) (Y l) (Z l)
  let yS := F1Formal A B (X l) (Y l) (Z l) * F2Inv A B (X l) (Y l) (Z l)
  let F : ℕ → ℕ → PowerSeries ℂ := fun a₀ b => xS ^ a₀ * yS ^ b
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  have hsum := sum_polarToConcrete_mvPoly_eq (d_H := d_H) hw₀_pol hH wR hwR hd_H F G s
  have hterm_eq : ∀ d ∈ s.1.support,
      ((∑ a₀ ∈ (s.1.coeff d).p.support,
          PowerSeries.C ((s.1.coeff d).p.coeff a₀) * F a₀ 0) +
       (∑ a₀ ∈ (s.1.coeff d).q.support,
          PowerSeries.C ((s.1.coeff d).q.coeff a₀) * F a₀ 1)) =
      (s.1.coeff d).p.eval₂ PowerSeries.C xS + yS * (s.1.coeff d).q.eval₂ PowerSeries.C xS := by
    intro d _
    congr 1
    · rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      simp [F]
    · rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      simp only [F, pow_one]
      ring
  have hpoly_eq :
      (∑ c : ConcreteBasisIdx m d_H wR hwR H,
          MvPolynomial.C (PowerSeries.C (polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s c) *
            F (basisA0 c) (basisB c)) *
          G (Finsupp.equivFunOnFinite.symm (basisA c))) =
      polarFormalSeries A B (lam l) (X l) (Y l) (Z l) p q s.1 := by
    rw [hsum]
    unfold polarFormalSeries
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hterm_eq d hd]
  change ∑ c : ConcreteBasisIdx m d_H wR hwR H,
      polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s c *
        PowerSeries.coeff (idx j).1
          ((formalMonomialSeries A B (lam l) (X l) (Y l) (Z l) p q
              (basisA0 c) (basisB c) (basisA c)).coeff
            (Finsupp.equivFunOnFinite.symm (idx j).2)) =
    PowerSeries.coeff (idx j).1
      ((polarFormalSeries A B (lam l) (X l) (Y l) (Z l) p q s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx j).2))
  rw [← hpoly_eq, MvPolynomial.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmon : formalMonomialSeries A B (lam l) (X l) (Y l) (Z l) p q
      (basisA0 c) (basisB c) (basisA c) =
      MvPolynomial.C (F (basisA0 c) (basisB c)) *
        G (Finsupp.equivFunOnFinite.symm (basisA c)) := rfl
  rw [hmon]
  conv_rhs => rw [map_mul, mul_assoc, MvPolynomial.coeff_C_mul, PowerSeries.coeff_C_mul]

/-- **Surjectivity Transfer (`surjective_concreteEvFormal_of_polarEvFormal`):**
Surjectivity of formal jet evaluation on `polarSectionSubmodule` immediately implies
`Function.Surjective concreteEvFormal`. -/
theorem surjective_concreteEvFormal_of_polarEvFormal {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (hsurj : Function.Surjective (polarEvFormal hw₀_pol.le wR H A B lam X Y Z p q idx)) :
    Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR H A B lam X Y Z p q idx) := by
  intro y
  obtain ⟨s, hs⟩ := hsurj y
  refine ⟨polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s, ?_⟩
  have hcomp :=
    LinearMap.congr_fun
      (concreteEvFormal_comp_polarToConcrete (d_H := d_H) hw₀_pol hH wR hwR hd_H A B lam X Y Z p q idx) s
  simpa [LinearMap.comp_apply, hs] using hcomp

/-- Specialization of `surjective_concreteEvFormal_of_polarEvFormal` to `w₀_pol = 3 * w₀` and
`d_H = ⌊H / w₀⌋₊`. -/
theorem surjective_concreteEvFormal_of_polarEvFormal_three_w0 {m K J : ℕ}
    {w₀ H : ℝ} (hw₀ : 0 < w₀) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (hsurj : Function.Surjective (polarEvFormal (by linarith : (0 : ℝ) ≤ 3 * w₀) wR H A B lam X Y Z p q idx)) :
    Function.Surjective
      (concreteEvFormal (d_H := Nat.floor (H / w₀)) wR hwR H A B lam X Y Z p q idx) :=
  surjective_concreteEvFormal_of_polarEvFormal (by linarith : 0 < 3 * w₀) hH wR hwR
    (degree_bound_of_three_mul hw₀) A B lam X Y Z p q idx hsurj

/-! ### Origin-Centered Period Formal Evaluation Compatibility (`originEvFormal`) -/

/-- Homogenized origin-centered formal series of
`P ∈ MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)` in degree `d_H`, sending `x^{a₀} y^b` to
`F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)`. -/
def polarOriginFormalSeries {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    MvPolynomial (Fin m) (PowerSeries ℂ) :=
  ∑ d ∈ P.support,
    MvPolynomial.C
      ((∑ a₀ ∈ (P.coeff d).p.support,
          PowerSeries.C ((P.coeff d).p.coeff a₀) *
            (F0_O ^ a₀ * F1_O ^ 0 * (F2_O A B) ^ (d_H - a₀ - 0))) +
       (∑ a₀ ∈ (P.coeff d).q.support,
          PowerSeries.C ((P.coeff d).q.coeff a₀) *
            (F0_O ^ a₀ * F1_O ^ 1 * (F2_O A B) ^ (d_H - a₀ - 1)))) *
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)

private lemma poly_sum_support_add {f g : Polynomial ℂ} (h : ℕ → PowerSeries ℂ) :
    (∑ a₀ ∈ (f + g).support, PowerSeries.C ((f + g).coeff a₀) * h a₀) =
      (∑ a₀ ∈ f.support, PowerSeries.C (f.coeff a₀) * h a₀) +
      (∑ a₀ ∈ g.support, PowerSeries.C (g.coeff a₀) * h a₀) := by
  let S := f.support ∪ g.support
  have hsub_add : (f + g).support ⊆ S := Polynomial.support_add
  have hsub_f : f.support ⊆ S := Finset.subset_union_left
  have hsub_g : g.support ⊆ S := Finset.subset_union_right
  rw [Finset.sum_subset hsub_add (fun a₀ _ ha₀ => by
      rw [Polynomial.notMem_support_iff.mp ha₀, map_zero, zero_mul]),
    Finset.sum_subset hsub_f (fun a₀ _ ha₀ => by
      rw [Polynomial.notMem_support_iff.mp ha₀, map_zero, zero_mul]),
    Finset.sum_subset hsub_g (fun a₀ _ ha₀ => by
      rw [Polynomial.notMem_support_iff.mp ha₀, map_zero, zero_mul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

private lemma poly_sum_support_C_mul (r : ℂ) (f : Polynomial ℂ) (h : ℕ → PowerSeries ℂ) :
    (∑ a₀ ∈ (Polynomial.C r * f).support, PowerSeries.C ((Polynomial.C r * f).coeff a₀) * h a₀) =
      PowerSeries.C r * ∑ a₀ ∈ f.support, PowerSeries.C (f.coeff a₀) * h a₀ := by
  have hsub : (Polynomial.C r * f).support ⊆ f.support := by
    intro a₀ ha₀
    rw [Polynomial.mem_support_iff] at ha₀ ⊢
    intro h0
    apply ha₀
    simp [h0]
  rw [Finset.sum_subset hsub (fun a₀ _ ha₀ => by
      rw [Polynomial.notMem_support_iff.mp ha₀, map_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul, mul_assoc]

lemma polarOriginFormalSeries_add {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P Q : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    polarOriginFormalSeries A B d_H lam p q (P + Q) =
      polarOriginFormalSeries A B d_H lam p q P + polarOriginFormalSeries A B d_H lam p q Q := by
  let F : ℕ → ℕ → PowerSeries ℂ := fun a₀ b => F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  let evW : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) → PowerSeries ℂ := fun u =>
    (∑ a₀ ∈ u.p.support, PowerSeries.C (u.p.coeff a₀) * F a₀ 0) +
    (∑ a₀ ∈ u.q.support, PowerSeries.C (u.q.coeff a₀) * F a₀ 1)
  have hevW0 : evW 0 = 0 := by simp [evW]
  have hevW_add : ∀ u v, evW (u + v) = evW u + evW v := by
    intro u v
    simp only [evW, WeierstrassCoordRing.add_p, WeierstrassCoordRing.add_q, poly_sum_support_add]
    ring
  let S := P.support ∪ Q.support
  have hsub_add : (P + Q).support ⊆ S := MvPolynomial.support_add
  have hsub_P : P.support ⊆ S := Finset.subset_union_left
  have hsub_Q : Q.support ⊆ S := Finset.subset_union_right
  change ∑ d ∈ (P + Q).support, MvPolynomial.C (evW ((P + Q).coeff d)) * G d =
    (∑ d ∈ P.support, MvPolynomial.C (evW (P.coeff d)) * G d) +
    (∑ d ∈ Q.support, MvPolynomial.C (evW (Q.coeff d)) * G d)
  rw [Finset.sum_subset hsub_add (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.sum_subset hsub_P (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.sum_subset hsub_Q (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d := by simp
  rw [hadd, hevW_add, map_add, add_mul]

lemma polarOriginFormalSeries_smul {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ) (r : ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    polarOriginFormalSeries A B d_H lam p q (r • P) =
      MvPolynomial.C (PowerSeries.C r) * polarOriginFormalSeries A B d_H lam p q P := by
  let F : ℕ → ℕ → PowerSeries ℂ := fun a₀ b => F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  let evW : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) → PowerSeries ℂ := fun u =>
    (∑ a₀ ∈ u.p.support, PowerSeries.C (u.p.coeff a₀) * F a₀ 0) +
    (∑ a₀ ∈ u.q.support, PowerSeries.C (u.q.coeff a₀) * F a₀ 1)
  have hevW0 : evW 0 = 0 := by simp [evW]
  have hsub : (r • P).support ⊆ P.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0
    apply hd
    rw [MvPolynomial.coeff_smul, h0, smul_zero]
  change ∑ d ∈ (r • P).support, MvPolynomial.C (evW ((r • P).coeff d)) * G d =
    MvPolynomial.C (PowerSeries.C r) * ∑ d ∈ P.support, MvPolynomial.C (evW (P.coeff d)) * G d
  rw [Finset.sum_subset hsub (fun d _ hd => by
      rw [MvPolynomial.notMem_support_iff.mp hd, hevW0, map_zero, zero_mul]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcoeff : (r • P).coeff d = WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) r * P.coeff d := by
    rw [MvPolynomial.coeff_smul, Algebra.smul_def]; rfl
  rw [hcoeff, ← mul_assoc, ← map_mul]
  congr 2
  simp only [evW, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
    WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_zero, zero_mul, add_zero, poly_sum_support_C_mul, mul_add]

/-- Origin-centered formal jet evaluation linear map on `polarSectionSubmodule` corresponding to
`OriginPeriodEval.originEvFormal`. -/
def polarOriginEvFormal {m K J : ℕ} {w₀_pol : ℝ} (hw₀_pol : 0 ≤ w₀_pol)
    (wR : Fin m → ℝ) (H : ℝ)
    (A B : ℤ) (d_H : ℕ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H →ₗ[ℂ] (Fin K × Fin J → ℂ) where
  toFun s lj :=
    PowerSeries.coeff (idx lj.2).1
      ((polarOriginFormalSeries A B d_H (lam lj.1) p q s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx lj.2).2))
  map_add' s t := by
    ext lj
    change PowerSeries.coeff (idx lj.2).1
        ((polarOriginFormalSeries A B d_H (lam lj.1) p q (s.1 + t.1)).coeff _) = _
    rw [polarOriginFormalSeries_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, map_add]
  map_smul' r s := by
    ext lj
    change PowerSeries.coeff (idx lj.2).1
        ((polarOriginFormalSeries A B d_H (lam lj.1) p q (r • s.1)).coeff _) = _
    rw [polarOriginFormalSeries_smul, MvPolynomial.coeff_C_mul, PowerSeries.coeff_C_mul]
    rfl

/-- **Exact Origin-Centered Compatibility (`originEvFormal_comp_polarToConcrete`):**
`originEvFormal ∘ polarToConcrete = polarOriginEvFormal` on `polarSectionSubmodule`. -/
theorem originEvFormal_comp_polarToConcrete {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    (originEvFormal (d_H := d_H) wR hwR H A B lam p q idx).comp
        (polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H) =
      polarOriginEvFormal hw₀_pol.le wR H A B d_H lam p q idx := by
  ext s lj
  rcases lj with ⟨l, j⟩
  let F : ℕ → ℕ → PowerSeries ℂ := fun a₀ b => F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)
  let G : (Fin m →₀ ℕ) → MvPolynomial (Fin m) (PowerSeries ℂ) := fun d =>
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
        MvPolynomial.X i) ^ (d i)
  have hpoly_eq :
      (∑ c : ConcreteBasisIdx m d_H wR hwR H,
          MvPolynomial.C (PowerSeries.C (polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s c) *
            F (basisA0 c) (basisB c)) *
          G (Finsupp.equivFunOnFinite.symm (basisA c))) =
      polarOriginFormalSeries A B d_H (lam l) p q s.1 :=
    sum_polarToConcrete_mvPoly_eq (d_H := d_H) hw₀_pol hH wR hwR hd_H F G s
  change ∑ c : ConcreteBasisIdx m d_H wR hwR H,
      polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s c *
        PowerSeries.coeff (idx j).1
          ((originFormalMonomialSeries A B d_H (lam l) p q
              (basisA0 c) (basisB c) (basisA c)).coeff
            (Finsupp.equivFunOnFinite.symm (idx j).2)) =
    PowerSeries.coeff (idx j).1
      ((polarOriginFormalSeries A B d_H (lam l) p q s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx j).2))
  rw [← hpoly_eq, MvPolynomial.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmon : originFormalMonomialSeries A B d_H (lam l) p q
      (basisA0 c) (basisB c) (basisA c) =
      MvPolynomial.C (F (basisA0 c) (basisB c)) *
        G (Finsupp.equivFunOnFinite.symm (basisA c)) := rfl
  rw [hmon]
  conv_rhs => rw [map_mul, mul_assoc, MvPolynomial.coeff_C_mul, PowerSeries.coeff_C_mul]

/-- **Origin-Centered Surjectivity Transfer (`surjective_originEvFormal_of_polarOriginEvFormal`):**
Surjectivity of origin-centered formal jet evaluation on `polarSectionSubmodule` immediately
implies `Function.Surjective originEvFormal`. -/
theorem surjective_originEvFormal_of_polarOriginEvFormal {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (hsurj : Function.Surjective (polarOriginEvFormal hw₀_pol.le wR H A B d_H lam p q idx)) :
    Function.Surjective (originEvFormal (d_H := d_H) wR hwR H A B lam p q idx) := by
  intro y
  obtain ⟨s, hs⟩ := hsurj y
  refine ⟨polarToConcrete (d_H := d_H) (A : ℂ) (B : ℂ) hw₀_pol.le wR hwR H s, ?_⟩
  have hcomp :=
    LinearMap.congr_fun
      (originEvFormal_comp_polarToConcrete (d_H := d_H) hw₀_pol hH wR hwR hd_H A B lam p q idx) s
  simpa [LinearMap.comp_apply, hs] using hcomp

/-- Specialization of `surjective_originEvFormal_of_polarOriginEvFormal` to `w₀_pol = 3 * w₀` and
`d_H = ⌊H / w₀⌋₊`. -/
theorem surjective_originEvFormal_of_polarOriginEvFormal_three_w0 {m K J : ℕ}
    {w₀ H : ℝ} (hw₀ : 0 < w₀) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (hsurj : Function.Surjective
      (polarOriginEvFormal (by linarith : (0 : ℝ) ≤ 3 * w₀) wR H A B (Nat.floor (H / w₀)) lam p q idx)) :
    Function.Surjective
      (originEvFormal (d_H := Nat.floor (H / w₀)) wR hwR H A B lam p q idx) :=
  surjective_originEvFormal_of_polarOriginEvFormal (by linarith : 0 < 3 * w₀) hH wR hwR
    (degree_bound_of_three_mul hw₀) A B lam p q idx hsurj

end EvalCompatibility

end

end EllipticLog.SectionSpaceEquiv
