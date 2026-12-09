import EllipticLog.ConcreteLocalCurveData
import EllipticLog.NormalizationEulerBridge
import EllipticLog.PrimeCurveInequalityClosure
import EllipticLog.BivariateCombinedInduction
import EllipticLog.SubvarietyLerayEdge
import EllipticLog.WeightedBezout
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.EllipticInterpolation

/-!
# Concrete Colength, Off-Line Bounds, Normalization Bridge & Fixed-`g` Jet Surjectivity

This module bridges `ConcreteLocalCurveData`, `NormalizationEulerBridge`,
`PrimeCurveInequalityClosure`, `BivariateCombinedInduction`, and `SubvarietyLerayEdge`
strictly on top of Mathlib (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):

1. **Section 1 — Exact Normalization–LocalMult Identity (`sum_normalization_localGenOrd_eq_R_mul_sum_localMult`):**
   Proves unconditionally that for any `Γ : ConcreteCurveModel A_c B_c m`, any projective model `M`
   with surjective `M.phi`, and any homogeneous generators `gens` spanning
   `idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen` with
   `∑ lam, (2 * d₀ lam + (∑ i, d_aff lam i) + 1) ≤ k₀_gen`:
   - `NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = 0` at every non-affine place `v`,
   - `NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = 0` at every affine place
     `v ∉ centresPlaceFinset Γ P_pts`,
   - `NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = ConcreteLocalCurveData.localGenOrd M gens Γ v`
     at every `v ∈ centresPlaceFinset Γ P_pts`,
   and hence
   `∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℝ) = R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v`.
   Combined with `NormalizationEulerBridge.modelProjDegree_le_A_geom`,
   `NormalizationEulerBridge.E_geom_le_sum_local_gen_vanishing`,
   `PrimeCurveInequalityClosure.curve_at_infinity_E_geom_eq_zero`, and
   `PrimeCurveInequalityClosure.mkCanonical_exact_R_mul_curveWeightedDegree_eq_modelProjDegree`,
   proves `prime_hcurve_horiz_of_local_curve_ineq`: any local curve inequality on affine-intersecting
   `Γ` automatically yields `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` on EVERY 1-dimensional
   prime saturated ideal `I_bihom ≥ subvarietyBlowupIdeal M gens k_seg`.

2. **Section 2 — Hypersurface (`k = 1`) Weighted Bézout Colength Comparisons:**
   Proves unconditional `k = 1` affine and elliptic-slice colength comparisons
   (`colength_comparison_hypersurface_affine`, `colength_comparison_hypersurface_elliptic`) via
   `WeightedBezout.colength_ge_simplex_volume`, `WeightedBezout.colength_le_univariate`,
   `WeightedBezout.elliptic_slice_dim_le`, and `WeightedBezout.lemma_4_3_weight_product_bound`.

3. **Section 3 — Origin-Period Off-Line Bounds:**
   - `originPeriod_nonConst_x_bound`: when `¬ IsConstOnCurve Γ` and all centres share a common
     elliptic basepoint `x₀_base`, proves `(P.v₀ : ℝ) * H_sum ≤ 2 * (P.w₀ : ℝ) * curveWeightedDegree Γ (P.w₀ : ℝ) w`.
   - `originPeriod_offLine_hyperplane_bound`: when `IsConstOnCurve Γ` and `Γ ⊄ periodLine r_vec`,
     proves `∃ j : Fin P.m, (min (w j) (w i₀) / (P.θ : ℝ)) * H_sum ≤ max (w j) (w i₀) * curveWeightedDegree Γ (P.w₀ : ℝ) w`.

4. **Section 4 — End-to-End Fixed-`g` Jet Surjectivity Wiring:**
   Automatically discharges `exists_gen_notMem_baseModelIdeal`, `MemBlowupBihom`, `hN'`,
   `bivariate_nakai_H1_vanishing_of_root`, and `canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero`
   to prove `fixed_g_jet_surjective_of_local_curve_ineq`,
   `nonTorsion_prime_hcurve_horiz_of_local_ineq`, `originPeriod_prime_hcurve_horiz_of_local_ineq`,
   `nonTorsion_fixed_g_jet_surjective_of_local_ineq`, and
   `originPeriod_fixed_g_jet_surjective_of_local_ineq`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.EllipticCurveInequality
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.NefAmpleCore
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.CurveBaseBlowup
open EllipticLog.BivariateNakaiVanishing
open EllipticLog.BivariateCurveNefBridge
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveBridge
open EllipticLog.PrimeCurveInequalityClosure
open EllipticLog.NormalizationEulerBridge
open EllipticLog.ConcreteLocalCurveData
open EllipticLog.BivariateCombinedInduction
open EllipticLog.SubvarietyLerayEdge
open EllipticLog.PeriodInterpolationBridge
open EllipticLog.Section567Pipeline

namespace EllipticLog.ConcreteColengthAndOffLine

/-! ### Section 1: Exact Normalization–LocalMult Identity & Prime Horizontal Curve Bridge -/

section NormalizationLocalMultBridge

variable {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Helper: `Γ.toFuncField r = 0 ↔ r ∈ Γ.p`. -/
lemma toFuncField_eq_zero_iff_mem (Γ : ConcreteCurveModel A_c B_c m) (r : R_EA A_c B_c m) :
    Γ.toFuncField r = 0 ↔ r ∈ Γ.p := by
  constructor
  · intro h0
    have hmk : Ideal.Quotient.mk Γ.p r = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p r) =
          algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · intro hr
    change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- Helper: finite-sum ultrametric lower bound for `HahnSeries.orderTop`. -/
lemma le_orderTop_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ)
    {a : WithTop ℤ} (h : ∀ i ∈ s, a ≤ (f i).orderTop) :
    a ≤ (∑ i ∈ s, f i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.orderTop_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans (le_min (h x (Finset.mem_insert_self x s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      HahnSeries.min_orderTop_le_orderTop_add

/-- At an affine place `v : ProjPlace Γ`, `localModelPoleOrd M Γ v = 0`. -/
lemma localModelPoleOrd_eq_zero_of_isAffine
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ} (hv : IsAffinePlace Γ v) :
    localModelPoleOrd M Γ v = 0 := by
  unfold localModelPoleOrd
  apply Nat.eq_zero_of_le_zero
  rw [Finset.sup_le_iff]
  intro j _
  exact le_of_eq (poleOrd_eq_zero_of_orderTop_nonneg Γ v (isAffinePlace_orderTop_nonneg Γ hv (M.basisSec j)))

/-- At an affine place `v : ProjPlace Γ`, `NormalizationEulerBridge.localGenOrd` agrees identically
with `ConcreteLocalCurveData.localGenOrd`. -/
lemma normalization_localGenOrd_eq_concrete_of_isAffine
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ} (hv : IsAffinePlace Γ v) :
    NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v =
      ConcreteLocalCurveData.localGenOrd M gens Γ v := by
  have hS_eq :
      Finset.univ.filter (fun r : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens r)) ≠ 0) =
      Finset.univ.filter (fun j : Fin (M_gen + 1) => M.phi (gens j) ∉ Γ.p) := by
    ext r
    simp [toFuncField_eq_zero_iff_mem]
  have hpole0 : localModelPoleOrd M Γ v = 0 := localModelPoleOrd_eq_zero_of_isAffine M Γ hv
  unfold NormalizationEulerBridge.localGenOrd ConcreteLocalCurveData.localGenOrd
  dsimp only
  rw [hS_eq]
  split_ifs with hne
  · refine Finset.inf'_congr hne rfl fun r _ => ?_
    rw [hpole0]
    simp [zeroOrd]
  · rfl

/-- At an affine place `v : ProjPlace Γ` NOT in `centresPlaceFinset Γ P_pts`,
`ConcreteLocalCurveData.localGenOrd M gens Γ v = 0`. -/
lemma concrete_localGenOrd_eq_zero_of_not_mem_centres
    {k₀_gen : ℕ}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ}
    (hv : IsAffinePlace Γ v) (hnot : v ∉ centresPlaceFinset Γ P_pts) :
    ConcreteLocalCurveData.localGenOrd M gens Γ v = 0 := by
  have hnot_lie : ∀ lam : Λ, ¬ LiesOverCentre Γ v (P_pts lam) := by
    intro lam hlam
    exact hnot ((mem_centresPlaceFinset Γ P_pts v).mpr ⟨lam, hlam⟩)
  have hsep_j : ∀ lam : Λ, ∃ j : Fin (M.N + 1),
      placeResidue Γ v hv (M.basisSec j) ≠ modelPoint M (P_pts lam) j := by
    intro lam
    by_contra hall
    push Not at hall
    have hres_eq : ∀ f : PolyRing ℂ M.N,
        placeResidue Γ v hv (M.phi f) = evalPoint (P_pts lam) (M.phi f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        have h1 : M.phi (MvPolynomial.C c) = algebraMap ℂ (R_EA A_c B_c m) c :=
          M.phi.commutes c
        rw [h1]
        have h2 : placeResidue Γ v hv (algebraMap ℂ (R_EA A_c B_c m) c) = c :=
          (placeResidue Γ v hv).commutes c
        have h3 : evalPoint (P_pts lam) (algebraMap ℂ (R_EA A_c B_c m) c) = c := by
          have hC : algebraMap ℂ (R_EA A_c B_c m) c = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) := rfl
          rw [hC]
          simp [evalPoint, evalWeierstrass, WeierstrassCoordRing.ofBase]
        rw [h2, h3]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, hp, M.phi_X, hall j]
        rfl
    apply hnot_lie lam
    refine ⟨hv, ?_, ?_, fun i => ?_⟩
    · obtain ⟨fx, hfx⟩ := hphi (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))
      rw [← hfx, hres_eq fx, hfx]; simp [evalPoint, evalWeierstrass, WeierstrassCoordRing.xGen]
    · obtain ⟨fy, hfy⟩ := hphi (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))
      rw [← hfy, hres_eq fy, hfy]; simp [evalPoint, evalWeierstrass, WeierstrassCoordRing.yGen]
    · obtain ⟨fX, hfX⟩ := hphi (MvPolynomial.X i)
      rw [← hfX, hres_eq fX, hfX]; simp [evalPoint]
  choose j_sep hj_sep using hsep_j
  let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1
  let D_tot : ℕ := ∑ lam : Λ, D lam
  let L : Λ → PolyRing ℂ M.N := fun lam =>
    MvPolynomial.X (j_sep lam) - MvPolynomial.C (modelPoint M (P_pts lam) (j_sep lam)) * MvPolynomial.X 0
  have hL_hom : ∀ lam, (L lam).IsHomogeneous 1 := fun lam => by
    have h1 : (MvPolynomial.X (j_sep lam) : PolyRing ℂ M.N).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ (j_sep lam)
    have h2 : (MvPolynomial.C (modelPoint M (P_pts lam) (j_sep lam)) * MvPolynomial.X 0 :
        PolyRing ℂ M.N).IsHomogeneous 1 := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
    exact h1.sub h2
  have hL_max : ∀ lam, M.phi (L lam) ∈ maxIdeal (P_pts lam) := fun lam => by
    rw [mem_maxIdeal_iff, ← eval_modelPoint_eq_evalPoint_phi]
    simp [L, modelPoint_zero]
  let G : PolyRing ℂ M.N := MvPolynomial.X (0 : Fin (M.N + 1)) ^ (k₀_gen - D_tot) * ∏ lam : Λ, L lam ^ D lam
  have hprod_hom : (∏ lam : Λ, L lam ^ D lam).IsHomogeneous D_tot := by
    have hgen : ∀ s : Finset Λ, (∏ lam ∈ s, L lam ^ D lam).IsHomogeneous (∑ lam ∈ s, D lam) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (M.N + 1)) ℂ
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_pow : (L a ^ D a).IsHomogeneous (D a) := by
          simpa using (hL_hom a).pow (D a)
        exact ha_pow.mul ih
    exact hgen Finset.univ
  have hG_hom : G.IsHomogeneous k₀_gen := by
    have h1 : (MvPolynomial.X (0 : Fin (M.N + 1)) ^ (k₀_gen - D_tot) :
        PolyRing ℂ M.N).IsHomogeneous (k₀_gen - D_tot) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (k₀_gen - D_tot)
    have h2 := h1.mul hprod_hom
    rw [Nat.sub_add_cancel hk₀_ge] at h2
    exact h2
  have hG_J1 : G ∈ concreteCentreIdeal M P_pts d₀ d_aff g_cent 1 := by
    rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hG_hom, Ideal.mem_iInf]
    intro lam
    rw [pow_one]
    have hL_pow : M.phi (L lam ^ D lam) ∈ centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) := by
      rw [map_pow]
      exact maxIdeal_pow_le_centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam)
        (hg_cent lam) (Ideal.pow_mem_pow (hL_max lam) (D lam))
    have hdiv : L lam ^ D lam ∣ G :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun lam' => L lam' ^ D lam') (Finset.mem_univ lam)) _
    rcases hdiv with ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ hL_pow
  have hG_span : G ∈ Ideal.span (Set.range gens) := by
    rw [hspan]
    refine ⟨hG_J1, fun d hd => ?_⟩
    rw [MvPolynomial.homogeneousComponent_of_mem hG_hom]
    simp [show d ≠ k₀_gen by omega]
  obtain ⟨c, hG_eq⟩ := exists_linear_comb_of_mem_span_homogeneous gens hgens_hom hG_span hG_hom
  have hres_G_ne : placeResidue Γ v hv (M.phi G) ≠ 0 := by
    dsimp only [G]
    rw [map_mul, map_mul, map_pow, map_pow, M.phi_X, M.basisSec_zero, map_one, one_pow, one_mul,
      map_prod, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro lam _
    rw [map_pow, map_pow]
    refine pow_ne_zero (D lam) ?_
    dsimp only [L]
    rw [map_sub, map_mul, map_sub, map_mul, M.phi_X, M.phi_X, M.basisSec_zero, map_one, mul_one]
    have hC : placeResidue Γ v hv (M.phi (MvPolynomial.C (modelPoint M (P_pts lam) (j_sep lam)))) =
        modelPoint M (P_pts lam) (j_sep lam) := by
      change (placeResidue Γ v hv).comp M.phi (algebraMap ℂ (PolyRing ℂ M.N) _) = _
      exact AlgHom.commutes _ _
    rw [hC]
    exact sub_ne_zero.mpr (hj_sep lam)
  have hex_r : ∃ r : Fin (M_gen + 1), placeResidue Γ v hv (M.phi (gens r)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hres_G_ne
    rw [hG_eq, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_mul, map_mul, hall r, mul_zero]
  obtain ⟨r, hr_res⟩ := hex_r
  have hr_not_p : M.phi (gens r) ∉ Γ.p := by
    intro hmem
    apply hr_res
    have h0 : Γ.toFuncField (M.phi (gens r)) = 0 := (toFuncField_eq_zero_iff_mem Γ _).mpr hmem
    exact (placeResidue_eq_zero_iff_one_le_orderTop Γ v hv (M.phi (gens r))).mpr (by
      rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top)
  have hr_ord0 : zeroOrd Γ v (Γ.toFuncField (M.phi (gens r))) = 0 := by
    have hlt : ¬ ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (M.phi (gens r)))).orderTop :=
      fun h => hr_res ((placeResidue_eq_zero_iff_one_le_orderTop Γ v hv _).mpr h)
    have hr_ne : Γ.toFuncField (M.phi (gens r)) ≠ 0 :=
      mt (toFuncField_eq_zero_iff_mem Γ _).mp hr_not_p
    have hnn := isAffinePlace_orderTop_nonneg Γ hv (M.phi (gens r))
    rw [projEmbed_orderTop_eq_placeOrder Γ v hr_ne] at hlt hnn
    have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) := WithTop.coe_le_coe.mp hnn
    have hord_lt : placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) < 1 := by
      by_contra hge
      push Not at hge
      exact hlt (WithTop.coe_le_coe.mpr hge)
    unfold zeroOrd
    omega
  have hact_mem : r ∈ Finset.univ.filter (fun j : Fin (M_gen + 1) => M.phi (gens j) ∉ Γ.p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_not_p⟩
  have hact_ne : (Finset.univ.filter (fun j : Fin (M_gen + 1) => M.phi (gens j) ∉ Γ.p)).Nonempty :=
    ⟨r, hact_mem⟩
  apply Nat.eq_zero_of_le_zero
  unfold ConcreteLocalCurveData.localGenOrd
  simp only [hact_ne, ↓reduceDIte]
  exact (Finset.inf'_le (f := fun j => zeroOrd Γ v (Γ.toFuncField (M.phi (gens j)))) hact_mem).trans
    (le_of_eq hr_ord0)

/-- Helper: if `Q : PolyRing ℂ M.N` is homogeneous of degree `d`, then
`-((d * localModelPoleOrd M Γ v : ℕ) : ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (M.phi Q))).orderTop`. -/
lemma orderTop_phi_homogeneous_ge
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ)
    {d : ℕ} {Q : PolyRing ℂ M.N} (hQ : Q.IsHomogeneous d) :
    ((-((d * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (projEmbed Γ v (Γ.toFuncField (M.phi Q))).orderTop := by
  rw [MvPolynomial.as_sum Q, map_sum, map_sum, map_sum]
  refine le_orderTop_finset_sum Q.support _ fun e he => ?_
  have hdeg : e.degree = d := by
    have hwt := hQ (MvPolynomial.mem_support_iff.mp he)
    have h1 : Finsupp.weight (1 : Fin (M.N + 1) → ℕ) e = e.degree := by
      rw [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp
    rwa [h1] at hwt
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
  have hC_ge : (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.C (Q.coeff e))))).orderTop := by
    have h1 : Γ.toFuncField (M.phi (MvPolynomial.C (Q.coeff e))) = algebraMap ℂ Γ.FuncField (Q.coeff e) :=
      (Γ.toFuncField.comp M.phi).commutes (Q.coeff e)
    rw [h1, AlgHom.commutes]
    change (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (Q.coeff e))).orderTop
    rw [HahnSeries.ofPowerSeries_C]
    by_cases hc0 : Q.coeff e = 0
    · rw [hc0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · change (0 : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ) (Q.coeff e)).orderTop
      rw [HahnSeries.orderTop_single hc0]; rfl
  have hprod_ge : ((-((e.degree * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (projEmbed Γ v (Γ.toFuncField (M.phi (Finsupp.prod e fun i k => MvPolynomial.X i ^ k)))).orderTop := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod,
      Finsupp.degree_eq_sum]
    have hgen : ∀ s : Finset (Fin (M.N + 1)),
        ((-(((∑ i ∈ s, e i) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          (∏ i ∈ s, projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X i ^ e i)))).orderTop := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_mul, Nat.cast_zero, neg_zero, Finset.prod_empty,
          HahnSeries.orderTop_one, WithTop.coe_zero, le_rfl]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha_ge : ((-((e a * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
            (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X a ^ e a)))).orderTop := by
          rw [map_pow, map_pow, map_pow, M.phi_X]
          have h1 : ((-((localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
              (projEmbed Γ v (Γ.toFuncField (M.basisSec a))).orderTop := by
            refine le_trans ?_ (neg_poleOrd_le_orderTop Γ v (Γ.toFuncField (M.basisSec a)))
            rw [WithTop.coe_le_coe]
            have hle : poleOrd Γ v (Γ.toFuncField (M.basisSec a)) ≤ localModelPoleOrd M Γ v :=
              Finset.le_sup (f := fun j => poleOrd Γ v (Γ.toFuncField (M.basisSec j))) (Finset.mem_univ a)
            omega
          have hpow : ∀ n : ℕ, ((-((n * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
              ((projEmbed Γ v (Γ.toFuncField (M.basisSec a))) ^ n).orderTop := by
            intro n
            induction n with
            | zero => simp [HahnSeries.orderTop_one]
            | succ n ihn =>
              rw [pow_succ]
              refine le_trans ?_ HahnSeries.orderTop_add_le_mul
              have hcast : ((-(((n + 1) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
                  ((-((n * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
                  ((-((localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
                rw [← WithTop.coe_add]
                congr 1
                push_cast; ring
              rw [hcast]
              exact add_le_add ihn h1
          exact hpow (e a)
        refine le_trans ?_ HahnSeries.orderTop_add_le_mul
        have hcast : ((-(((e a + ∑ i ∈ s, e i) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
            ((-((e a * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
            ((-(((∑ i ∈ s, e i) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]
          congr 1
          push_cast; ring
        rw [hcast]
        exact add_le_add ha_ge ih
    exact hgen Finset.univ
  rw [hdeg] at hprod_ge
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  simpa only [zero_add] using add_le_add hC_ge hprod_ge

/-- At a non-affine place `v : ProjPlace Γ` (`¬ IsAffinePlace Γ v`),
`NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = 0`! -/
lemma normalization_localGenOrd_eq_zero_of_not_isAffine
    {k₀_gen : ℕ} (hk₀_pos : 1 ≤ k₀_gen)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ}
    (hnot_aff : ¬ IsAffinePlace Γ v) :
    NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = 0 := by
  have hpole_pos : 0 < localModelPoleOrd M Γ v := by
    by_contra hle
    have hp0 : localModelPoleOrd M Γ v = 0 := by omega
    apply hnot_aff
    have hall_nn : ∀ r : R_EA A_c B_c m, (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField r)).orderTop := by
      intro r
      obtain ⟨P_r, rfl⟩ := hphi r
      induction P_r using MvPolynomial.induction_on with
      | C c =>
        have h1 : Γ.toFuncField (M.phi (MvPolynomial.C c)) = algebraMap ℂ Γ.FuncField c :=
          (Γ.toFuncField.comp M.phi).commutes c
        rw [h1, AlgHom.commutes]
        change (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).orderTop
        rw [HahnSeries.ofPowerSeries_C]
        by_cases hc0 : c = 0
        · rw [hc0, map_zero, HahnSeries.orderTop_zero]; exact le_top
        · change (0 : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ) c).orderTop
          rw [HahnSeries.orderTop_single hc0]; rfl
      | add p q hp hq =>
        rw [map_add, map_add, map_add]
        exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, M.phi_X]
        have hj0 : poleOrd Γ v (Γ.toFuncField (M.basisSec j)) = 0 := by
          have hle_j : poleOrd Γ v (Γ.toFuncField (M.basisSec j)) ≤ localModelPoleOrd M Γ v :=
            Finset.le_sup (f := fun k => poleOrd Γ v (Γ.toFuncField (M.basisSec k))) (Finset.mem_univ j)
          omega
        have hj_nn : (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (M.basisSec j))).orderTop :=
          (poleOrd_eq_zero_iff_orderTop_nonneg Γ v _).mp hj0
        simpa only [zero_add] using le_trans (add_le_add hp hj_nn) HahnSeries.orderTop_add_le_mul
    refine ⟨(poleOrd_eq_zero_iff_orderTop_nonneg Γ v Γ.xCoord).mpr (hall_nn _),
      fun i => (poleOrd_eq_zero_iff_orderTop_nonneg Γ v (Γ.XCoord i)).mpr (hall_nn _)⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin (M.N + 1) => poleOrd Γ v (Γ.toFuncField (M.basisSec j)))
  have hj_max_eq : poleOrd Γ v (Γ.toFuncField (M.basisSec j_max)) = localModelPoleOrd M Γ v := hj_max.symm
  obtain ⟨G, hG_mem, hG_hom, hG_congr⟩ :=
    exists_gen_congr_X_pow_mod_X0 M P_pts d₀ d_aff g_cent hg_cent gens hspan hk₀_ge j_max
  obtain ⟨c, hG_eq⟩ := exists_linear_comb_of_mem_span_homogeneous gens hgens_hom hG_mem hG_hom
  obtain ⟨Q_raw, hQ_raw⟩ := Ideal.mem_span_singleton.mp hG_congr
  let Q : PolyRing ℂ M.N := MvPolynomial.homogeneousComponent (k₀_gen - 1) Q_raw
  have hQ_hom : Q.IsHomogeneous (k₀_gen - 1) := MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have hdiff_hom : (G - MvPolynomial.X j_max ^ k₀_gen).IsHomogeneous k₀_gen :=
    hG_hom.sub (by simpa using (MvPolynomial.isHomogeneous_X ℂ j_max).pow k₀_gen)
  have hdiff_eq : G - MvPolynomial.X j_max ^ k₀_gen = MvPolynomial.X (0 : Fin (M.N + 1)) * Q := by
    have hcomp := congrArg (MvPolynomial.homogeneousComponent k₀_gen) hQ_raw
    rw [MvPolynomial.homogeneousComponent_of_mem hdiff_hom] at hcomp
    simp only [↓reduceIte] at hcomp
    rw [hcomp]
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_homogeneousComponent]
    have hX0_mul : ∀ f : PolyRing ℂ M.N,
        (MvPolynomial.X (0 : Fin (M.N + 1)) * f).coeff e =
          if 1 ≤ e 0 then f.coeff (e - Finsupp.single 0 1) else 0 := by
      intro f
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
      simp only [one_mul]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (by have := h1 0; simpa using this)
      · exfalso; apply h1
        intro i
        by_cases hi : i = 0
        · subst hi; simpa using h2
        · simp [Finsupp.single_eq_of_ne hi]
      · rfl
    rw [hX0_mul Q_raw, hX0_mul Q]
    by_cases h1 : 1 ≤ e 0
    · simp only [h1, ↓reduceIte, Q, MvPolynomial.coeff_homogeneousComponent]
      let e' : Fin (M.N + 1) →₀ ℕ := e - Finsupp.single 0 1
      have hdeg_sub : e'.degree + 1 = e.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => e i) (Finset.mem_univ (0 : Fin (M.N + 1)))
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun i => e' i) (Finset.mem_univ (0 : Fin (M.N + 1)))
        rw [← hsplit, ← hsplit2]
        have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (M.N + 1)), e' x =
            ∑ x ∈ Finset.univ.erase (0 : Fin (M.N + 1)), e x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          simp [e', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx0]
        rw [hrest]
        have h0 : e' 0 = e 0 - 1 := by simp [e', Finsupp.tsub_apply]
        rw [h0]; omega
      dsimp only [e'] at hdeg_sub
      by_cases hdeg : e.degree = k₀_gen
      · simp [hdeg, show (e - Finsupp.single 0 1).degree = k₀_gen - 1 by omega]
      · simp [hdeg, show (e - Finsupp.single 0 1).degree ≠ k₀_gen - 1 by omega]
    · simp [h1]
  have hbj_ne : Γ.toFuncField (M.basisSec j_max) ≠ 0 := by
    intro h0
    have hp0 : poleOrd Γ v (Γ.toFuncField (M.basisSec j_max)) = 0 := by
      rw [h0]; exact poleOrd_eq_zero_of_orderTop_nonneg Γ v (by rw [map_zero, HahnSeries.orderTop_zero]; exact le_top)
    omega
  have hbj_ord : placeOrder Γ v (Γ.toFuncField (M.basisSec j_max)) = -(localModelPoleOrd M Γ v : ℤ) := by
    have hlt : placeOrder Γ v (Γ.toFuncField (M.basisSec j_max)) < 0 := by
      by_contra hge
      push Not at hge
      have hp0 : poleOrd Γ v (Γ.toFuncField (M.basisSec j_max)) = 0 := by
        unfold poleOrd; omega
      omega
    have h1 : (poleOrd Γ v (Γ.toFuncField (M.basisSec j_max)) : ℤ) =
        -placeOrder Γ v (Γ.toFuncField (M.basisSec j_max)) := by
      unfold poleOrd; omega
    omega
  have hXpow_ord : (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X j_max ^ k₀_gen)))).orderTop =
      ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_pow, map_pow, map_pow, M.phi_X, SmoothCurveModel.orderTop_pow_eq,
      projEmbed_orderTop_eq_placeOrder Γ v hbj_ne, hbj_ord]
    have hnsmul : ∀ (n : ℕ) (z : ℤ), (n • (z : WithTop ℤ)) = (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
      intro n z
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, ih, ← WithTop.coe_add]
        congr 1; push_cast; ring
    rw [hnsmul]
    congr 1; ring
  have hQ_ge : ((-(((k₀_gen - 1) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X (0 : Fin (M.N + 1)) * Q)))).orderTop := by
    rw [map_mul, M.phi_X, M.basisSec_zero, one_mul]
    exact orderTop_phi_homogeneous_ge M Γ v hQ_hom
  have hG_ord_le : (projEmbed Γ v (Γ.toFuncField (M.phi G))).orderTop ≤
      ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) := by
    by_contra hgt
    push Not at hgt
    have hXeq : MvPolynomial.X j_max ^ k₀_gen = G - MvPolynomial.X (0 : Fin (M.N + 1)) * Q := by
      linear_combination -hdiff_eq
    have hstrict : ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) <
        ((-(((k₀_gen - 1) * localModelPoleOrd M Γ v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_lt_coe]
      have h1 : (k₀_gen - 1) * localModelPoleOrd M Γ v < k₀_gen * localModelPoleOrd M Γ v :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpole_pos
      omega
    have hQ_gt : ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) <
        (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X (0 : Fin (M.N + 1)) * Q)))).orderTop :=
      lt_of_lt_of_le hstrict hQ_ge
    have hsub_gt : ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) <
        (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.X j_max ^ k₀_gen)))).orderTop := by
      rw [hXeq, map_sub, map_sub, map_sub]
      exact lt_of_lt_of_le (lt_min hgt hQ_gt) HahnSeries.min_orderTop_le_orderTop_sub
    rw [hXpow_ord] at hsub_gt
    exact lt_irrefl _ hsub_gt
  have hex_r : ∃ r : Fin (M_gen + 1), Γ.toFuncField (M.phi (gens r)) ≠ 0 ∧
      placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) ≤ -(k₀_gen * localModelPoleOrd M Γ v : ℤ) := by
    by_contra hall
    push Not at hall
    have hsum_gt : ((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) : ℤ) : WithTop ℤ) <
        (projEmbed Γ v (Γ.toFuncField (M.phi G))).orderTop := by
      rw [hG_eq, map_sum, map_sum, map_sum]
      refine lt_of_lt_of_le ?_ (le_orderTop_finset_sum Finset.univ (fun r =>
        projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.C (c r) * gens r))))
        (a := (((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) + 1 : ℤ) : ℤ) : WithTop ℤ)) ?_)
      · rw [WithTop.coe_lt_coe]; omega
      · intro r _
        rw [map_mul, map_mul, map_mul]
        by_cases hgr0 : Γ.toFuncField (M.phi (gens r)) = 0
        · rw [hgr0, map_zero, mul_zero, HahnSeries.orderTop_zero]; exact le_top
        · have hord_gt := hall r hgr0
          have hC_ge : (0 : WithTop ℤ) ≤
              (projEmbed Γ v (Γ.toFuncField (M.phi (MvPolynomial.C (c r))))).orderTop := by
            have h1 : Γ.toFuncField (M.phi (MvPolynomial.C (c r))) = algebraMap ℂ Γ.FuncField (c r) :=
              (Γ.toFuncField.comp M.phi).commutes (c r)
            rw [h1, AlgHom.commutes]
            change (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (c r))).orderTop
            rw [HahnSeries.ofPowerSeries_C]
            by_cases hc0 : c r = 0
            · rw [hc0, map_zero, HahnSeries.orderTop_zero]; exact le_top
            · change (0 : WithTop ℤ) ≤ (HahnSeries.single (0 : ℤ) (c r)).orderTop
              rw [HahnSeries.orderTop_single hc0]; rfl
          have hgr_ge : (((-(k₀_gen * localModelPoleOrd M Γ v : ℤ) + 1 : ℤ) : ℤ) : WithTop ℤ) ≤
              (projEmbed Γ v (Γ.toFuncField (M.phi (gens r)))).orderTop := by
            rw [projEmbed_orderTop_eq_placeOrder Γ v hgr0, WithTop.coe_le_coe]; omega
          refine le_trans ?_ HahnSeries.orderTop_add_le_mul
          simpa only [zero_add] using add_le_add hC_ge hgr_ge
    exact not_lt_of_ge hG_ord_le hsum_gt
  obtain ⟨r, hr_ne, hr_le⟩ := hex_r
  have hr_mem : r ∈ Finset.univ.filter (fun j : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens j)) ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_ne⟩
  have hr_nonempty : (Finset.univ.filter (fun j : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens j)) ≠ 0)).Nonempty :=
    ⟨r, hr_mem⟩
  apply Nat.eq_zero_of_le_zero
  unfold NormalizationEulerBridge.localGenOrd
  dsimp only
  simp only [hr_nonempty, ↓reduceDIte]
  have hle_r := Finset.inf'_le (f := fun j =>
    ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens j)))).toNat) hr_mem
  have htoNat0 : ((k₀_gen * localModelPoleOrd M Γ v : ℤ) +
      placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat = 0 := by omega
  exact hle_r.trans (le_of_eq htoNat0)

/-- **Exact Normalization–LocalMult Sum Identity (`sum_normalization_localGenOrd_eq_R_mul_sum_localMult`):**
For ANY `Γ : ConcreteCurveModel A_c B_c m`, the sum of `NormalizationEulerBridge.localGenOrd` over
`localGenSupport` equals `R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v`! -/
theorem sum_normalization_localGenOrd_eq_R_mul_sum_localMult
    {k₀_gen : ℕ} (hk₀_pos : 1 ≤ k₀_gen)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) :
    ∑ v ∈ localGenSupport M gens hgens_hom Γ,
        (NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v : ℝ) =
      R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v := by
  have hsub : localGenSupport M gens hgens_hom Γ ⊆ centresPlaceFinset Γ P_pts := by
    intro v hv
    have hne : NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v ≠ 0 :=
      (localGenOrd_support_finite M gens hgens_hom Γ).mem_toFinset.mp hv
    by_contra hnot
    by_cases haff : IsAffinePlace Γ v
    · rw [normalization_localGenOrd_eq_concrete_of_isAffine M gens Γ haff] at hne
      exact hne (concrete_localGenOrd_eq_zero_of_not_mem_centres M hphi P_pts d₀ d_aff g_cent
        hg_cent gens hgens_hom hspan hk₀_ge Γ haff hnot)
    · exact hne (normalization_localGenOrd_eq_zero_of_not_isAffine hk₀_pos M hphi P_pts d₀ d_aff
        g_cent hg_cent gens hgens_hom hspan hk₀_ge Γ haff)
  have hsum_eq :
      ∑ v ∈ localGenSupport M gens hgens_hom Γ,
          (NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v : ℝ) =
        ∑ v ∈ centresPlaceFinset Γ P_pts,
          (NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v : ℝ) := by
    refine Finset.sum_subset hsub fun v _ hv_not => ?_
    have h0 : NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v = 0 := by
      by_contra hne
      exact hv_not ((localGenOrd_support_finite M gens hgens_hom Γ).mem_toFinset.mpr hne)
    simp [h0]
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨lam, haff, _, _, _⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv
  rw [normalization_localGenOrd_eq_concrete_of_isAffine M gens Γ haff,
    localGenOrd_eq_R_mul_localMult M gens Γ v]

/-- **Universal Prime Horizontal Curve Inequality from Local Curve Inequality
(`prime_hcurve_horiz_of_local_curve_ineq`):**
For `M = ConcreteProjectiveModel.mkCanonical ...` with `R` a common integer multiple of `2 * w₀`
and all `w i` (so `modelProjDegree M Γ = R * curveWeightedDegree Γ w₀ w`), ANY local curve
inequality `(1 + σ) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ curveWeightedDegree Γ w₀ w`
on affine-intersecting `Γ` automatically yields the prime horizontal curve inequality
`(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` on EVERY 1-dimensional prime saturated ideal
`I_bihom ≥ subvarietyBlowupIdeal M gens k_seg` (discharging Case (a) curves at infinity via
`curve_at_infinity_E_geom_eq_zero` and Case (b) via `NormalizationEulerBridge` +
`sum_normalization_localGenOrd_eq_R_mul_sum_localMult`!). -/
theorem prime_hcurve_horiz_of_local_curve_ineq
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * w₀ * (k : ℝ) = R)
    (hki_div : ∀ i : Fin m, ∃ k : ℕ, w i * (k : ℝ) = R)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c m,
      (1 + σ) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) gens Γ v) ≤
        curveWeightedDegree Γ w₀ w)
    (I_bihom : Ideal (BihomRing
      (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupIdeal
      (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
      gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb
      (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N
      M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    (1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw
  have hRoot' : subvarietyBlowupRoot M gens k_seg ≤ I_bihom := hRoot
  rcases prime_horizontal_curve_model hk_seg hΔ M hphi P_pts d₀ d_aff g_cent hg_cent
    gens hgens_hom hspan hk₀_ge I_bihom hMem hRoot' hPrime hdim1 Q hQ hA_pos with
    ⟨_, hE0⟩ | ⟨hX0, Γ, hΓp⟩
  · rw [hE0, mul_zero]; exact hA_pos.le
  · have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot'
    have hgens_nz := exists_gen_notMem_base_of_centreIdeal M hphi P_pts d₀ d_aff g_cent hg_cent
      gens hspan hk₀_ge I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp
    have hA_ge : modelProjDegree M Γ ≤
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) :=
      modelProjDegree_le_A_geom hk_seg M hphi gens hgens_hom I_bihom hMem hRoot' hPrime hdim1
        hX0 hgens_nz Γ hΓp Q hQ
    have hE_le : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
        R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v := by
      calc snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen))
          ≤ ∑ v ∈ localGenSupport M gens hgens_hom Γ,
              (NormalizationEulerBridge.localGenOrd M gens k₀_gen Γ v : ℝ) :=
            E_geom_le_sum_local_gen_vanishing hk_seg M hphi gens hgens_hom I_bihom hMem hRoot'
              hPrime hdim1 hX0 hgens_nz Γ hΓp Q hQ
        _ = R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v :=
            sum_normalization_localGenOrd_eq_R_mul_sum_localMult hk₀_pos M hphi P_pts d₀ d_aff
              g_cent hg_cent gens hgens_hom hspan hk₀_ge Γ
    have hk0_div' : ∃ n₀ : ℕ, R = (n₀ : ℝ) * (2 * w₀) := by
      rcases hk0_div with ⟨k, hk⟩; exact ⟨k, by linarith⟩
    have hki_div' : ∀ i : Fin m, ∃ n_i : ℕ, R = (n_i : ℝ) * w i := fun i => by
      rcases hki_div i with ⟨k, hk⟩; exact ⟨k, by linarith⟩
    have hdeg_eq : modelProjDegree M Γ = R * curveWeightedDegree Γ w₀ w :=
      mkCanonical_exact_R_mul_curveWeightedDegree_eq_modelProjDegree Γ hk0_div' hki_div'
    have hloc := hlocal Γ
    have h1σ_nn : 0 ≤ 1 + σ := by linarith
    calc (1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen))
        ≤ (1 + σ) * (R * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) :=
          mul_le_mul_of_nonneg_left hE_le h1σ_nn
      _ = R * ((1 + σ) * ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) := by ring
      _ ≤ R * curveWeightedDegree Γ w₀ w := mul_le_mul_of_nonneg_left hloc hR.le
      _ = modelProjDegree M Γ := hdeg_eq.symm
      _ ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := hA_ge

end NormalizationLocalMultBridge

/-! ### Section 2: Hypersurface (`k = 1`) Weighted Bézout Colength Comparisons -/

section HypersurfaceColength

/-- **Unconditional `k = 1` Affine-Slice Colength Comparison (`colength_comparison_hypersurface_affine`):**
Combines `WeightedBezout.colength_ge_simplex_volume` (at `k = 1`) with
`WeightedBezout.colength_le_univariate` via any surjective `ℂ`-linear completion map
`ℂ[X] ⧸ (f) ↠ ℂ[[T]] ⧸ I_pow` to deduce `w_a ≤ (ℓ₀ / σ') * v_b` (explicit `C = 1`). -/
theorem colength_comparison_hypersurface_affine
    {w_a v_b N' σ' ℓ₀ : ℝ} (hw_a : 0 < w_a) (hv_b : 0 < v_b)
    (hN' : 0 < N') (hσ' : 0 < σ') (hℓ₀ : 0 < ℓ₀)
    {f : Polynomial ℂ} (hf : f ≠ 0) (hdeg : w_a * (f.natDegree : ℝ) ≤ N')
    (I_pow : Ideal (MvPowerSeries (Fin 1) ℂ))
    (hI_pow : I_pow ≤ weightGeIdeal (fun _ : Fin 1 => v_b) (fun _ => hv_b.le) (σ' * N' / ℓ₀))
    (φ : (Polynomial ℂ ⧸ Ideal.span {f}) →ₗ[ℂ] (MvPowerSeries (Fin 1) ℂ ⧸ I_pow))
    (hφ : Function.Surjective φ) :
    w_a ≤ (ℓ₀ / σ') * v_b := by
  have _ : Module.Finite ℂ (Polynomial ℂ ⧸ Ideal.span {f}) := poly_quotient_finite hf
  have _ : Module.Finite ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) :=
    Module.Finite.of_surjective φ hφ
  have hlow := colength_ge_simplex_volume (m := 0) (fun _ : Fin 1 => v_b) (fun _ => hv_b)
    (by positivity) I_pow hI_pow
  have hsurj : (Module.finrank ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) : ℝ) ≤
      (Module.finrank ℂ (Polynomial ℂ ⧸ Ideal.span {f}) : ℝ) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_surjective hφ
  have hhigh : (Module.finrank ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) : ℝ) ≤
      (1 : ℝ) * (N') ^ 1 / ∏ _ : Fin 1, w_a := by
    simpa only [pow_one, one_mul, Finset.univ_unique, Finset.prod_singleton] using
      hsurj.trans (colength_le_univariate hf hw_a hdeg)
  have hbd := lemma_4_3_weight_product_bound (k := 1) (C := 1)
    (fun _ : Fin 1 => w_a) (fun _ : Fin 1 => v_b) (fun _ => hw_a) (fun _ => hv_b)
    hN' hσ' hℓ₀ hlow hhigh
  simpa using hbd

/-- **Unconditional `k = 1` Elliptic-Slice Colength Comparison (`colength_comparison_hypersurface_elliptic`):**
Combines `WeightedBezout.colength_ge_simplex_volume` (at `k = 1`) with
`WeightedBezout.elliptic_slice_dim_le` via any surjective `ℂ`-linear completion map
`WeierstrassCoordRing ℂ A B ⧸ (f) ↠ ℂ[[T]] ⧸ I_pow` to deduce `w₀ ≤ (ℓ₀ / σ') * v_b`. -/
theorem colength_comparison_hypersurface_elliptic
    {A B : ℂ} {w₀ v_b N' σ' ℓ₀ : ℝ} (hw₀ : 0 < w₀) (hv_b : 0 < v_b)
    (hN' : 0 < N') (hσ' : 0 < σ') (hℓ₀ : 0 < ℓ₀)
    {f : WeierstrassCoordRing ℂ A B} (hf : f ≠ 0) {D : ℕ}
    (hwt : WeierstrassCoordRing.polarWeight f ≤ D) (hD : w₀ * (D : ℝ) ≤ N')
    (I_pow : Ideal (MvPowerSeries (Fin 1) ℂ))
    (hI_pow : I_pow ≤ weightGeIdeal (fun _ : Fin 1 => v_b) (fun _ => hv_b.le) (σ' * N' / ℓ₀))
    (φ : (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) →ₗ[ℂ] (MvPowerSeries (Fin 1) ℂ ⧸ I_pow))
    (hφ : Function.Surjective φ) :
    w₀ ≤ (ℓ₀ / σ') * v_b := by
  obtain ⟨_, _, hfin_E, hdim_E⟩ := elliptic_slice_dim_le hf hwt
  have _ : Module.Finite ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) := hfin_E
  have _ : Module.Finite ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) :=
    Module.Finite.of_surjective φ hφ
  have hlow := colength_ge_simplex_volume (m := 0) (fun _ : Fin 1 => v_b) (fun _ => hv_b)
    (by positivity) I_pow hI_pow
  have hsurj : (Module.finrank ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) : ℝ) ≤
      (Module.finrank ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) : ℝ) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_surjective hφ
  have hdim_R : (Module.finrank ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hdim_E
  have hD_div : (D : ℝ) ≤ N' / w₀ := (le_div_iff₀ hw₀).mpr (by linarith)
  have hhigh : (Module.finrank ℂ (MvPowerSeries (Fin 1) ℂ ⧸ I_pow) : ℝ) ≤
      (1 : ℝ) * (N') ^ 1 / ∏ _ : Fin 1, w₀ := by
    simpa only [pow_one, one_mul, Finset.univ_unique, Finset.prod_singleton] using
      hsurj.trans (hdim_R.trans hD_div)
  have hbd := lemma_4_3_weight_product_bound (k := 1) (C := 1)
    (fun _ : Fin 1 => w₀) (fun _ : Fin 1 => v_b) (fun _ => hw₀) (fun _ => hv_b)
    hN' hσ' hℓ₀ hlow hhigh
  simpa using hbd

end HypersurfaceColength

/-! ### Section 3: Origin-Period Off-Line Bounds -/

section OriginPeriodOffLineBounds

/-- **Unconditional Non-Constant Elliptic Coordinate Bound (`originPeriod_nonConst_x_bound`):**
In the origin-period setup where all centres `P_pts lam` share a common elliptic basepoint
`x₀_base` (`∀ lam, (P_pts lam).x₀ = x₀_base`), if `¬ IsConstOnCurve Γ` (`x` is nonconstant on `Γ`),
then `x - x₀_base ∉ Γ.p` has polar weight `2 * P.w₀` and vanishes to order `≥ P.v₀ * localMult` at
every place `v ∈ centresPlaceFinset Γ P_pts`, yielding **100% unconditionally**:
`(P.v₀ : ℝ) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ 2 * (P.w₀ : ℝ) * curveWeightedDegree Γ (P.w₀ : ℝ) w`. -/
theorem originPeriod_nonConst_x_bound
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP_inj : Function.Injective P_pts)
    (x₀_base : ℂ) (hx₀_all : ∀ lam : Fin P.K, (P_pts lam).x₀ = x₀_base)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hnot_const : ¬ IsConstOnCurve Γ) :
    (P.v₀ : ℝ) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      (2 * (P.w₀ : ℝ)) * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  let lam0 : Fin P.K := ⟨0, P.hK_ge1⟩
  let fx : R_EA A_c B_c P.m := xShift (P_pts lam0)
  have hfx_not : fx ∉ Γ.p := by
    intro hmem
    apply hnot_const
    refine ⟨(P_pts lam0).x₀, ?_⟩
    have h0 : Γ.toFuncField fx = 0 := (toFuncField_eq_zero_iff_mem Γ fx).mpr hmem
    have hxs : fx = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam0).x₀) := by
      simp [fx, xShift, map_sub]
    rw [hxs, map_sub] at h0
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam0).x₀)) =
        algebraMap ℂ Γ.FuncField (P_pts lam0).x₀ := Γ.toFuncField.commutes _
    rw [hC] at h0
    exact sub_eq_zero.mp h0
  have hfx_eq : ∀ lam : Fin P.K, xShift (P_pts lam) = fx := fun lam => by
    simp only [fx, xShift, hx₀_all lam, hx₀_all lam0]
  have hsum_le : (P.v₀ : ℝ) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      ∑ v ∈ centresPlaceFinset Γ P_pts, (zeroOrd Γ v (Γ.toFuncField fx) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv
    have hbd := (vWeight_mul_localMult_le_orderTop P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
      d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hv_over).1
    rw [hfx_eq lam] at hbd
    exact hbd hfx_not
  have hpol : InPolarSectionSpace (P.w₀ : ℝ) w (2 * (P.w₀ : ℝ)) fx :=
    inPolarSectionSpace_xShift (nonCircular_hw₀_pos P) w (P_pts lam0)
  exact concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw
    (by linarith [nonCircular_hw₀_pos P]) (centresPlaceFinset Γ P_pts) hpol hfx_not hsum_le

/-- **Unconditional Off-Line Hyperplane Bound (`originPeriod_offLine_hyperplane_bound`):**
When `IsConstOnCurve Γ` (`Γ ⊂ {Q₀} × 𝔸^m`) and `Γ` is NOT contained in the period line
`L = {X_j = (r_j / r_{i₀}) X_{i₀}}`, there exists a coordinate `j : Fin P.m` such that
`f_j := X_j - (r_j / r_{i₀}) X_{i₀} ∉ Γ.p`, yielding **100% unconditionally**:
`(min (w j) (w i₀) / (P.θ : ℝ)) * H_sum ≤ max (w j) (w i₀) * curveWeightedDegree Γ (P.w₀ : ℝ) w`. -/
theorem originPeriod_offLine_hyperplane_bound
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (i₀ : Fin P.m) (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_i0 : r_vec i₀ ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hx_const : IsConstOnCurve Γ)
    (hnot_line : ¬ ∀ j : Fin P.m,
      MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j / r_vec i₀)) *
        MvPolynomial.X i₀ ∈ Γ.p) :
    ∃ j : Fin P.m,
      (min (w j) (w i₀) / (P.θ : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
        max (w j) (w i₀) * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => by
    have hc : (P_pts l₁).c i₀ = (P_pts l₂).c i₀ := by rw [h]
    rw [hP_c l₁ i₀, hP_c l₂ i₀] at hc
    exact hlam_inj (mul_right_cancel₀ hr_i0 hc)
  push Not at hnot_line
  obtain ⟨j, hj_not⟩ := hnot_line
  refine ⟨j, ?_⟩
  let α : ℂ := r_vec j / r_vec i₀
  let fj : R_EA A_c B_c P.m :=
    MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α) * MvPolynomial.X i₀
  have hfj_not : fj ∉ Γ.p := hj_not
  have hfj_pol : InPolarSectionSpace (P.w₀ : ℝ) w (max (w j) (w i₀)) fj := by
    intro d hd
    have hcoeff_sub : fj.coeff d =
        (MvPolynomial.X j : R_EA A_c B_c P.m).coeff d -
          (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α) * MvPolynomial.X i₀ :
            R_EA A_c B_c P.m).coeff d := by
      simp [fj]
    by_cases hdj : d = Finsupp.single j 1
    · subst hdj
      have hpw : WeierstrassCoordRing.polarWeight (fj.coeff (Finsupp.single j 1)) = 0 := by
        rw [hcoeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases hji : j = i₀
        · subst hji
          simp only [↓reduceIte, mul_one]
          have hsub : (1 : WeierstrassCoordRing ℂ A_c B_c) - WeierstrassCoordRing.ofBase A_c B_c α =
              WeierstrassCoordRing.ofBase A_c B_c (1 - α) := by
            apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
          rw [hsub]; unfold WeierstrassCoordRing.polarWeight; simp [WeierstrassCoordRing.ofBase]
        · have hne : Finsupp.single i₀ (1 : ℕ) ≠ Finsupp.single j 1 := by
            intro h
            have h1 := congrArg (fun f : Fin P.m →₀ ℕ => f j) h
            simp [Ne.symm hji] at h1
          simp only [↓reduceIte, hne, mul_zero, sub_zero]
          unfold WeierstrassCoordRing.polarWeight; simp
      have hsum : ∑ k : Fin P.m, w k * ((Finsupp.single j (1 : ℕ)) k : ℝ) = w j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Finsupp.single_eq_of_ne hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hpw, Nat.cast_zero, mul_zero, zero_add, hsum]
      exact le_max_left _ _
    · by_cases hdi : d = Finsupp.single i₀ 1
      · subst hdi
        have hpw : WeierstrassCoordRing.polarWeight (fj.coeff (Finsupp.single i₀ 1)) = 0 := by
          rw [hcoeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          simp only [Ne.symm hdj, ↓reduceIte, mul_one, zero_sub]
          have hneg : -(WeierstrassCoordRing.ofBase A_c B_c α) = WeierstrassCoordRing.ofBase A_c B_c (-α) := by
            apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
          rw [hneg]; unfold WeierstrassCoordRing.polarWeight; simp [WeierstrassCoordRing.ofBase]
        have hsum : ∑ k : Fin P.m, w k * ((Finsupp.single i₀ (1 : ℕ)) k : ℝ) = w i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro k _ hki; simp [Finsupp.single_eq_of_ne hki]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hpw, Nat.cast_zero, mul_zero, zero_add, hsum]
        exact le_max_right _ _
      · exfalso; apply hd
        rw [hcoeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        simp [Ne.symm hdj, Ne.symm hdi]
  rcases hx_const with ⟨cx, hcx⟩
  have hsum_le : (min (w j) (w i₀) / (P.θ : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      ∑ v ∈ centresPlaceFinset Γ P_pts, (zeroOrd Γ v (Γ.toFuncField fj) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv
    rcases hv_over with ⟨haff, hx_v, hy_v, hX_v⟩
    have hx0_eq : (P_pts lam).x₀ = cx := by
      have hx_eq : placePowerSeries Γ v haff (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
          PowerSeries.C cx := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        rw [ofPowerSeries_placePowerSeries]
        change projEmbed Γ v Γ.xCoord = algebraMap ℂ (LaurentSeries ℂ) cx
        rw [hcx, AlgHom.commutes]
      rw [← hx_v, placeResidue_apply, hx_eq]; simp
    have hxShift_zero : Γ.toFuncField (xShift (P_pts lam)) = 0 := by
      have hxs : xShift (P_pts lam) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀) := by simp [xShift, map_sub]
      rw [hxs, map_sub]
      change Γ.xCoord - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀)) = 0
      rw [hcx, hx0_eq]
      have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c cx)) =
          algebraMap ℂ Γ.FuncField cx := Γ.toFuncField.commutes cx
      rw [hC, sub_self]
    have hcoord_eq : ∀ k : Fin P.m, Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) k) =
        Γ.toFuncField (MvPolynomial.X k - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k))) := by
      intro k
      unfold coordShift
      have hpoly0 : Γ.toFuncField (polyOfXShift (P_pts lam) (g_cent lam k)) = 0 := by
        unfold polyOfXShift
        change Γ.toFuncField.toRingHom (Polynomial.eval₂ _ _ _) = 0
        rw [Polynomial.hom_eval₂]
        have hcomp : Γ.toFuncField.toRingHom.comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A_c B_c)) =
            algebraMap ℂ Γ.FuncField := by ext c; exact Γ.toFuncField.commutes c
        have hx0' : Γ.toFuncField.toRingHom (xShift (P_pts lam)) = 0 := hxShift_zero
        rw [hcomp, hx0', Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hg_cent lam k, map_zero]
      rw [map_sub, hpoly0, sub_zero]
    have hfj_split : fj =
        (MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c j))) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α) *
          (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c i₀))) := by
      have hαc : α * (P_pts lam).c i₀ = (P_pts lam).c j := by
        rw [hP_c lam i₀, hP_c lam j]
        dsimp only [α]
        field_simp [hr_i0]
      have hC_mul : (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α) : R_EA A_c B_c P.m) *
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c i₀)) =
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c j)) := by
        rw [← map_mul, ← map_mul, hαc]
      dsimp only [fj]
      linear_combination -hC_mul
    have hfj_ne : Γ.toFuncField fj ≠ 0 := mt (toFuncField_eq_zero_iff_mem Γ _).mp hfj_not
    have hfj_nn := isAffinePlace_orderTop_nonneg Γ haff fj
    rw [projEmbed_orderTop_eq_placeOrder Γ v hfj_ne] at hfj_nn
    have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField fj) := WithTop.coe_le_coe.mp hfj_nn
    have hz_eq : (zeroOrd Γ v (Γ.toFuncField fj) : ℤ) = placeOrder Γ v (Γ.toFuncField fj) :=
      Int.toNat_of_nonneg hord_nn
    have hterm_ge : ∀ k : Fin P.m, min (w j) (w i₀) ≤ w k →
        ((Nat.ceil ((min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v) : ℤ) : WithTop ℤ) ≤
          (projEmbed Γ v (Γ.toFuncField (MvPolynomial.X k -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k))))).orderTop := by
      intro k hwk
      by_cases hmem : MvPolynomial.X k - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)) ∈ Γ.p
      · rw [(toFuncField_eq_zero_iff_mem Γ _).mpr hmem, map_zero, HahnSeries.orderTop_zero]; exact le_top
      · have hk_not : coordShift (P_pts lam) (g_cent lam) k ∉ Γ.p := by
          intro hm
          have h0 : Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) k) = 0 :=
            (toFuncField_eq_zero_iff_mem Γ _).mpr hm
          rw [hcoord_eq k] at h0
          exact hmem ((toFuncField_eq_zero_iff_mem Γ _).mp h0)
        have hbd := (vWeight_mul_localMult_le_orderTop P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
          d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ
          ⟨haff, hx_v, hy_v, hX_v⟩).2 k hk_not
        rw [hcoord_eq k] at hbd
        have hmin_le : (min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v ≤
            (zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X k -
              MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))) : ℝ) := by
          have hdiv : min (w j) (w i₀) / (P.θ : ℝ) ≤ w k / (P.θ : ℝ) :=
            div_le_div_of_nonneg_right hwk P.hθ0.le
          exact (mul_le_mul_of_nonneg_right hdiv (localMult_nonneg M gens Γ v)).trans hbd
        have hceil_le : Nat.ceil ((min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v) ≤
            zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X k -
              MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))) :=
          Nat.ceil_le.mpr hmin_le
        have hne_k : Γ.toFuncField (MvPolynomial.X k -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k))) ≠ 0 :=
          mt (toFuncField_eq_zero_iff_mem Γ _).mp hmem
        have hnn_k := isAffinePlace_orderTop_nonneg Γ haff (MvPolynomial.X k - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))
        rw [projEmbed_orderTop_eq_placeOrder Γ v hne_k] at hnn_k ⊢
        have hord_k_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField (MvPolynomial.X k -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))) :=
          WithTop.coe_le_coe.mp hnn_k
        have hzk : (zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X k -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))) : ℤ) =
            placeOrder Γ v (Γ.toFuncField (MvPolynomial.X k -
              MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c k)))) :=
          Int.toNat_of_nonneg hord_k_nn
        rw [WithTop.coe_le_coe, ← hzk]
        exact_mod_cast hceil_le
    have h1 := hterm_ge j (min_le_left _ _)
    have h2 : ((Nat.ceil ((min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ v (Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α) *
          (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c i₀)))))).orderTop := by
      rw [map_mul, map_mul]
      have hα_nn := isAffinePlace_orderTop_nonneg Γ haff (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c α))
      refine le_trans ?_ HahnSeries.orderTop_add_le_mul
      simpa only [zero_add] using add_le_add hα_nn (hterm_ge i₀ (min_le_right _ _))
    have hfj_ge : ((Nat.ceil ((min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ v (Γ.toFuncField fj)).orderTop := by
      rw [hfj_split, map_sub, map_sub]
      exact le_trans (le_min h1 h2) HahnSeries.min_orderTop_le_orderTop_sub
    rw [projEmbed_orderTop_eq_placeOrder Γ v hfj_ne, ← hz_eq, WithTop.coe_le_coe] at hfj_ge
    have hnat : Nat.ceil ((min (w j) (w i₀) / (P.θ : ℝ)) * localMult M gens Γ v) ≤
        zeroOrd Γ v (Γ.toFuncField fj) := by exact_mod_cast hfj_ge
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  exact concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw
    (le_max_of_le_left (hw j).le) (centresPlaceFinset Γ P_pts) hfj_pol hfj_not hsum_le

end OriginPeriodOffLineBounds

/-! ### Section 4: Automatic Generator Non-Vanishing & Fixed-`g` Jet Surjectivity Wiring -/

section FixedGJetSurjectivity

variable {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- **Automatic Generator Non-Vanishing on Base Model (`exists_gen_notMem_baseModelIdeal`):**
Whenever `M.phi` is surjective and `gens` spans `idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen`
with `∑ lam, (2 * d₀ lam + (∑ i, d_aff lam i) + 1) ≤ k₀_gen`, there exists `j₀` with
`gens j₀ ∉ baseModelIdeal M` (hence `gens j₀ ≠ 0` and
`MemBlowupBihom gens k_seg (subvarietyBlowupIdeal M gens k_seg)`!). -/
theorem exists_gen_notMem_baseModelIdeal
    {k₀_gen : ℕ}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen) :
    ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M := by
  have hex_nc : ∃ j_nc : Fin (M.N + 1), ∀ c : ℂ,
      M.basisSec j_nc ≠ algebraMap ℂ (R_EA A_c B_c m) c := by
    by_contra hall
    push Not at hall
    choose c_j hc_j using hall
    have hall_const : ∀ r : R_EA A_c B_c m, ∃ c : ℂ, r = algebraMap ℂ (R_EA A_c B_c m) c := by
      intro r
      obtain ⟨P_r, rfl⟩ := hphi r
      induction P_r using MvPolynomial.induction_on with
      | C c => exact ⟨c, M.phi.commutes c⟩
      | add p q hp hq =>
        rcases hp with ⟨c₁, hc₁⟩; rcases hq with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add]⟩
      | mul_X p j hp =>
        rcases hp with ⟨c₁, hc₁⟩
        exact ⟨c₁ * c_j j, by rw [map_mul, hc₁, M.phi_X, hc_j j, map_mul]⟩
    obtain ⟨c, hc⟩ := hall_const (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))
    have hcoeff0 := congrArg (fun f : R_EA A_c B_c m => (f.coeff 0).p) hc
    simp only [MvPolynomial.coeff_C, ↓reduceIte] at hcoeff0
    have hdeg := congrArg Polynomial.natDegree hcoeff0
    have h1 : (WeierstrassCoordRing.xGen A_c B_c).p.natDegree = 1 := by
      simp [WeierstrassCoordRing.xGen]
    have h2 : ((algebraMap ℂ (R_EA A_c B_c m) c).coeff 0).p.natDegree = 0 := by
      have hC : algebraMap ℂ (R_EA A_c B_c m) c = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) := rfl
      rw [hC, MvPolynomial.coeff_C]
      simp [WeierstrassCoordRing.ofBase]
    omega
  obtain ⟨j_nc, hj_nc⟩ := hex_nc
  let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1
  let D_tot : ℕ := ∑ lam : Λ, D lam
  let L : Λ → PolyRing ℂ M.N := fun lam =>
    MvPolynomial.X j_nc - MvPolynomial.C (modelPoint M (P_pts lam) j_nc) * MvPolynomial.X 0
  have hL_hom : ∀ lam, (L lam).IsHomogeneous 1 := fun lam => by
    have h1 : (MvPolynomial.X j_nc : PolyRing ℂ M.N).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ j_nc
    have h2 : (MvPolynomial.C (modelPoint M (P_pts lam) j_nc) * MvPolynomial.X 0 :
        PolyRing ℂ M.N).IsHomogeneous 1 := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
    exact h1.sub h2
  have hL_max : ∀ lam, M.phi (L lam) ∈ maxIdeal (P_pts lam) := fun lam => by
    rw [mem_maxIdeal_iff, ← eval_modelPoint_eq_evalPoint_phi]
    simp [L, modelPoint_zero]
  let G : PolyRing ℂ M.N := MvPolynomial.X (0 : Fin (M.N + 1)) ^ (k₀_gen - D_tot) * ∏ lam : Λ, L lam ^ D lam
  have hprod_hom : (∏ lam : Λ, L lam ^ D lam).IsHomogeneous D_tot := by
    have hgen : ∀ s : Finset Λ, (∏ lam ∈ s, L lam ^ D lam).IsHomogeneous (∑ lam ∈ s, D lam) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (M.N + 1)) ℂ
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_pow : (L a ^ D a).IsHomogeneous (D a) := by
          simpa using (hL_hom a).pow (D a)
        exact ha_pow.mul ih
    exact hgen Finset.univ
  have hG_hom : G.IsHomogeneous k₀_gen := by
    have h1 : (MvPolynomial.X (0 : Fin (M.N + 1)) ^ (k₀_gen - D_tot) :
        PolyRing ℂ M.N).IsHomogeneous (k₀_gen - D_tot) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (k₀_gen - D_tot)
    have h2 := h1.mul hprod_hom
    rw [Nat.sub_add_cancel hk₀_ge] at h2
    exact h2
  have hG_J1 : G ∈ concreteCentreIdeal M P_pts d₀ d_aff g_cent 1 := by
    rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hG_hom, Ideal.mem_iInf]
    intro lam
    rw [pow_one]
    have hL_pow : M.phi (L lam ^ D lam) ∈ centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) := by
      rw [map_pow]
      exact maxIdeal_pow_le_centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam)
        (hg_cent lam) (Ideal.pow_mem_pow (hL_max lam) (D lam))
    have hdiv : L lam ^ D lam ∣ G :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun lam' => L lam' ^ D lam') (Finset.mem_univ lam)) _
    rcases hdiv with ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ hL_pow
  have hG_span : G ∈ Ideal.span (Set.range gens) := by
    rw [hspan]
    refine ⟨hG_J1, fun d hd => ?_⟩
    rw [MvPolynomial.homogeneousComponent_of_mem hG_hom]
    simp [show d ≠ k₀_gen by omega]
  have hG_phi_ne : M.phi G ≠ 0 := by
    dsimp only [G]
    rw [map_mul, map_pow, M.phi_X, M.basisSec_zero, one_pow, one_mul, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro lam _
    rw [map_pow]
    refine pow_ne_zero (D lam) ?_
    dsimp only [L]
    rw [map_sub, map_mul, M.phi_X, M.phi_X, M.basisSec_zero, mul_one]
    have hC : M.phi (MvPolynomial.C (modelPoint M (P_pts lam) j_nc)) =
        algebraMap ℂ (R_EA A_c B_c m) (modelPoint M (P_pts lam) j_nc) := M.phi.commutes _
    rw [hC]
    exact sub_ne_zero.mpr (hj_nc _)
  have hG_not_base : G ∉ baseModelIdeal M := by
    intro hmem
    rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥ hG_hom, Ideal.mem_bot] at hmem
    exact hG_phi_ne hmem
  by_contra hall
  push Not at hall
  have hle : Ideal.span (Set.range gens) ≤ baseModelIdeal M := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    exact hall r
  exact hG_not_base (hle hG_span)

/-- Helper: `1 ≤ weightedSegreDim M.N M_gen k_seg` whenever `M.phi` is surjective and `1 ≤ k_seg`. -/
lemma weightedSegreDim_ge_one_of_surj
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi) {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) :
    1 ≤ weightedSegreDim M.N M_gen k_seg := by
  have hN_pos : 1 ≤ M.N := by
    by_contra hlt
    have hN0 : M.N = 0 := by omega
    have hall_const : ∀ r : R_EA A_c B_c m, ∃ c : ℂ, r = algebraMap ℂ (R_EA A_c B_c m) c := by
      intro r
      obtain ⟨P_r, rfl⟩ := hphi r
      induction P_r using MvPolynomial.induction_on with
      | C c => exact ⟨c, M.phi.commutes c⟩
      | add p q hp hq =>
        rcases hp with ⟨c₁, hc₁⟩; rcases hq with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add]⟩
      | mul_X p j hp =>
        rcases hp with ⟨c₁, hc₁⟩
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        exact ⟨c₁, by rw [map_mul, hc₁, M.phi_X, M.basisSec_zero, mul_one]⟩
    obtain ⟨c, hc⟩ := hall_const (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))
    have hcoeff0 := congrArg (fun f : R_EA A_c B_c m => (f.coeff 0).p) hc
    simp only [MvPolynomial.coeff_C, ↓reduceIte] at hcoeff0
    have hdeg := congrArg Polynomial.natDegree hcoeff0
    have h1 : (WeierstrassCoordRing.xGen A_c B_c).p.natDegree = 1 := by simp [WeierstrassCoordRing.xGen]
    have h2 : ((algebraMap ℂ (R_EA A_c B_c m) c).coeff 0).p.natDegree = 0 := by
      have hC : algebraMap ℂ (R_EA A_c B_c m) c = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) := rfl
      rw [hC, MvPolynomial.coeff_C]
      simp [WeierstrassCoordRing.ofBase]
    omega
  unfold weightedSegreDim
  have hcard_ge2 : 2 ≤ Fintype.card (DegIndex M.N k_seg × Fin (M_gen + 1)) := by
    let idx1 : Fin (M.N + 1) := ⟨1, by omega⟩
    have hidx1_ne : idx1 ≠ (0 : Fin (M.N + 1)) := by
      intro h; have := congrArg Fin.val h; simp [idx1] at this
    let e0 : DegIndex M.N k_seg := ⟨Finsupp.single 0 k_seg, by simp⟩
    let e1 : DegIndex M.N k_seg := ⟨Finsupp.single idx1 k_seg, by simp⟩
    have hne : (e0, (0 : Fin (M_gen + 1))) ≠ (e1, (0 : Fin (M_gen + 1))) := by
      intro h
      have h1 := congrArg (fun p => p.1.1 0) h
      dsimp only [e0, e1] at h1
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hidx1_ne.symm] at h1
      omega
    have h2 : ({(e0, (0 : Fin (M_gen + 1))), (e1, (0 : Fin (M_gen + 1)))} :
        Finset (DegIndex M.N k_seg × Fin (M_gen + 1))).card = 2 :=
      Finset.card_pair hne
    calc 2 = ({(e0, (0 : Fin (M_gen + 1))), (e1, (0 : Fin (M_gen + 1)))} :
            Finset (DegIndex M.N k_seg × Fin (M_gen + 1))).card := h2.symm
      _ ≤ Fintype.card (DegIndex M.N k_seg × Fin (M_gen + 1)) := Finset.card_le_univ _
  omega

/-- **End-to-End Fixed-`g` Jet Surjectivity from Local Curve Inequality
(`fixed_g_jet_surjective_of_local_curve_ineq`):**
Wires `prime_hcurve_horiz_of_local_curve_ineq`, `exists_gen_notMem_baseModelIdeal`,
`BivariateCombinedInduction.bivariate_nakai_H1_vanishing_of_root`, and
`SubvarietyLerayEdge.canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero` into a single
unconditional theorem proving eventual surjectivity of `ev_formal n` at exact scale `n * R`! -/
theorem fixed_g_jet_surjective_of_local_curve_ineq
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    {σ : ℚ} (hσ : 0 < σ)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * w₀ * (k : ℝ) = R)
    (hki_div : ∀ i : Fin m, ∃ k : ℕ, w i * (k : ℝ) = R)
    {Λ : Type*} [Fintype Λ]
    (P_pts : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P_pts)
    (hy₀ : ∀ lam : Λ, (P_pts lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c m,
      (1 + (σ : ℝ)) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) gens Γ v) ≤
        curveWeightedDegree Γ w₀ w)
    (ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R))
      (lam : Λ),
      ev_formal n s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P_pts lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g_cent lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) ^ n) s.1))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, Function.Surjective (ev_formal n) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw
  have hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M :=
    exists_gen_notMem_baseModelIdeal M hphi P_pts d₀ d_aff g_cent hg_cent gens hspan hk₀_ge
  have hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hgen_not
    exact ⟨j₀, fun h0 => hj₀ (h0 ▸ (baseModelIdeal M).zero_mem)⟩
  have hI_root_mem : MemBlowupBihom gens k_seg (subvarietyBlowupIdeal M gens k_seg) :=
    subvarietyBlowupIdeal_memBlowupBihom M gens hgens_hom k_seg hgen_not
  have hN' : 1 ≤ weightedSegreDim M.N M_gen k_seg :=
    weightedSegreDim_ge_one_of_surj M hphi hk_seg
  have hσR : (0 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ.le
  have hH1_sub := bivariate_nakai_H1_vanishing_of_root hk_seg hk₀_pos hσ hN' gens hgens_hom hgen_ne
    (subvarietyBlowupIdeal M gens k_seg) hI_root_mem
    (fun I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos =>
      prime_hcurve_horiz_of_local_curve_ineq hk_seg hk₀_pos hσR hΔ hR0 hRw hk0_div hki_div
        P_pts d₀ d_aff g_cent hg_cent gens hgens_hom hspan hk₀_ge hlocal
        I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos)
  exact canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero hk_seg hR0 hRw
    P_pts hP hy₀ d₀ d_aff g_cent hg_cent v hv d_all hd0 hds hd_all
    gens hgens_hom hspan hgen_not hH1_sub ev_formal hev_formal

/-- **Non-Torsion Prime Horizontal Curve Inequality (`nonTorsion_prime_hcurve_horiz_of_local_ineq`):**
Specialization of `prime_hcurve_horiz_of_local_curve_ineq` to `P : NonCircularParams` with
`σ = nonCircularSigma P`. -/
theorem nonTorsion_prime_hcurve_horiz_of_local_ineq
    {e k_seg k₀_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * (P.w₀ : ℝ) * (k : ℝ) = R)
    (hki_div : ∀ i : Fin P.m, ∃ k : ℕ, w i * (k : ℝ) = R)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (d₀ : Fin P.K → ℕ) (d_aff : Fin P.K → Fin P.m → ℕ) (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Fin P.K, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c P.m,
      (1 + (nonCircularSigma P : ℝ)) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
              gens Γ v) ≤
        curveWeightedDegree Γ (P.w₀ : ℝ) w)
    (I_bihom : Ideal (BihomRing
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupIdeal
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
      gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N
      M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    (1 + (nonCircularSigma P : ℝ)) *
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) :=
  prime_hcurve_horiz_of_local_curve_ineq hk_seg hk₀_pos (nonCircularSigma_pos_real P).le
    hΔ hR0 hRw hk0_div hki_div P_pts d₀ d_aff g_cent hg_cent gens hgens_hom hspan hk₀_ge hlocal
    I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos

/-- **Non-Torsion Fixed-`g` Jet Surjectivity (`nonTorsion_fixed_g_jet_surjective_of_local_ineq`):**
End-to-end fixed-`g` jet surjectivity for the non-torsion branch (`P : NonCircularParams`). -/
theorem nonTorsion_fixed_g_jet_surjective_of_local_ineq
    {e k_seg k₀_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * (P.w₀ : ℝ) * (k : ℝ) = R)
    (hki_div : ∀ i : Fin P.m, ∃ k : ℕ, w i * (k : ℝ) = R)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP : Function.Injective P_pts)
    (hy₀ : ∀ lam : Fin P.K, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (d_aff : Fin P.K → Fin P.m → ℕ) (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (d_all : Fin P.K → Fin (P.m + 1) → ℕ)
    (hd0 : ∀ lam : Fin P.K, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Fin P.K, ∀ i : Fin P.m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)) : Fin (P.m + 1) → ℝ) a * (d_all lam a : ℝ))
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Fin P.K, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c P.m,
      (1 + (nonCircularSigma P : ℝ)) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
              gens Γ v) ≤
        curveWeightedDegree Γ (P.w₀ : ℝ) w)
    (ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w ((n : ℝ) * R) →
        (Fin P.K → WeightedJetIdx (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ)
      (s : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w ((n : ℝ) * R))
      (lam : Fin P.K),
      ev_formal n s lam =
        centreIdealPowQuotientToJet (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos.le (fun i => (div_pos (hw i) P.hθ0).le)) R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P_pts lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g_cent lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) ^ n) s.1))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, Function.Surjective (ev_formal n) :=
  fixed_g_jet_surjective_of_local_curve_ineq hk_seg hk₀_pos (nonCircularSigma_pos P) hΔ hR0 hRw
    hk0_div hki_div P_pts hP hy₀ d₀ d_aff g_cent hg_cent
    (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
    (Fin.cases P.hv₀_pos.le (fun i => (div_pos (hw i) P.hθ0).le))
    d_all hd0 hds hd_all gens hgens_hom hspan hk₀_ge hlocal ev_formal hev_formal

/-- **Origin-Period Prime Horizontal Curve Inequality (`originPeriod_prime_hcurve_horiz_of_local_ineq`):**
Specialization of `prime_hcurve_horiz_of_local_curve_ineq` to the origin-period branch. -/
theorem originPeriod_prime_hcurve_horiz_of_local_ineq
    {e k_seg k₀_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * (P.w₀ : ℝ) * (k : ℝ) = R)
    (hki_div : ∀ i : Fin P.m, ∃ k : ℕ, w i * (k : ℝ) = R)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (d₀ : Fin P.K → ℕ) (d_aff : Fin P.K → Fin P.m → ℕ) (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Fin P.K, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c P.m,
      (1 + (nonCircularSigma P : ℝ)) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
              gens Γ v) ≤
        curveWeightedDegree Γ (P.w₀ : ℝ) w)
    (I_bihom : Ideal (BihomRing
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupIdeal
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
      gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N
      M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    (1 + (nonCircularSigma P : ℝ)) *
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) :=
  nonTorsion_prime_hcurve_horiz_of_local_ineq hk_seg hk₀_pos P hΔ hw hR hR0 hRw hk0_div hki_div
    P_pts d₀ d_aff g_cent hg_cent gens hgens_hom hspan hk₀_ge hlocal
    I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos

/-- **Origin-Period Fixed-`g` Jet Surjectivity (`originPeriod_fixed_g_jet_surjective_of_local_ineq`):**
End-to-end fixed-`g` jet surjectivity for the origin-period branch (`P : NonCircularParams`). -/
theorem originPeriod_fixed_g_jet_surjective_of_local_ineq
    {e k_seg k₀_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_pos : 1 ≤ k₀_gen)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    (hk0_div : ∃ k : ℕ, 2 * (P.w₀ : ℝ) * (k : ℝ) = R)
    (hki_div : ∀ i : Fin P.m, ∃ k : ℕ, w i * (k : ℝ) = R)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP : Function.Injective P_pts)
    (hy₀ : ∀ lam : Fin P.K, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (d_aff : Fin P.K → Fin P.m → ℕ) (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (d_all : Fin P.K → Fin (P.m + 1) → ℕ)
    (hd0 : ∀ lam : Fin P.K, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Fin P.K, ∀ i : Fin P.m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)) : Fin (P.m + 1) → ℝ) a * (d_all lam a : ℝ))
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Fin P.K, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    (hlocal : ∀ Γ : ConcreteCurveModel A_c B_c P.m,
      (1 + (nonCircularSigma P : ℝ)) *
          (∑ v ∈ centresPlaceFinset Γ P_pts,
            localMult (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
              gens Γ v) ≤
        curveWeightedDegree Γ (P.w₀ : ℝ) w)
    (ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w ((n : ℝ) * R) →
        (Fin P.K → WeightedJetIdx (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ)
      (s : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w ((n : ℝ) * R))
      (lam : Fin P.K),
      ev_formal n s lam =
        centreIdealPowQuotientToJet (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos.le (fun i => (div_pos (hw i) P.hθ0).le)) R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P_pts lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g_cent lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) ^ n) s.1))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, Function.Surjective (ev_formal n) :=
  nonTorsion_fixed_g_jet_surjective_of_local_ineq hk_seg hk₀_pos P hΔ hw hR hR0 hRw hk0_div hki_div
    P_pts hP hy₀ d₀ d_aff g_cent hg_cent d_all hd0 hds hd_all gens hgens_hom hspan hk₀_ge hlocal
    ev_formal hev_formal

end FixedGJetSurjectivity

end EllipticLog.ConcreteColengthAndOffLine
