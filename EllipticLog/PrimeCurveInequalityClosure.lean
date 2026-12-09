import EllipticLog.ConcreteCurveBridge
import EllipticLog.ConcreteCurveChain
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.PeriodInterpolationBridge
import EllipticLog.EllipticInterpolation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Prime Horizontal Curve Inequality Closure (Non-Torsion & Origin-Period Branches)

This module discharges the **prime** horizontal curve inequality on the embedded subvariety
blow-up `I_sub = bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map xEmbed (baseModelIdeal M))`
(strictly on top of Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):

1. **Section 1 — Base Curve Extraction & Curve-at-Infinity Closure (`prime_horizontal_curve_model`):**
   - Defines `subvarietyBlowupRoot M gens k_seg` and proves `memSubvarietyBlowupBihom_of_root_le`.
   - Proves that for any prime saturated 1-dimensional ideal `I_bihom` on the embedded blow-up with
     `0 < A_geom · C`, `I_base := Ideal.comap xEmbed I_bihom` is a homogeneous prime ideal
     containing `baseModelIdeal M` that avoids `irrelIdeal M.N`.
   - **Case (a) Curve at infinity (`X 0 ∈ I_base`):**
     Proves `curve_at_infinity_E_geom_eq_zero`: whenever `gens` spans
     `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen` with
     `∑ lam, (2 * d₀ lam + (∑ i, d_aff lam i) + 1) ≤ k₀_gen`, every coordinate power `X j ^ k₀_gen`
     is congruent modulo `X 0` to a `ℂ`-linear combination of `gens`, forcing
     `bihomSatIdeal k_seg (I_bihom ⊔ ⟨xEmbed (gens l)⟩) = bihomSatIdeal k_seg (I_bihom ⊔ ⟨Y_l⟩)`
     and hence `E_geom k₀_gen · C = 0`! Thus `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` holds
     unconditionally for every `σ ≥ 0` with ZERO curve-level assumptions.
   - **Case (b) Affine-intersecting curve (`X 0 ∉ I_base`):**
     Proves unconditionally `baseProjIdeal_ringKrullDim_eq_one`:
     `ringKrullDim (EllipticAffineRing ℂ A_c B_c m ⧸ baseProjIdeal M I_bihom) = 1` (lower bound
     from `0 < A_geom · C`, upper bound from `projDim (comap weightedSegreEmb I_bihom) = 1` via
     affine-chart embedding into `PolyRing ℂ N' ⧸ (I_proj ⊔ ⟨X ν₀ - 1⟩)` and Noether normalization).
     Applies `exists_concreteCurveModel_of_prime` to extract `Γ : ConcreteCurveModel A_c B_c m`
     with `Γ.p = baseProjIdeal M I_bihom` (`prime_horizontal_curve_model`).

2. **Section 2 — Projective Model Degree & Intersection Scaling (`prime_curve_A_E_identities`):**
   - Defines `modelProjDegree M Γ := ∑ᶠ v : ProjPlace Γ, max_j poleOrd Γ v (M.basisSec j)`.
   - Proves unconditionally `modelProjDegree_le_R_mul_curveWeightedDegree`:
     `modelProjDegree M Γ ≤ R * curveWeightedDegree Γ w₀ w`.
   - For the canonical model `M = ConcreteProjectiveModel.mkCanonical ...` (`3 * w₀ ≤ R`, `∀ i, w i ≤ R`),
     proves unconditionally:
     - `mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree` for any `c_scale` bounded by
       `2 * w₀ * ⌊R / (2 * w₀)⌋₊` and `w i * ⌊R / w i⌋₊`,
     - `mkCanonical_half_R_mul_curveWeightedDegree_le_modelProjDegree` (`c_scale = R / 2`), and
     - `mkCanonical_exact_R_mul_curveWeightedDegree_eq_modelProjDegree` (`modelProjDegree M Γ = R * curveWeightedDegree Γ w₀ w`
       when `R` is a common integer multiple of `2 * w₀` and all `w i`).
   - Packages `prime_curve_A_E_identities` connecting `A_geom · C` and `E_geom k₀_gen · C` to
     `c_scale * curveWeightedDegree Γ w₀ w` and `c_scale * H_sum`.

3. **Section 3 — Discharging `hvan_order`, `hpersist_bezout`, `hcoord_order`, `hdich`, and Prime Horizontal Curve Inequalities (`prime_nonTorsion_hcurve_horiz`, `prime_originPeriod_hcurve_horiz`):**
   - `prime_hvan_order_of_local_mult` and `prime_hcoord_order_of_local_mult`: discharge `hvan_order`
     and `hcoord_order` from per-place local weighted multiplicities `h_lam`.
   - `prime_hpersist_bezout_of_colength_bounds`: discharges `hpersist_bezout` from
     `WeightedBezout.lemma_4_3_weight_product_bound`.
   - `prime_conormal_rref_piE_const`: directly wires `ConcreteCurveNormalization.concrete_conormal_rref_dichotomy`,
     `NormalBasis.normalBasis_dichotomy`, and `ConcreteCurveZeroPole.concrete_omegaE_unconditionally_not_exact`.
   - `prime_nonTorsion_hcurve_horiz`: end-to-end prime horizontal curve inequality for the
     non-torsion branch (Case (a) automatic, Case (b) via `prime_horizontal_curve_model` +
     `prime_curve_A_E_identities` + `ConcreteCurveChain.unconditional_concrete_curve_inequality`).
   - `prime_originPeriod_hcurve_horiz`: end-to-end prime horizontal curve inequality for the
     origin-period branch (Case (a) automatic, Case (b) via `prime_horizontal_curve_model` +
     `PeriodInterpolationBridge.single_fiber_curve_bound_period`).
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
open EllipticLog.PeriodInterpolationBridge
open EllipticLog.EllipticInterpolation
open EllipticLog.Section567Pipeline
open EllipticLog.SimplexAsymptotics

namespace EllipticLog.PrimeCurveInequalityClosure

/-! ### Section 1: Base Curve Extraction & Curve-at-Infinity Closure -/

section BaseCurveExtraction

variable {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Evaluation of `weightedSegreEmb` on a Segre variable `X ν`. -/
private lemma weightedSegreEmb_X_eq {N M_gen k_seg : ℕ}
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
      xMonomial ℂ (weightedSegreEquiv N M_gen k_seg ν).1.1 *
        MvPolynomial.X (Sum.inr (weightedSegreEquiv N M_gen k_seg ν).2) := by
  simp [weightedSegreEmb, weightedSegreHom]

/-- `Finsupp.degree` is preserved by `Finsupp.mapDomain σ.symm`. -/
private lemma degree_mapDomain_equiv {N' : ℕ} (σ : Equiv.Perm (Fin (N' + 1)))
    (e : Fin (N' + 1) →₀ ℕ) :
    (Finsupp.mapDomain σ.symm e).degree = e.degree := by
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
    ← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finsupp.equivMapDomain_apply]

/-- `MvPolynomial.renameEquiv ℂ σ` commutes with `MvPolynomial.homogeneousComponent d`. -/
private lemma homogeneousComponent_renameEquiv {N' : ℕ} (σ : Equiv.Perm (Fin (N' + 1)))
    (d : ℕ) (f : PolyRing ℂ N') :
    MvPolynomial.renameEquiv ℂ σ (MvPolynomial.homogeneousComponent d f) =
      MvPolynomial.homogeneousComponent d (MvPolynomial.renameEquiv ℂ σ f) := by
  ext e
  have heq : ∀ p : PolyRing ℂ N',
      (MvPolynomial.renameEquiv ℂ σ p).coeff e = p.coeff (Finsupp.mapDomain σ.symm e) := fun p => by
    change (MvPolynomial.rename σ p).coeff e = _
    have he' : e = Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm e) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    conv_lhs => rw [he']
    rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective]
  rw [heq, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, heq,
    degree_mapDomain_equiv σ e]

/-- `MvPolynomial.renameEquiv ℂ σ` preserves homogeneity of degree `d`. -/
private lemma isHomogeneous_renameEquiv {N' d : ℕ} (σ : Equiv.Perm (Fin (N' + 1)))
    {f : PolyRing ℂ N'} (hf : f.IsHomogeneous d) :
    (MvPolynomial.renameEquiv ℂ σ f).IsHomogeneous d := by
  intro e he
  have he' : e = Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm e) := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have h1 : f.coeff (Finsupp.mapDomain σ.symm e) ≠ 0 := by
    have h2 : (MvPolynomial.renameEquiv ℂ σ f).coeff e = f.coeff (Finsupp.mapDomain σ.symm e) := by
      change (MvPolynomial.rename σ f).coeff e = _
      conv_lhs => rw [he']
      rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective]
    rwa [← h2]
  have hdeg := hf h1
  have hwt : ∀ u : Fin (N' + 1) →₀ ℕ, Finsupp.weight (1 : Fin (N' + 1) → ℕ) u = u.degree := fun u => by
    rw [Finsupp.weight_apply, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp
  rw [hwt] at hdeg ⊢
  rw [← degree_mapDomain_equiv σ e]
  exact hdeg

/-- The embedded subvariety blow-up root ideal
`I_sub = bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map xEmbed (baseModelIdeal M))`. -/
def subvarietyBlowupRoot
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ) :
    Ideal (BihomRing M.N M_gen) :=
  bihomSatIdeal k_seg
    (reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen).toRingHom (baseModelIdeal M))

/-- Any ideal `I_bihom` with `MemBlowupBihom gens k_seg I_bihom` and
`subvarietyBlowupRoot M gens k_seg ≤ I_bihom` satisfies `MemSubvarietyBlowupBihom M gens k_seg I_bihom`. -/
theorem memSubvarietyBlowupBihom_of_root_le
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ)
    {I_bihom : Ideal (BihomRing M.N M_gen)}
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom) :
    MemSubvarietyBlowupBihom M gens k_seg I_bihom := by
  refine ⟨hMem, fun f hf => ?_⟩
  change xEmbed M.N M_gen f ∈ I_bihom
  apply hRoot
  apply le_bihomSatIdeal k_seg
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hf)

/-- `bihomComponent d 0 (xEmbed N M_gen f) = xEmbed N M_gen (homogeneousComponent d f)`. -/
lemma bihomComponent_zero_xEmbed {N : ℕ} (d : ℕ) (f : PolyRing ℂ N) :
    bihomComponent d 0 (xEmbed N M_gen f) =
      xEmbed N M_gen (MvPolynomial.homogeneousComponent d f) := by
  ext e
  rw [coeff_bihomComponent]
  by_cases hmem : ∃ α : Fin (N + 1) →₀ ℕ, e = Finsupp.mapDomain Sum.inl α
  · rcases hmem with ⟨α, rfl⟩
    have hxdeg : xDeg (Finsupp.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M_gen + 1)) α) = α.degree := by
      unfold xDeg
      rw [Finsupp.degree_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Sum.inl.injEq]
      rw [Finsupp.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hydeg : yDeg (Finsupp.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M_gen + 1)) α) = 0 := by
      unfold yDeg
      apply Finset.sum_eq_zero
      intro j _
      exact Finsupp.mapDomain_of_notMem_range α (Sum.inr j) (by rintro ⟨i, hi⟩; cases hi)
    have hcoeff_x : ∀ p : PolyRing ℂ N,
        (xEmbed N M_gen p).coeff (Finsupp.mapDomain Sum.inl α) = p.coeff α := fun p => by
      unfold xEmbed
      rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    rw [hcoeff_x, hcoeff_x, MvPolynomial.coeff_homogeneousComponent, hxdeg, hydeg]
    by_cases hd : α.degree = d
    · simp [hd]
    · simp [hd]
  · have hcoeff0 : ∀ p : PolyRing ℂ N, (xEmbed N M_gen p).coeff e = 0 := fun p => by
      unfold xEmbed
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro α hα
      exact absurd ⟨α, hα.symm⟩ hmem
    rw [hcoeff0, hcoeff0]
    split_ifs <;> rfl

/-- For any bihomogeneous ideal `I_bihom`, `Ideal.comap xEmbed I_bihom` is a homogeneous ideal
(graded submodule of `GradedSModule.polyModule ℂ N`). -/
theorem comap_xEmbed_isGradedSubmodule {N : ℕ}
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ N)
      (Ideal.comap (xEmbed N M_gen).toRingHom I_bihom) := by
  intro d f hf
  let f' : PolyRing ℂ N := f
  have hf' : xEmbed N M_gen f' ∈ I_bihom := hf
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) f' ∈
    Ideal.comap (xEmbed N M_gen).toRingHom I_bihom
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    change xEmbed N M_gen (MvPolynomial.homogeneousComponent d.toNat f') ∈ I_bihom
    rw [← bihomComponent_zero_xEmbed]
    exact hI _ hf' d.toNat 0
  · simp only [hd, ↓reduceIte]
    exact Ideal.zero_mem _

/-- For any saturated proper bihomogeneous ideal `I_bihom` (`bihomSatIdeal k_seg I_bihom = I_bihom`,
`comap weightedSegreEmb I_bihom ≠ ⊤`), there exist `i` with `X i ∉ comap xEmbed I_bihom` and
`j` with `Y j ∉ I_bihom`. -/
theorem exists_X_notMem_comap_xEmbed_and_exists_Y_notMem {N k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen))
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤) :
    (∃ i : Fin (N + 1), MvPolynomial.X i ∉ Ideal.comap (xEmbed N M_gen).toRingHom I_bihom) ∧
    (∃ j : Fin (M_gen + 1), MvPolynomial.X (Sum.inr j) ∉ I_bihom) := by
  have h1not : (1 : BihomRing N M_gen) ∉ I_bihom := fun h1 => hProper (by
    rw [Ideal.eq_top_iff_one]; change weightedSegreEmb N M_gen k_seg 1 ∈ I_bihom
    rw [map_one]; exact h1)
  have hnot_all_X : ¬ (∀ i : Fin (N + 1), MvPolynomial.X (Sum.inl i) ∈ I_bihom) := by
    intro hall
    apply h1not
    rw [← hSat]
    refine ⟨1, fun ν => ?_⟩
    rw [pow_one, mul_one, weightedSegreEmb_X_eq]
    set α := (weightedSegreEquiv N M_gen k_seg ν).1
    have hpos : 0 < ∑ i : Fin (N + 1), α.1 i := by
      rw [← Finsupp.degree_eq_sum, α.2]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hdvd : (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ∣ xMonomial ℂ α.1 := by
      let β : Fin (N + 1) →₀ ℕ := α.1 - Finsupp.single i 1
      have hadd : Finsupp.single i 1 + β = α.1 := by
        ext t
        by_cases ht : t = i
        · subst ht; simp [β]; omega
        · simp [β, Finsupp.single_eq_of_ne ht]
      refine ⟨xMonomial ℂ β, ?_⟩
      unfold xMonomial
      rw [← hadd, Finsupp.mapDomain_add, Finsupp.mapDomain_single, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_assoc]
    exact I_bihom.mul_mem_right _ (hall i)
  have hnot_all_Y : ¬ (∀ j : Fin (M_gen + 1), MvPolynomial.X (Sum.inr j) ∈ I_bihom) := by
    intro hall
    apply h1not
    rw [← hSat]
    refine ⟨1, fun ν => ?_⟩
    rw [pow_one, mul_one, weightedSegreEmb_X_eq]
    exact I_bihom.mul_mem_left _ (hall (weightedSegreEquiv N M_gen k_seg ν).2)
  push Not at hnot_all_X hnot_all_Y
  rcases hnot_all_X with ⟨i, hi⟩
  refine ⟨⟨i, fun hmem => hi (by simpa [xEmbed] using hmem)⟩, hnot_all_Y⟩

/-- Helper: if `bihomSatIdeal k_seg J = ⊤`, then `bihomEulerChar hk_seg J hJ p q = 0`. -/
lemma bihomEulerChar_eq_zero_of_bihomSatIdeal_eq_top {N k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J)
    (htop : bihomSatIdeal k_seg J = ⊤) (p q : ℤ) :
    bihomEulerChar hk_seg J hJ p q = 0 := by
  rw [← bihomEulerChar_bihomSatIdeal_eq hk_seg J hJ p q]
  let Jsat := bihomSatIdeal k_seg J
  let hJsat := bihomSatIdeal_isBihomogeneousIdeal k_seg J hJ
  let M_sl := bihomSliceModule Jsat hJsat k_seg p q
  have hcar0 : ∀ a : M_sl.carrier, a = 0 := fun a => by
    apply Subtype.ext
    rcases Ideal.Quotient.mk_surjective a.1 with ⟨r, hr⟩
    change a.1 = 0
    rw [← hr, Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ bihomSatIdeal k_seg J
    rw [htop]; trivial
  have hLocSub : ∀ (k : ℕ) (σ : Simplex (weightedSegreDim N M_gen k_seg) k),
      Subsingleton (LocDegZero M_sl σ) := by
    intro k σ
    constructor
    intro a b
    have hzero : ∀ u : LocDegZero M_sl σ, u = 0 := fun u => by
      apply LocDegZero.ext
      refine LocalizedModule.induction_on ?_ u.val
      intro x s
      have hx0 : x = 0 := hcar0 x
      subst hx0
      exact LocalizedModule.zero_mk s
    rw [hzero a, hzero b]
  have hCech0 : ∀ i : Fin (weightedSegreDim N M_gen k_seg + 1),
      Module.finrank ℂ (CechH i.1 M_sl) = 0 := by
    intro i
    have hsubH : Subsingleton (CechH i.1 M_sl) := by
      cases hi : i.1 with
      | zero =>
        change Subsingleton (LinearMap.ker (cechDiff M_sl 0))
        constructor; intro a b; apply Subtype.ext
        funext σ; exact (hLocSub 0 σ).elim _ _
      | succ k =>
        change Subsingleton (LinearMap.ker (cechDiff M_sl (k + 1)) ⧸ _)
        constructor; intro a b
        rcases Submodule.Quotient.mk_surjective _ a with ⟨a', rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨b', rfl⟩
        congr 1; apply Subtype.ext; funext σ; exact (hLocSub (k + 1) σ).elim _ _
    exact Module.finrank_zero_of_subsingleton
  unfold bihomEulerChar
  let _ := bihomSliceModule_finite hk_seg Jsat hJsat p q
  rw [eulerChar_eq_cohom_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [(projSubschemeComplex_cohom_equiv M_sl i).finrank_eq, hCech0 i]
  simp

/-- Helper: in `PolyRing ℂ N`, if `hgens : ∀ r, (gens r).IsHomogeneous k₀` and `G ∈ Ideal.span (Set.range gens)`
is homogeneous of degree `k₀`, then `G = ∑ r, C (c r) * gens r` for some scalars `c : Fin (M_gen + 1) → ℂ`. -/
lemma exists_linear_comb_of_mem_span_homogeneous {N k₀ : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ r, (gens r).IsHomogeneous k₀)
    {G : PolyRing ℂ N} (hG_mem : G ∈ Ideal.span (Set.range gens)) (hG_hom : G.IsHomogeneous k₀) :
    ∃ c : Fin (M_gen + 1) → ℂ, G = ∑ r : Fin (M_gen + 1), MvPolynomial.C (c r) * gens r := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hG_mem
  rcases hG_mem with ⟨q, hq⟩
  refine ⟨fun r => (q r).coeff 0, ?_⟩
  have hcomp := congrArg (MvPolynomial.homogeneousComponent k₀) hq
  rw [MvPolynomial.homogeneousComponent_of_mem hG_hom, map_sum] at hcomp
  simp only [↓reduceIte] at hcomp
  rw [← hcomp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_eq_mul, ← MvPolynomial.sum_homogeneousComponent (q r), Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single 0]
  · have h0 : MvPolynomial.homogeneousComponent 0 (q r) = MvPolynomial.C ((q r).coeff 0) := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · have hdeg0 : e.degree ≠ 0 := by
          intro hd0
          apply he; ext i
          have hsum0 : ∑ t : Fin (N + 1), e t = 0 := by rwa [← Finsupp.degree_eq_sum]
          exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdeg0),
          ite_eq_right_iff.mpr (fun h => absurd h.symm he)]
    rw [h0]
    have hhom : (MvPolynomial.C ((q r).coeff 0) * gens r).IsHomogeneous k₀ := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) ((q r).coeff 0)).mul (hgens r)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · intro d _ hd0
    have hhom : (MvPolynomial.homogeneousComponent d (q r) * gens r).IsHomogeneous (d + k₀) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous d (q r)).mul (hgens r)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right_iff.mpr (fun h => by omega)]
  · intro h0
    exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

/-- **Basepoint-freeness at infinity (`exists_gen_congr_X_pow_mod_X0`):**
Whenever `gens` spans `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen` and
`∑ lam, (2 * d₀ lam + (∑ i, d_aff lam i) + 1) ≤ k₀_gen`, for EVERY `j : Fin (M.N + 1)` there
exists a degree-`k₀_gen` homogeneous polynomial `G ∈ Ideal.span (Set.range gens)` satisfying
`G - X j ^ k₀_gen ∈ Ideal.span {X 0}`. -/
theorem exists_gen_congr_X_pow_mod_X0
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (j : Fin (M.N + 1)) :
    ∃ G : PolyRing ℂ M.N,
      G ∈ Ideal.span (Set.range gens) ∧
      G.IsHomogeneous k₀_gen ∧
      G - MvPolynomial.X j ^ k₀_gen ∈ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1))} := by
  let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1
  let D_tot : ℕ := ∑ lam : Λ, D lam
  let L : Λ → PolyRing ℂ M.N := fun lam =>
    MvPolynomial.X j - MvPolynomial.C (modelPoint M (P lam) j) * MvPolynomial.X 0
  have hL_hom : ∀ lam, (L lam).IsHomogeneous 1 := fun lam => by
    have h1 : (MvPolynomial.X j : PolyRing ℂ M.N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
    have h2 : (MvPolynomial.C (modelPoint M (P lam) j) * MvPolynomial.X 0 : PolyRing ℂ M.N).IsHomogeneous 1 := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
    exact h1.sub h2
  have hL_max : ∀ lam, M.phi (L lam) ∈ maxIdeal (P lam) := fun lam => by
    rw [mem_maxIdeal_iff, ← eval_modelPoint_eq_evalPoint_phi]
    simp [L, modelPoint_zero]
  let G : PolyRing ℂ M.N := MvPolynomial.X j ^ (k₀_gen - D_tot) * ∏ lam : Λ, L lam ^ D lam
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
    have h1 : (MvPolynomial.X j ^ (k₀_gen - D_tot) : PolyRing ℂ M.N).IsHomogeneous (k₀_gen - D_tot) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (k₀_gen - D_tot)
    have h2 : (MvPolynomial.X j ^ (k₀_gen - D_tot) * ∏ lam : Λ, L lam ^ D lam).IsHomogeneous
        ((k₀_gen - D_tot) + D_tot) := h1.mul hprod_hom
    rw [Nat.sub_add_cancel hk₀_ge] at h2
    exact h2
  have hG_J1 : G ∈ concreteCentreIdeal M P d₀ d_aff g 1 := by
    rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hG_hom, Ideal.mem_iInf]
    intro lam
    rw [pow_one]
    have hL_pow : M.phi (L lam ^ D lam) ∈ centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) := by
      rw [map_pow]
      exact maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
        (Ideal.pow_mem_pow (hL_max lam) (D lam))
    have hdiv : L lam ^ D lam ∣ G :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun lam' => L lam' ^ D lam') (Finset.mem_univ lam)) _
    rcases hdiv with ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ _ hL_pow
  have hG_tr : G ∈ Ideal.span (Set.range gens) := by
    rw [hspan]
    refine ⟨hG_J1, fun d hd => ?_⟩
    rw [MvPolynomial.homogeneousComponent_of_mem hG_hom]
    simp [show d ≠ k₀_gen by omega]
  have hG_congr : G - MvPolynomial.X j ^ k₀_gen ∈ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1))} := by
    let I0 : Ideal (PolyRing ℂ M.N) := Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1))}
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hX0_q : Ideal.Quotient.mk I0 (MvPolynomial.X (0 : Fin (M.N + 1))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hL_q : ∀ lam, Ideal.Quotient.mk I0 (L lam) = Ideal.Quotient.mk I0 (MvPolynomial.X j) := fun lam => by
      simp [L, map_sub, map_mul, hX0_q]
    dsimp only [G]
    rw [map_mul, map_pow, map_prod]
    have hprod_q : (∏ lam : Λ, Ideal.Quotient.mk I0 (L lam ^ D lam)) =
        Ideal.Quotient.mk I0 (MvPolynomial.X j) ^ D_tot := by
      calc ∏ lam : Λ, Ideal.Quotient.mk I0 (L lam ^ D lam)
          = ∏ lam : Λ, Ideal.Quotient.mk I0 (MvPolynomial.X j) ^ D lam := by
            refine Finset.prod_congr rfl fun lam _ => by rw [map_pow, hL_q lam]
        _ = Ideal.Quotient.mk I0 (MvPolynomial.X j) ^ D_tot := by
            rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod_q, ← pow_add, Nat.sub_add_cancel hk₀_ge, map_pow]
  exact ⟨G, hG_tr, hG_hom, hG_congr⟩

/-- **Case (a) Curve at Infinity (`curve_at_infinity_E_geom_eq_zero`):**
For any prime saturated 1-dimensional ideal `I_bihom` with `MemBlowupBihom gens k_seg I_bihom`,
if `X 0 ∈ Ideal.comap xEmbed I_bihom`, then `V(I_base)` is disjoint from all centres `P lam`,
`E_geom k₀_gen · C = 0`, and `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` holds unconditionally
for every `σ ≥ 0`. -/
theorem curve_at_infinity_E_geom_eq_zero
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∈ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom) :
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) = 0 := by
  let I_base := Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  have hI_base_prime : I_base.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨⟨j₀, hj₀⟩, ⟨r₀, hr₀⟩⟩ :=
    exists_X_notMem_comap_xEmbed_and_exists_Y_notMem hk_seg I_bihom hMem.2.1 hMem.2.2.2
  have hG_all : ∀ j : Fin (M.N + 1),
      ∃ c : Fin (M_gen + 1) → ℂ,
        (∑ r : Fin (M_gen + 1), MvPolynomial.C (c r) * gens r) - MvPolynomial.X j ^ k₀_gen ∈
          Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1))} := by
    intro j
    obtain ⟨G, hG_mem, hG_hom, hG_congr⟩ :=
      exists_gen_congr_X_pow_mod_X0 M P d₀ d_aff g hg gens hspan hk₀_ge j
    obtain ⟨c, rfl⟩ := exists_linear_comb_of_mem_span_homogeneous gens hgens_hom hG_mem hG_hom
    exact ⟨c, hG_congr⟩
  choose c_mat hc_mat using hG_all
  have hex_l : ∃ l : Fin (M_gen + 1), gens l ∉ I_base := by
    by_contra hall
    push Not at hall
    have hsum_mem : (∑ r : Fin (M_gen + 1), MvPolynomial.C (c_mat j₀ r) * gens r) ∈ I_base :=
      Submodule.sum_mem I_base fun r _ => I_base.mul_mem_left _ (hall r)
    have hdiff_mem : (∑ r : Fin (M_gen + 1), MvPolynomial.C (c_mat j₀ r) * gens r) -
        MvPolynomial.X j₀ ^ k₀_gen ∈ I_base :=
      (Ideal.span_singleton_le_iff_mem I_base).mpr hX0 (hc_mat j₀)
    have hpow_mem : MvPolynomial.X j₀ ^ k₀_gen ∈ I_base := by
      have := I_base.sub_mem hsum_mem hdiff_mem
      simpa using this
    exact hj₀ (hI_base_prime.mem_of_pow_mem k₀_gen hpow_mem)
  obtain ⟨l, hl⟩ := hex_l
  have hcross : ∀ a b : Fin (M_gen + 1),
      xEmbed M.N M_gen (gens a) * MvPolynomial.X (Sum.inr b) -
        xEmbed M.N M_gen (gens b) * MvPolynomial.X (Sum.inr a) ∈ I_bihom := by
    intro a b
    apply hMem.2.2.1
    change reesEvalHom gens
      (xEmbed M.N M_gen (gens a) * MvPolynomial.X (Sum.inr b) -
        xEmbed M.N M_gen (gens b) * MvPolynomial.X (Sum.inr a)) = 0
    have hrees_x : ∀ p : PolyRing ℂ M.N, reesEvalHom gens (xEmbed M.N M_gen p) = Polynomial.C p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [xEmbed, reesEvalHom]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, xEmbed_X]
        simp [reesEvalHom]
    rw [map_sub, map_mul, map_mul, hrees_x, hrees_x]
    simp [reesEvalHom]
    ring
  have hYl : MvPolynomial.X (Sum.inr l) ∉ I_bihom := by
    intro hmem
    have hc := hcross l r₀
    have h1 : xEmbed M.N M_gen (gens r₀) * MvPolynomial.X (Sum.inr l) ∈ I_bihom :=
      I_bihom.mul_mem_left _ hmem
    have h2 : xEmbed M.N M_gen (gens l) * MvPolynomial.X (Sum.inr r₀) ∈ I_bihom := by
      have := I_bihom.add_mem hc h1
      simpa using this
    exact (hPrime.mem_or_mem h2).elim hl hr₀
  let H_X : BihomRing M.N M_gen := xEmbed M.N M_gen (gens l)
  let H_Y : BihomRing M.N M_gen := MvPolynomial.X (Sum.inr l)
  have hHX_bihom : IsBihomogeneous H_X k₀_gen 0 := xEmbed_isBihomogeneous (hgens_hom l)
  have hHY_bihom : IsBihomogeneous H_Y 0 1 := by
    intro e he
    have heq : e = Finsupp.single (Sum.inr l) 1 := by
      have h1 : e ∈ (MvPolynomial.X (Sum.inr l) : BihomRing M.N M_gen).support :=
        MvPolynomial.mem_support_iff.mpr he
      rw [MvPolynomial.X] at h1
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    subst heq
    constructor
    · unfold xDeg; apply Finset.sum_eq_zero; intro i _; exact Finsupp.single_eq_of_ne (by simp)
    · unfold yDeg; rw [Finset.sum_eq_single l]
      · simp
      · intro r _ hrl; exact Finsupp.single_eq_of_ne (by simp [hrl])
      · intro h; exact absurd (Finset.mem_univ l) h
  have hHX_nzd : ∀ x : BihomRing M.N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom H_X * x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hPrime.mem_or_mem hx).resolve_left hl
  have hHY_nzd : ∀ x : BihomRing M.N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom H_Y * x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hPrime.mem_or_mem hx).resolve_left hYl
  let I₁ := I_bihom ⊔ Ideal.span {H_X}
  let I₂ := I_bihom ⊔ Ideal.span {H_Y}
  have hsat_eq : bihomSatIdeal k_seg I₁ = bihomSatIdeal k_seg I₂ := by
    have h1_le_2 : I₁ ≤ bihomSatIdeal k_seg I₂ := by
      refine sup_le (le_trans le_sup_left (le_bihomSatIdeal k_seg I₂)) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      refine ⟨1, fun ν => ?_⟩
      rw [pow_one, weightedSegreEmb_X_eq]
      set α := (weightedSegreEquiv M.N M_gen k_seg ν).1
      set r := (weightedSegreEquiv M.N M_gen k_seg ν).2
      have hrel : H_X * MvPolynomial.X (Sum.inr r) - xEmbed M.N M_gen (gens r) * H_Y ∈ I_bihom := hcross l r
      have hprod : xMonomial ℂ α.1 * MvPolynomial.X (Sum.inr r) * H_X =
          xMonomial ℂ α.1 * (H_X * MvPolynomial.X (Sum.inr r) - xEmbed M.N M_gen (gens r) * H_Y) +
            (xMonomial ℂ α.1 * xEmbed M.N M_gen (gens r)) * H_Y := by ring
      rw [hprod]
      exact I₂.add_mem (Ideal.mem_sup_left (I_bihom.mul_mem_left _ hrel))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
    have h2_le_1 : I₂ ≤ bihomSatIdeal k_seg I₁ := by
      refine sup_le (le_trans le_sup_left (le_bihomSatIdeal k_seg I₁)) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      refine ⟨k₀_gen, fun ν => ?_⟩
      rw [weightedSegreEmb_X_eq]
      set α := (weightedSegreEquiv M.N M_gen k_seg ν).1
      set r := (weightedSegreEquiv M.N M_gen k_seg ν).2
      have hpos : 0 < ∑ j : Fin (M.N + 1), α.1 j := by
        rw [← Finsupp.degree_eq_sum, α.2]; omega
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hdvd : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ∣ xMonomial ℂ α.1 := by
        let β : Fin (M.N + 1) →₀ ℕ := α.1 - Finsupp.single j 1
        have hadd : Finsupp.single j 1 + β = α.1 := by
          ext t
          by_cases ht : t = j
          · subst ht; simp [β]; omega
          · simp [β, Finsupp.single_eq_of_ne ht]
        refine ⟨xMonomial ℂ β, ?_⟩
        unfold xMonomial
        rw [← hadd, Finsupp.mapDomain_add, Finsupp.mapDomain_single, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rcases hdvd with ⟨q_x, hq_x⟩
      have hXj_HY : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ^ k₀_gen * H_Y ∈ I₁ := by
        let L_Y : BihomRing M.N M_gen :=
          ∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * MvPolynomial.X (Sum.inr t)
        have hdiff_X : xEmbed M.N M_gen
            ((∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * gens t) -
              MvPolynomial.X j ^ k₀_gen) ∈ I_bihom :=
          (Ideal.span_singleton_le_iff_mem I_base).mpr hX0 (hc_mat j)
        have hsum_cross :
            xEmbed M.N M_gen (∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * gens t) * H_Y -
              H_X * L_Y ∈ I_bihom := by
          have heq :
              xEmbed M.N M_gen (∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * gens t) * H_Y -
                H_X * L_Y =
              ∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) *
                (xEmbed M.N M_gen (gens t) * H_Y - H_X * MvPolynomial.X (Sum.inr t)) := by
            simp only [L_Y, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hC : xEmbed M.N M_gen (MvPolynomial.C (c_mat j t)) = MvPolynomial.C (c_mat j t) := by
              simp [xEmbed]
            rw [hC]; ring
          rw [heq]
          exact Submodule.sum_mem I_bihom fun t _ => I_bihom.mul_mem_left _ (hcross t l)
        have hXpow_eq : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ^ k₀_gen =
            xEmbed M.N M_gen (MvPolynomial.X j ^ k₀_gen) := by
          rw [map_pow, xEmbed_X]
        have hcomb : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ^ k₀_gen * H_Y =
            -(xEmbed M.N M_gen ((∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * gens t) -
                MvPolynomial.X j ^ k₀_gen) * H_Y) +
              (xEmbed M.N M_gen (∑ t : Fin (M_gen + 1), MvPolynomial.C (c_mat j t) * gens t) * H_Y -
                H_X * L_Y) +
              L_Y * H_X := by
          rw [hXpow_eq, map_sub]; ring
        rw [hcomb]
        exact I₁.add_mem
          (I₁.add_mem (Ideal.mem_sup_left (I_bihom.neg_mem (I_bihom.mul_mem_right _ hdiff_X)))
            (Ideal.mem_sup_left hsum_cross))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
      have hmul_eq : (xMonomial ℂ α.1 * MvPolynomial.X (Sum.inr r)) ^ k₀_gen * H_Y =
          (q_x ^ k₀_gen * MvPolynomial.X (Sum.inr r) ^ k₀_gen) *
            ((MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ^ k₀_gen * H_Y) := by
        rw [hq_x]; ring
      rw [hmul_eq]
      exact I₁.mul_mem_left _ hXj_HY
    have hsat_idem : ∀ J : Ideal (BihomRing M.N M_gen), bihomSatIdeal k_seg (bihomSatIdeal k_seg J) ≤ bihomSatIdeal k_seg J := by
      intro J f ⟨r₁, hr₁⟩
      choose r₂ hr₂ using hr₁
      refine ⟨r₁ + Finset.univ.sup r₂, fun ν => ?_⟩
      have hle : r₂ ν ≤ Finset.univ.sup r₂ := Finset.le_sup (f := r₂) (Finset.mem_univ ν)
      have hν := hr₂ ν ν
      have hpow : (weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν)) ^ (r₁ + Finset.univ.sup r₂) * f =
          (weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν)) ^ (Finset.univ.sup r₂ - r₂ ν) *
            ((weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν)) ^ (r₂ ν) *
              ((weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν)) ^ r₁ * f)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        congr 2; omega
      rw [hpow]
      exact J.mul_mem_left _ hν
    have hsat_mono : ∀ {A B : Ideal (BihomRing M.N M_gen)}, A ≤ B → bihomSatIdeal k_seg A ≤ bihomSatIdeal k_seg B :=
      fun hAB f ⟨r, hr⟩ => ⟨r, fun ν => hAB (hr ν)⟩
    exact le_antisymm ((hsat_mono h1_le_2).trans (hsat_idem I₂)) ((hsat_mono h2_le_1).trans (hsat_idem I₁))
  have hχ_eq :
      bihomEulerChar hk_seg I₁ (isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hHX_bihom) 0 0 =
      bihomEulerChar hk_seg I₂ (isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hHY_bihom) 0 0 := by
    rw [← bihomEulerChar_bihomSatIdeal_eq hk_seg I₁ (isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hHX_bihom) 0 0,
      ← bihomEulerChar_bihomSatIdeal_eq hk_seg I₂ (isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hHY_bihom) 0 0]
    congr 1
  have hQ_deg : Q.totalDegree ≤ 1 := by
    rcases exists_bivariate_poly_of_diff_vanish 1
      (fun a b => bihomEulerChar hk_seg I_bihom hMem.1 a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hMem.1 i j (by rw [hdim1]; exact hij) a b)
      with ⟨Q', hQ'_deg, hQ'_eval⟩
    have hQ_eq : Q = Q' := by
      apply sub_eq_zero.mp
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
    rwa [hQ_eq]
  let c₁ : ℚ := Q.coeff (Finsupp.single (0 : Fin 2) 1)
  let c₀ : ℚ := Q.coeff (Finsupp.single (1 : Fin 2) 1)
  let c_const : ℚ := Q.coeff 0
  have hQ_lin : ∀ a b : ℚ, MvPolynomial.eval ![a, b] Q = c₁ * a + c₀ * b + c_const := by
    intro a b
    rw [MvPolynomial.eval_eq']
    have hsupp_sub : Q.support ⊆ {0, Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1} := by
      intro e he
      have hdeg : (e.sum fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree he).trans hQ_deg
      rw [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hdeg
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h0 : e 0 = 0 ∨ e 0 = 1 := by omega
      rcases h0 with he0 | he0
      · have h1 : e 1 = 0 ∨ e 1 = 1 := by omega
        rcases h1 with he1 | he1
        · left; ext i; fin_cases i <;> simp [he0, he1]
        · right; right; ext i; fin_cases i <;> simp [he0, he1]
      · have he1 : e 1 = 0 := by omega
        right; left; ext i; fin_cases i <;> simp [he0, he1]
    rw [Finset.sum_subset hsupp_sub (fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he])]
    have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
    have hne12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rw [Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    simp only [c₁, c₀, c_const, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      pow_zero, pow_one, mul_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [bihomEulerChar_sub_of_nzd hk_seg I_bihom hMem.1 H_X hHX_bihom hHX_nzd 0 0,
    bihomEulerChar_sub_of_nzd hk_seg I_bihom hMem.1 H_Y hHY_bihom hHY_nzd 0 0] at hχ_eq
  have hχQ :
      ((bihomEulerChar hk_seg I_bihom hMem.1 0 0 -
          bihomEulerChar hk_seg I_bihom hMem.1 (0 - (k₀_gen : ℤ)) (0 - (0 : ℤ)) : ℤ) : ℚ) =
      ((bihomEulerChar hk_seg I_bihom hMem.1 0 0 -
          bihomEulerChar hk_seg I_bihom hMem.1 (0 - (0 : ℤ)) (0 - (1 : ℤ)) : ℤ) : ℚ) := by
    exact_mod_cast hχ_eq
  push_cast at hχQ
  have h00 := hQ 0 0
  have h10 := hQ (-(k₀_gen : ℤ)) 0
  have h01 := hQ 0 1
  simp only [neg_zero] at h00 h10
  simp only [zero_sub] at hχQ
  rw [h00, h10, h01, hQ_lin, hQ_lin, hQ_lin] at hχQ
  have hrelQ : (k₀_gen : ℚ) * c₁ + c₀ = 0 := by
    push_cast at hχQ; linarith
  have hE := (curve_geom_coeffs_nonneg (k₀_gen := k₀_gen) (σ := 0) hk_seg I_bihom hMem.1 hMem.2.1 hdim1 Q hQ).2.2.1
  rw [hE]
  have hsk0 : snapperKleimanCoeffs 1 Q 0 = (c₀ : ℝ) := by simp [snapperKleimanCoeffs, c₀]
  have hsk1 : snapperKleimanCoeffs 1 Q 1 = (c₁ : ℝ) := by simp [snapperKleimanCoeffs, c₁]
  rw [hsk0, hsk1]
  exact_mod_cast hrelQ

/-! #### Case (b): Affine-Intersecting Curve (`X 0 ∉ I_base`) → `ringKrullDim (R_EA ⧸ p) = 1` -/

/-- Homogenization of `f : PolyRing ℂ N'` to degree `D` using `X ν₀`. -/
private def homogAtVar {N' : ℕ} (ν₀ : Fin (N' + 1)) (D : ℕ) (f : PolyRing ℂ N') : PolyRing ℂ N' :=
  ∑ d ∈ Finset.range (D + 1),
    MvPolynomial.X ν₀ ^ (D - d) * MvPolynomial.homogeneousComponent d f

private lemma homogAtVar_isHomogeneous {N' : ℕ} (ν₀ : Fin (N' + 1)) (D : ℕ) (f : PolyRing ℂ N') :
    (homogAtVar ν₀ D f).IsHomogeneous D := by
  unfold homogAtVar
  apply MvPolynomial.IsHomogeneous.sum
  intro d hd
  have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 : (MvPolynomial.X ν₀ ^ (D - d) : PolyRing ℂ N').IsHomogeneous (D - d) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ ν₀).pow (D - d)
  simpa [Nat.sub_add_cancel hd_le] using h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous d f)

/-- Every prime ideal `Q` of `PolyRing ℂ N'` containing `I_proj ⊔ ⟨X ν₀ - 1⟩` homogenizes to a
homogeneous prime ideal `Q^h` containing `I_proj` with `X ν₀ ∉ Q^h` (hence `Q^h < irrelIdeal N'`),
yielding `ringKrullDim (PolyRing ℂ N' ⧸ (I_proj ⊔ ⟨X ν₀ - 1⟩)) ≤ 1` when `projDim I_proj = 1`. -/
theorem ringKrullDim_quotient_affineChart_le_one {N' : ℕ}
    (I_proj : Ideal (PolyRing ℂ N'))
    (hI_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_proj)
    (hdim1 : projDim I_proj = 1)
    (ν₀ : Fin (N' + 1)) :
    ringKrullDim (PolyRing ℂ N' ⧸ (I_proj ⊔ Ideal.span {MvPolynomial.X ν₀ - 1})) ≤ 1 := by
  let J : Ideal (PolyRing ℂ N') := I_proj ⊔ Ideal.span {MvPolynomial.X ν₀ - 1}
  let dehom : PolyRing ℂ N' →ₐ[ℂ] PolyRing ℂ N' :=
    MvPolynomial.aeval (fun ν => if ν = ν₀ then 1 else MvPolynomial.X ν)
  have hdehom_X0 : dehom (MvPolynomial.X ν₀) = 1 := by simp [dehom]
  have hsub_all : ∀ f : PolyRing ℂ N', f - dehom f ∈ Ideal.span {MvPolynomial.X ν₀ - 1} := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [dehom]
    | add p q hp hq =>
      have : p + q - dehom (p + q) = (p - dehom p) + (q - dehom q) := by rw [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hp hq
    | mul_X p ν hp =>
      rw [map_mul]
      by_cases hν : ν = ν₀
      · rw [hν, hdehom_X0, mul_one]
        have : p * MvPolynomial.X ν₀ - dehom p =
            p * (MvPolynomial.X ν₀ - 1) + (p - dehom p) := by ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))) hp
      · have hν_eq : dehom (MvPolynomial.X ν) = MvPolynomial.X ν := by simp [dehom, hν]
        rw [hν_eq, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hp
  have hdehom_ker : RingHom.ker dehom.toRingHom = Ideal.span {MvPolynomial.X ν₀ - 1} := by
    apply le_antisymm
    · intro f hf
      change dehom f = 0 at hf
      have h1 := hsub_all f
      rw [hf, sub_zero] at h1
      exact h1
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change dehom (MvPolynomial.X ν₀ - 1) = 0
      rw [map_sub, hdehom_X0, map_one, sub_self]
  have hdehom_idem : ∀ f, dehom (dehom f) = dehom f := fun f => by
    have hcomp : dehom.comp dehom = dehom := by
      apply MvPolynomial.algHom_ext; intro ν
      by_cases hν : ν = ν₀ <;> simp [dehom, hν]
    exact AlgHom.congr_fun hcomp f
  have hdehom_homog : ∀ (D : ℕ) (f : PolyRing ℂ N'), f.totalDegree ≤ D →
      dehom (homogAtVar ν₀ D f) = dehom f := by
    intro D f hD
    unfold homogAtVar
    rw [map_sum]
    have h1 : ∑ d ∈ Finset.range (D + 1),
        dehom (MvPolynomial.X ν₀ ^ (D - d) * MvPolynomial.homogeneousComponent d f) =
        ∑ d ∈ Finset.range (D + 1), dehom (MvPolynomial.homogeneousComponent d f) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_pow, hdehom_X0, one_pow, one_mul]
    rw [h1, ← map_sum, sum_homogeneousComponent_range hD]
  let homogIdeal : Ideal (PolyRing ℂ N') → Ideal (PolyRing ℂ N') := fun Q =>
    { carrier := {f | ∀ d : ℕ, dehom (MvPolynomial.homogeneousComponent d f) ∈ Q}
      zero_mem' := fun _ => by simp
      add_mem' := fun {p q} hp hq d => by rw [map_add, map_add]; exact Q.add_mem (hp d) (hq d)
      smul_mem' := fun a {p} hp d => by
        change dehom (MvPolynomial.homogeneousComponent d (a * p)) ∈ Q
        rw [← MvPolynomial.sum_homogeneousComponent a, Finset.sum_mul, map_sum, map_sum]
        apply Submodule.sum_mem; intro i _
        rw [← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum, map_sum]
        apply Submodule.sum_mem; intro j _
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j p)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        split_ifs
        · rw [map_mul]; exact Q.mul_mem_left _ (hp j)
        · simp }
  have hhomog_prime : ∀ Q : Ideal (PolyRing ℂ N'), Q.IsPrime → (homogIdeal Q).IsPrime := by
    intro Q hQ
    constructor
    · intro htop
      have h1 : (1 : PolyRing ℂ N') ∈ homogIdeal Q := by rw [htop]; trivial
      have h0 := h1 0
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _)] at h0
      simp at h0
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h0)
    · intro a b hab
      by_contra hnot
      push Not at hnot
      obtain ⟨ha_not, hb_not⟩ := hnot
      have ha_ex : ∃ d, dehom (MvPolynomial.homogeneousComponent d a) ∉ Q := by
        by_contra hall; push Not at hall; exact ha_not hall
      have hb_ex : ∃ d, dehom (MvPolynomial.homogeneousComponent d b) ∉ Q := by
        by_contra hall; push Not at hall; exact hb_not hall
      let da := Nat.find ha_ex
      let db := Nat.find hb_ex
      have hda : dehom (MvPolynomial.homogeneousComponent da a) ∉ Q := Nat.find_spec ha_ex
      have hdb : dehom (MvPolynomial.homogeneousComponent db b) ∉ Q := Nat.find_spec hb_ex
      have hprod_mem : dehom (MvPolynomial.homogeneousComponent (da + db) (a * b)) ∈ Q := hab (da + db)
      have hcoeff_sum :
          MvPolynomial.homogeneousComponent (da + db) (a * b) =
            ∑ i ∈ Finset.range (da + db + 1),
              MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent (da + db - i) b := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
        rw [Finset.sum_comm]
        by_cases he : e.degree = da + db
        · simp only [he, ↓reduceIte]
          refine Finset.sum_congr rfl fun xy hxy => ?_
          have hxy_add : xy.1 + xy.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
          have hdeg_add : xy.1.degree + xy.2.degree = da + db := by
            rw [← map_add, hxy_add, he]
          rw [Finset.sum_eq_single xy.1.degree]
          · simp [show xy.2.degree = da + db - xy.1.degree by omega]
          · intro i _ hi; simp [Ne.symm hi]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · simp only [he, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro xy hxy
          have hxy_add : xy.1 + xy.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
          have hdeg_ne : xy.1.degree + xy.2.degree ≠ da + db := by
            rw [← map_add, hxy_add]; exact he
          apply Finset.sum_eq_zero; intro i hi
          have hi_le : i ≤ da + db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : xy.1.degree = i
          · have h2 : xy.2.degree ≠ da + db - i := by omega
            simp [h1, h2]
          · simp [h1]
      rw [hcoeff_sum, map_sum] at hprod_mem
      have hrest : ∑ i ∈ (Finset.range (da + db + 1)).erase da,
          dehom (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent (da + db - i) b) ∈ Q := by
        apply Submodule.sum_mem; intro i hi
        have hi_ne : i ≠ da := (Finset.mem_erase.mp hi).1
        have hi_le : i ≤ da + db := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
        rw [map_mul]
        by_cases hlt : i < da
        · exact Q.mul_mem_right _ (not_not.mp (Nat.find_min ha_ex hlt))
        · have hlt_b : da + db - i < db := by omega
          exact Q.mul_mem_left _ (not_not.mp (Nat.find_min hb_ex hlt_b))
      have hsplit := Finset.add_sum_erase (Finset.range (da + db + 1))
        (fun i => dehom (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent (da + db - i) b))
        (Finset.mem_range.mpr (by omega : da < da + db + 1))
      rw [← hsplit, Nat.add_sub_cancel_left] at hprod_mem
      have hterm : dehom (MvPolynomial.homogeneousComponent da a * MvPolynomial.homogeneousComponent db b) ∈ Q := by
        have := Q.sub_mem hprod_mem hrest
        simpa using this
      rw [map_mul] at hterm
      exact (hQ.mem_or_mem hterm).elim hda hdb
  have hhomog_le_irrel : ∀ Q : Ideal (PolyRing ℂ N'), Q.IsPrime → homogIdeal Q < irrelIdeal N' := by
    intro Q hQ
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      rw [irrelIdeal_eq_ker_evalZero, RingHom.mem_ker]
      have h0 : dehom (MvPolynomial.homogeneousComponent 0 f) ∈ Q := hf 0
      have h0_eq : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
        by_cases he : e = 0
        · subst he
          simp only [map_zero, ↓reduceIte]
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        · have hdeg0 : e.degree ≠ 0 := by
            intro hd0; apply he; ext i
            have hsum0 : ∑ t : Fin (N' + 1), e t = 0 := by rwa [← Finsupp.degree_eq_sum]
            exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hdeg0),
            ite_eq_right_iff.mpr (fun h => absurd h.symm he)]
      rw [h0_eq] at h0
      have hC_dehom : dehom (MvPolynomial.C (MvPolynomial.eval 0 f)) = MvPolynomial.C (MvPolynomial.eval 0 f) := by
        simp [dehom]
      rw [hC_dehom] at h0
      by_contra hne
      apply hQ.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : PolyRing ℂ N') = MvPolynomial.C (MvPolynomial.eval 0 f)⁻¹ *
          MvPolynomial.C (MvPolynomial.eval 0 f) := by
        rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      rw [this]; exact Q.mul_mem_left _ h0
    · intro heq
      have hX0_mem : MvPolynomial.X ν₀ ∈ homogIdeal Q := by
        rw [heq]; exact Ideal.subset_span ⟨ν₀, rfl⟩
      have h1 := hX0_mem 1
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ ν₀)] at h1
      simp only [↓reduceIte, hdehom_X0] at h1
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  have hI_le_homog : ∀ Q : Ideal (PolyRing ℂ N'), J ≤ Q → I_proj ≤ homogIdeal Q := by
    intro Q hJQ f hf d
    have hfd : MvPolynomial.homogeneousComponent d f ∈ I_proj := by
      have h1 := hI_hom (d : ℤ) hf
      simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
      exact h1
    have hdiff : dehom (MvPolynomial.homogeneousComponent d f) - MvPolynomial.homogeneousComponent d f ∈
        RingHom.ker dehom.toRingHom := by
      rw [RingHom.mem_ker]; change dehom (dehom _ - _) = 0; rw [map_sub, hdehom_idem, sub_self]
    rw [hdehom_ker] at hdiff
    have h1 := hJQ (Ideal.mem_sup_left hfd)
    have h2 := hJQ (Ideal.mem_sup_right hdiff)
    have := Q.add_mem h2 h1
    simpa using this
  have hhomog_strict : ∀ {Q₁ Q₂ : Ideal (PolyRing ℂ N')}, J ≤ Q₁ → Q₁ < Q₂ → homogIdeal Q₁ < homogIdeal Q₂ := by
    intro Q₁ Q₂ hJQ₁ hlt
    refine lt_of_le_of_ne (fun f hf d => hlt.le (hf d)) ?_
    intro heq
    obtain ⟨f, hfQ₂, hfQ₁⟩ := IsConcreteLE.exists_of_lt hlt
    let F := homogAtVar ν₀ f.totalDegree f
    have hF_Q₂ : F ∈ homogIdeal Q₂ := by
      intro d
      rw [MvPolynomial.homogeneousComponent_of_mem (homogAtVar_isHomogeneous ν₀ f.totalDegree f)]
      split_ifs with hd
      · rw [hdehom_homog f.totalDegree f le_rfl]
        have hdiff : dehom f - f ∈ Ideal.span {MvPolynomial.X ν₀ - 1} := by
          rw [← hdehom_ker, RingHom.mem_ker]
          change dehom (dehom f - f) = 0; rw [map_sub, hdehom_idem, sub_self]
        have h2 := (hJQ₁.trans hlt.le) (Ideal.mem_sup_right hdiff)
        have := Q₂.add_mem h2 hfQ₂
        simpa using this
      · simp
    rw [← heq] at hF_Q₂
    have h1 := hF_Q₂ f.totalDegree
    rw [MvPolynomial.homogeneousComponent_of_mem (homogAtVar_isHomogeneous ν₀ f.totalDegree f)] at h1
    simp only [↓reduceIte, hdehom_homog f.totalDegree f le_rfl] at h1
    have hdiff : f - dehom f ∈ Ideal.span {MvPolynomial.X ν₀ - 1} := hsub_all f
    have h2 := hJQ₁ (Ideal.mem_sup_right hdiff)
    exact hfQ₁ (by simpa using Q₁.add_mem h2 h1)
  have hht_le2 : (irrelQuotIdeal I_proj).height ≤ (2 : ℕ∞) := by
    have hpoly_dim : ringKrullDim (PolyRing ℂ N') = ((N' + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]; simp
    have hR_le : ringKrullDim (PolyRing ℂ N' ⧸ I_proj) ≤ ((N' + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le I_proj).trans (le_of_eq hpoly_dim)
    have hne_top : (irrelQuotIdeal I_proj).height ≠ ⊤ := by
      by_cases hI_le : I_proj ≤ irrelIdeal N'
      · have : (irrelQuotIdeal I_proj).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
        have hle := (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I_proj)).trans hR_le
        intro htop; rw [htop] at hle
        exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
      · intro htop
        have h1 : projDim I_proj = 1 := hdim1
        unfold projDim at h1
        rw [htop] at h1
        simp at h1
    rw [← ENat.natCast_toNat hne_top]
    unfold projDim at hdim1
    exact_mod_cast (show (irrelQuotIdeal I_proj).height.toNat ≤ 2 by omega)
  change Order.krullDim (PrimeSpectrum (PolyRing ℂ N' ⧸ J)) ≤ 1
  refine iSup_le fun s => ?_
  by_contra hgt
  have hlen2 : 2 ≤ s.length := by
    have h1 : ¬ ((s.length : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := by simpa using hgt
    have h2 : ¬ s.length ≤ 1 := fun h => h1 (by exact_mod_cast h)
    omega
  let Q0 := Ideal.comap (Ideal.Quotient.mk J) (s ⟨0, by omega⟩).asIdeal
  let Q1 := Ideal.comap (Ideal.Quotient.mk J) (s ⟨1, by omega⟩).asIdeal
  let Q2 := Ideal.comap (Ideal.Quotient.mk J) (s ⟨2, by omega⟩).asIdeal
  have hQ0_p : Q0.IsPrime := Ideal.IsPrime.comap _
  have hQ1_p : Q1.IsPrime := Ideal.IsPrime.comap _
  have hQ2_p : Q2.IsPrime := Ideal.IsPrime.comap _
  have hJQ0 : J ≤ Q0 := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  have h01 : Q0 < Q1 := by
    have hlt : (s ⟨0, by omega⟩).asIdeal < (s ⟨1, by omega⟩).asIdeal :=
      s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => ?_
    obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt hlt
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hf1 : f ∈ Q1 := hx1
    rw [← heq] at hf1
    exact hx0 hf1
  have h12 : Q1 < Q2 := by
    have hlt : (s ⟨1, by omega⟩).asIdeal < (s ⟨2, by omega⟩).asIdeal :=
      s.strictMono (Fin.mk_lt_mk.mpr (by omega))
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => ?_
    obtain ⟨x, hx2, hx1⟩ := IsConcreteLE.exists_of_lt hlt
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hf2 : f ∈ Q2 := hx2
    rw [← heq] at hf2
    exact hx1 hf2
  have hI_le_irrel : I_proj ≤ irrelIdeal N' :=
    (hI_le_homog Q0 hJQ0).trans (hhomog_le_irrel Q0 hQ0_p).le
  let P0 := Ideal.map (Ideal.Quotient.mk I_proj) (homogIdeal Q0)
  let P1 := Ideal.map (Ideal.Quotient.mk I_proj) (homogIdeal Q1)
  let P2 := Ideal.map (Ideal.Quotient.mk I_proj) (homogIdeal Q2)
  have hmap_prime : ∀ {K : Ideal (PolyRing ℂ N')}, K.IsPrime → I_proj ≤ K →
      (Ideal.map (Ideal.Quotient.mk I_proj) K).IsPrime := fun hK hIK =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]; exact hIK)
  have hmap_lt : ∀ {K₁ K₂ : Ideal (PolyRing ℂ N')}, I_proj ≤ K₁ → K₁ < K₂ →
      Ideal.map (Ideal.Quotient.mk I_proj) K₁ < Ideal.map (Ideal.Quotient.mk I_proj) K₂ := by
    intro K₁ K₂ hIK₁ hlt
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => ?_
    obtain ⟨x, hx2, hx1⟩ := IsConcreteLE.exists_of_lt hlt
    have hmx : Ideal.Quotient.mk I_proj x ∈ Ideal.map (Ideal.Quotient.mk I_proj) K₁ :=
      heq.symm ▸ Ideal.mem_map_of_mem _ hx2
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmx
    rcases hmx with ⟨y, hy1, hyx⟩
    have hdiff : x - y ∈ I_proj := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
    exact hx1 (by simpa using K₁.add_mem hy1 (hIK₁ hdiff))
  have hP0_p : P0.IsPrime := hmap_prime (hhomog_prime Q0 hQ0_p) (hI_le_homog Q0 hJQ0)
  have hP1_p : P1.IsPrime := hmap_prime (hhomog_prime Q1 hQ1_p) (hI_le_homog Q1 (hJQ0.trans h01.le))
  have hP2_p : P2.IsPrime := hmap_prime (hhomog_prime Q2 hQ2_p) (hI_le_homog Q2 (hJQ0.trans (h01.trans h12).le))
  have hP3_p : (irrelQuotIdeal I_proj).IsPrime := (irrelQuotIdeal_isMaximal hI_le_irrel).isPrime
  have hP01 : P0 < P1 := hmap_lt (hI_le_homog Q0 hJQ0) (hhomog_strict hJQ0 h01)
  have hP12 : P1 < P2 := hmap_lt (hI_le_homog Q1 (hJQ0.trans h01.le)) (hhomog_strict (hJQ0.trans h01.le) h12)
  have hP23 : P2 < irrelQuotIdeal I_proj :=
    hmap_lt (hI_le_homog Q2 (hJQ0.trans (h01.trans h12).le)) (hhomog_le_irrel Q2 hQ2_p)
  have hstep1 : P0.height + 1 ≤ P1.height := Ideal.height_add_one_le_of_lt_of_isPrime hP01
  have hstep2 : P1.height + 1 ≤ P2.height := Ideal.height_add_one_le_of_lt_of_isPrime hP12
  have hstep3 : P2.height + 1 ≤ (irrelQuotIdeal I_proj).height := Ideal.height_add_one_le_of_lt_of_isPrime hP23
  have hge3 : (3 : ℕ∞) ≤ (irrelQuotIdeal I_proj).height := by
    calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ P0.height + 1 + 1 + 1 := add_le_add (add_le_add (add_le_add (zero_le : (0 : ℕ∞) ≤ P0.height) le_rfl) le_rfl) le_rfl
      _ ≤ P1.height + 1 + 1 := add_le_add (add_le_add hstep1 le_rfl) le_rfl
      _ ≤ P2.height + 1 := add_le_add hstep2 le_rfl
      _ ≤ (irrelQuotIdeal I_proj).height := hstep3
  have h32 : (3 : ℕ∞) ≤ 2 := hge3.trans hht_le2
  exact absurd (by exact_mod_cast h32 : 3 ≤ 2) (by omega)

/-- If `A` and `B` are finite-type `ℂ`-algebra integral domains with an injective `ℂ`-algebra
homomorphism `f : A →ₐ[ℂ] B` and `ringKrullDim B ≤ 1`, then `ringKrullDim A ≤ 1`. -/
theorem ringKrullDim_le_one_of_injective_algHom
    {A B : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Injective f)
    (hdimB : ringKrullDim B ≤ 1) :
    ringKrullDim A ≤ 1 := by
  obtain ⟨sB, gB, hgB_inj, hgB_int⟩ := exists_integral_inj_algHom_of_fg ℂ B
  let _ : Algebra (MvPolynomial (Fin sB) ℂ) B := gB.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin sB) ℂ) B := ⟨hgB_int⟩
  have hsB_le1 : sB ≤ 1 := by
    by_contra hgt; push Not at hgt
    let i0 : Fin sB := ⟨0, by omega⟩
    let i1 : Fin sB := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let ev1 : MvPolynomial (Fin sB) ℂ →ₐ[ℂ] MvPolynomial (Fin sB) ℂ :=
      MvPolynomial.aeval (fun i => if i = i0 then 0 else MvPolynomial.X i)
    let ev2 : MvPolynomial (Fin sB) ℂ →ₐ[ℂ] MvPolynomial (Fin sB) ℂ :=
      MvPolynomial.aeval (fun i => if i = i0 ∨ i = i1 then 0 else MvPolynomial.X i)
    let q₁ := RingHom.ker ev1.toRingHom
    let q₂ := RingHom.ker ev2.toRingHom
    have hq1_p : q₁.IsPrime := RingHom.ker_isPrime ev1.toRingHom
    have hq2_p : q₂.IsPrime := RingHom.ker_isPrime ev2.toRingHom
    have hbot_lt_q1 : (⊥ : Ideal (MvPolynomial (Fin sB) ℂ)) < q₁ := by
      refine lt_of_le_of_ne bot_le fun h => ?_
      have hX0 : MvPolynomial.X i0 ∈ q₁ := by simp [q₁, ev1]
      rw [← h, Ideal.mem_bot] at hX0; exact MvPolynomial.X_ne_zero i0 hX0
    have hq1_le_q2 : q₁ ≤ q₂ := fun p hp => by
      change ev2 p = 0
      have hcomp : ev2.comp ev1 = ev2 := by
        apply MvPolynomial.algHom_ext; intro i
        by_cases h0 : i = i0 <;> simp [ev1, ev2, h0]
      have h1 : ev2 (ev1 p) = ev2 p := AlgHom.congr_fun hcomp p
      rw [← h1, show ev1 p = 0 from hp, map_zero]
    have hq1_lt_q2 : q₁ < q₂ := by
      refine lt_of_le_of_ne hq1_le_q2 fun h => ?_
      have hX1 : MvPolynomial.X i1 ∈ q₂ := by simp [q₂, ev2]
      rw [← h] at hX1
      have h0 : ev1 (MvPolynomial.X i1) = 0 := hX1
      simp [ev1, hi01.symm] at h0
    obtain ⟨Q₁, hQ1_p, hQ1_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) q₁
        (fun x hx => by have h0 : x = 0 := hgB_inj (hx.trans (map_zero gB).symm); rw [h0]; exact q₁.zero_mem)
    have : Q₁.IsPrime := hQ1_p
    obtain ⟨Q₂, hQ1_le_Q2, hQ2_p, hQ2_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (S := B) q₂ Q₁
        (by rw [hQ1_over]; exact hq1_le_q2)
    have hbot_lt_Q1 : (⊥ : Ideal B) < Q₁ := lt_of_le_of_ne bot_le fun h =>
      hbot_lt_q1.ne (by rw [← hQ1_over, ← h, Ideal.under_def,
        Ideal.comap_bot_of_injective _ (show Function.Injective (algebraMap (MvPolynomial (Fin sB) ℂ) B) from hgB_inj)])
    have hQ1_lt_Q2 : Q₁ < Q₂ := lt_of_le_of_ne hQ1_le_Q2 fun h =>
      hq1_lt_q2.ne (by rw [← hQ1_over, ← hQ2_over, h])
    let ch : LTSeries (PrimeSpectrum B) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Q₁, hQ1_p⟩, ⟨Q₂, hQ2_p⟩]
        step := fun i => by fin_cases i <;> assumption }
    have hle2 : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B :=
      le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : WithBot ℕ∞)) ch
    have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast (hle2.trans hdimB)
    omega
  obtain ⟨sA, gA, hgA_inj, hgA_int⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let _ : Algebra (MvPolynomial (Fin sA) ℂ) A := gA.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin sA) ℂ) A := ⟨hgA_int⟩
  have hsA_le1 : sA ≤ 1 := by
    by_contra hgt; push Not at hgt
    let x1 : B := f (gA (MvPolynomial.X ⟨0, by omega⟩))
    let x2 : B := f (gA (MvPolynomial.X ⟨1, by omega⟩))
    have hfg_inj : Function.Injective (f.comp gA) := hf.comp hgA_inj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsB_le1 with rfl | rfl
    · rcases hgB_int x1 with ⟨P, hP_monic, hP_eval⟩
      let from0 : MvPolynomial (Fin 0) ℂ →+* ℂ := (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).toRingHom
      let P_C : Polynomial ℂ := P.map from0
      have hP_C_monic : P_C.Monic := hP_monic.map from0
      have hP_C_eval : Polynomial.aeval x1 P_C = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℂ B).comp from0 = gB.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [from0]
          · intro i; exact Fin.elim0 i
        rw [hcomp]; exact hP_eval
      let Q_mv : MvPolynomial (Fin sA) ℂ := Polynomial.aeval (MvPolynomial.X ⟨0, by omega⟩) P_C
      have hQ_ne : Q_mv ≠ 0 := by
        intro h0
        let toP : MvPolynomial (Fin sA) ℂ →ₐ[ℂ] Polynomial ℂ :=
          MvPolynomial.aeval (fun _ : Fin sA => (Polynomial.X : Polynomial ℂ))
        have hev : toP Q_mv = 0 := by rw [h0, map_zero]
        let aevX : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin sA) ℂ :=
          Polynomial.aeval (MvPolynomial.X (⟨0, by omega⟩ : Fin sA))
        have hcomp : toP.comp aevX = AlgHom.id ℂ (Polynomial ℂ) := by
          apply Polynomial.algHom_ext; simp [toP, aevX]
        have hP0 : P_C = 0 := by
          have h1 : toP (aevX P_C) = P_C := AlgHom.congr_fun hcomp P_C
          exact h1.symm.trans hev
        exact hP_C_monic.ne_zero hP0
      have hQ_zero : (f.comp gA) Q_mv = 0 := by
        let aevX : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin sA) ℂ :=
          Polynomial.aeval (MvPolynomial.X (⟨0, by omega⟩ : Fin sA))
        have hcomp : (f.comp gA).comp aevX = Polynomial.aeval x1 := by
          apply Polynomial.algHom_ext; simp [aevX, x1]
        exact (AlgHom.congr_fun hcomp P_C).trans hP_C_eval
      exact hQ_ne (hfg_inj (hQ_zero.trans (map_zero _).symm))
    · let u : B := gB (MvPolynomial.X 0)
      let from1 : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X)
      let to1 : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
      have hcomp_r : to1.comp from1 = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i; simp [to1, from1]
      have hring_u : (Polynomial.aeval u).toRingHom.comp from1.toRingHom = gB.toRingHom := by
        have h1 : (Polynomial.aeval u).comp from1 = gB := by
          have hgt : gB.comp to1 = Polynomial.aeval u := by apply Polynomial.algHom_ext; simp [to1, u]
          rw [← hgt, AlgHom.comp_assoc, hcomp_r, AlgHom.comp_id]
        exact congrArg AlgHom.toRingHom h1
      have hint_u : ∀ b : B, ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧
          Polynomial.eval₂ (Polynomial.aeval u).toRingHom b P = 0 := fun b => by
        rcases hgB_int b with ⟨Q, hQ_monic, hQ_eval⟩
        refine ⟨Q.map from1.toRingHom, hQ_monic.map from1.toRingHom, ?_⟩
        rw [Polynomial.eval₂_map, hring_u]; exact hQ_eval
      obtain ⟨P₁, hP₁_monic, hP₁_eval⟩ := hint_u x1
      obtain ⟨P₂, hP₂_monic, hP₂_eval⟩ := hint_u x2
      let d₁ := P₁.natDegree
      let d₂ := P₂.natDegree
      have hd₁_pos : 0 < d₁ := by
        by_contra h0; have hd0 : d₁ = 0 := by omega
        have hP1 : P₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP₁_monic hd0
        rw [hP1, Polynomial.eval₂_one] at hP₁_eval; exact one_ne_zero hP₁_eval
      have hd₂_pos : 0 < d₂ := by
        by_contra h0; have hd0 : d₂ = 0 := by omega
        have hP2 : P₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP₂_monic hd0
        rw [hP2, Polynomial.eval₂_one] at hP₂_eval; exact one_ne_zero hP₂_eval
      let M₁ := Finset.sup (Finset.range d₁) fun k => (P₁.coeff k).natDegree
      let M₂ := Finset.sup (Finset.range d₂) fun k => (P₂.coeff k).natDegree
      let M_deg := max M₁ M₂ + 1
      let span1 : ℕ → Submodule ℂ B := fun K =>
        Submodule.span ℂ {b | ∃ k ≤ K, ∃ i < d₁, b = u ^ k * x1 ^ i}
      have hx1_pow : ∀ n : ℕ, x1 ^ n ∈ span1 (n * M_deg) := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          by_cases hn : n < d₁
          · exact Submodule.subset_span ⟨0, Nat.zero_le _, n, hn, by simp⟩
          · have hxn : x1 ^ d₁ = -(∑ r ∈ Finset.range d₁, Polynomial.aeval u (P₁.coeff r) * x1 ^ r) := by
              have hsum := Polynomial.eval₂_eq_sum_range (f := (Polynomial.aeval u).toRingHom) (x := x1) (p := P₁)
              rw [hP₁_eval, Finset.sum_range_succ, hP₁_monic.coeff_natDegree, map_one, one_mul] at hsum
              exact eq_neg_of_add_eq_zero_right hsum.symm
            have hsplit : x1 ^ n = -(∑ r ∈ Finset.range d₁,
                Polynomial.aeval u (P₁.coeff r) * x1 ^ (n - d₁ + r)) := by
              have : x1 ^ n = x1 ^ (n - d₁) * x1 ^ d₁ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [this, hxn, mul_neg, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun r _ => ?_
              rw [pow_add]; ring
            rw [hsplit]
            apply Submodule.neg_mem
            apply Submodule.sum_mem; intro r hr
            have hr_lt : r < d₁ := Finset.mem_range.mp hr
            have hdeg_r : (P₁.coeff r).natDegree ≤ M₁ := Finset.le_sup (f := fun k => (P₁.coeff k).natDegree) hr
            have hih : x1 ^ (n - d₁ + r) ∈ span1 ((n - d₁ + r) * M_deg) := ih (n - d₁ + r) (by omega)
            rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
            apply Submodule.sum_mem; intro t ht
            have ht_le : t ≤ (P₁.coeff r).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            have hmul_mem : ∀ z ∈ span1 ((n - d₁ + r) * M_deg),
                ((P₁.coeff r).coeff t • u ^ t) * z ∈ span1 (n * M_deg) := by
              intro z hz
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
              · rintro _ ⟨k, hk, i, hi, rfl⟩
                rw [Algebra.smul_mul_assoc]
                apply Submodule.smul_mem
                apply Submodule.subset_span
                refine ⟨t + k, ?_, i, hi, by rw [pow_add]; ring⟩
                have h1 : t ≤ M_deg := by omega
                have h2 : (n - d₁ + r) + 1 ≤ n := by omega
                calc t + k ≤ M_deg + (n - d₁ + r) * M_deg := Nat.add_le_add h1 hk
                  _ = ((n - d₁ + r) + 1) * M_deg := by ring
                  _ ≤ n * M_deg := Nat.mul_le_mul_right M_deg h2
              · simp
              · intro a b _ _ ha hb
                have h1 := (span1 (n * M_deg)).add_mem ha hb
                rwa [← mul_add] at h1
              · intro c a _ ha
                have h1 := (span1 (n * M_deg)).smul_mem c ha
                rwa [← mul_smul_comm] at h1
            exact hmul_mem _ hih
      let span2 : ℕ → Submodule ℂ B := fun K =>
        Submodule.span ℂ {b | ∃ k ≤ K, ∃ j < d₂, b = u ^ k * x2 ^ j}
      have hx2_pow : ∀ n : ℕ, x2 ^ n ∈ span2 (n * M_deg) := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          by_cases hn : n < d₂
          · exact Submodule.subset_span ⟨0, Nat.zero_le _, n, hn, by simp⟩
          · have hxn : x2 ^ d₂ = -(∑ r ∈ Finset.range d₂, Polynomial.aeval u (P₂.coeff r) * x2 ^ r) := by
              have hsum := Polynomial.eval₂_eq_sum_range (f := (Polynomial.aeval u).toRingHom) (x := x2) (p := P₂)
              rw [hP₂_eval, Finset.sum_range_succ, hP₂_monic.coeff_natDegree, map_one, one_mul] at hsum
              exact eq_neg_of_add_eq_zero_right hsum.symm
            have hsplit : x2 ^ n = -(∑ r ∈ Finset.range d₂,
                Polynomial.aeval u (P₂.coeff r) * x2 ^ (n - d₂ + r)) := by
              have : x2 ^ n = x2 ^ (n - d₂) * x2 ^ d₂ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [this, hxn, mul_neg, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun r _ => ?_
              rw [pow_add]; ring
            rw [hsplit]
            apply Submodule.neg_mem
            apply Submodule.sum_mem; intro r hr
            have hr_lt : r < d₂ := Finset.mem_range.mp hr
            have hdeg_r : (P₂.coeff r).natDegree ≤ M₂ := Finset.le_sup (f := fun k => (P₂.coeff k).natDegree) hr
            have hih2 : x2 ^ (n - d₂ + r) ∈ span2 ((n - d₂ + r) * M_deg) := ih (n - d₂ + r) (by omega)
            rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
            apply Submodule.sum_mem; intro t ht
            have ht_le : t ≤ (P₂.coeff r).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            have hmul_mem : ∀ z ∈ span2 ((n - d₂ + r) * M_deg),
                ((P₂.coeff r).coeff t • u ^ t) * z ∈ span2 (n * M_deg) := by
              intro z hz
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
              · rintro _ ⟨k, hk, j, hj, rfl⟩
                rw [Algebra.smul_mul_assoc]
                apply Submodule.smul_mem
                apply Submodule.subset_span
                refine ⟨t + k, ?_, j, hj, by rw [pow_add]; ring⟩
                have h1 : t ≤ M_deg := by omega
                have h2 : (n - d₂ + r) + 1 ≤ n := by omega
                calc t + k ≤ M_deg + (n - d₂ + r) * M_deg := Nat.add_le_add h1 hk
                  _ = ((n - d₂ + r) + 1) * M_deg := by ring
                  _ ≤ n * M_deg := Nat.mul_le_mul_right M_deg h2
              · simp
              · intro a b _ _ ha hb
                have h1 := (span2 (n * M_deg)).add_mem ha hb
                rwa [← mul_add] at h1
              · intro c a _ ha
                have h1 := (span2 (n * M_deg)).smul_mem c ha
                rwa [← mul_smul_comm] at h1
            exact hmul_mem _ hih2
      let D : ℕ := 2 * d₁ * d₂ * M_deg + 2
      let W : Submodule ℂ B :=
        Submodule.span ℂ
          (Set.range fun p : Fin (2 * D * M_deg + 1) × Fin d₁ × Fin d₂ =>
            u ^ p.1.1 * x1 ^ p.2.1.1 * x2 ^ p.2.2.1)
      have hprod_in_W : ∀ a b : Fin (D + 1), x1 ^ a.1 * x2 ^ b.1 ∈ W := by
        intro a b
        have h1 := hx1_pow a.1
        have h2 := hx2_pow b.1
        refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
        · rintro _ ⟨k₁, hk₁, i, hi, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ h2
          · rintro _ ⟨k₂, hk₂, j, hj, rfl⟩
            have hk_lt : k₁ + k₂ < 2 * D * M_deg + 1 := by
              have ha_le : a.1 ≤ D := Nat.lt_succ_iff.mp a.2
              have hb_le : b.1 ≤ D := Nat.lt_succ_iff.mp b.2
              have h1' : k₁ ≤ D * M_deg := hk₁.trans (Nat.mul_le_mul_right M_deg ha_le)
              have h2' : k₂ ≤ D * M_deg := hk₂.trans (Nat.mul_le_mul_right M_deg hb_le)
              linarith
            have heq : (u ^ k₁ * x1 ^ i) * (u ^ k₂ * x2 ^ j) =
                u ^ (k₁ + k₂) * x1 ^ i * x2 ^ j := by rw [pow_add]; ring
            rw [heq]
            exact Submodule.subset_span ⟨(⟨k₁ + k₂, hk_lt⟩, ⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
          · simp
          · intro y₁ y₂ _ _ hy₁ hy₂; rw [mul_add]; exact W.add_mem hy₁ hy₂
          · intro c y _ hy; rw [mul_smul_comm]; exact W.smul_mem c hy
        · simp
        · intro y₁ y₂ _ _ hy₁ hy₂; rw [add_mul]; exact W.add_mem hy₁ hy₂
        · intro c y _ hy; rw [smul_mul_assoc]; exact W.smul_mem c hy
      let monFun : Fin (D + 1) × Fin (D + 1) → W := fun p => ⟨x1 ^ p.1.1 * x2 ^ p.2.1, hprod_in_W p.1 p.2⟩
      have hli : LinearIndependent ℂ monFun := by
        rw [Fintype.linearIndependent_iff]
        intro c hc p
        have hsum0 : ∑ q : Fin (D + 1) × Fin (D + 1), c q • (x1 ^ q.1.1 * x2 ^ q.2.1) = 0 := by
          have := congrArg Subtype.val hc
          simpa [monFun] using this
        let P_mv : MvPolynomial (Fin sA) ℂ :=
          ∑ q : Fin (D + 1) × Fin (D + 1),
            MvPolynomial.C (c q) * MvPolynomial.X ⟨0, by omega⟩ ^ q.1.1 * MvPolynomial.X ⟨1, by omega⟩ ^ q.2.1
        have hP_zero : (f.comp gA) P_mv = 0 := by
          dsimp only [P_mv]
          rw [map_sum, ← hsum0]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_mul, map_mul, map_pow, map_pow]
          have hC : (f.comp gA) (MvPolynomial.C (c q)) = algebraMap ℂ B (c q) := by
            exact (f.comp gA).commutes (c q)
          rw [hC, Algebra.smul_def, mul_assoc]
          rfl
        have hP_eq0 : P_mv = 0 := hfg_inj (hP_zero.trans (map_zero _).symm)
        let e : Fin sA →₀ ℕ := Finsupp.single ⟨0, by omega⟩ p.1.1 + Finsupp.single ⟨1, by omega⟩ p.2.1
        have hcoeff : P_mv.coeff e = 0 := by rw [hP_eq0]; simp
        dsimp only [P_mv] at hcoeff
        rw [MvPolynomial.coeff_sum] at hcoeff
        have hterm : ∀ q : Fin (D + 1) × Fin (D + 1),
            (MvPolynomial.C (c q) * MvPolynomial.X (⟨0, by omega⟩ : Fin sA) ^ q.1.1 *
              MvPolynomial.X (⟨1, by omega⟩ : Fin sA) ^ q.2.1).coeff e =
            if q = p then c q else 0 := by
          intro q
          have hmon : MvPolynomial.C (c q) * MvPolynomial.X (⟨0, by omega⟩ : Fin sA) ^ q.1.1 *
              MvPolynomial.X (⟨1, by omega⟩ : Fin sA) ^ q.2.1 =
              MvPolynomial.monomial
                (Finsupp.single ⟨0, by omega⟩ q.1.1 + Finsupp.single ⟨1, by omega⟩ q.2.1) (c q) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
            ring
          rw [hmon, MvPolynomial.coeff_monomial]
          have hiff : Finsupp.single (⟨0, by omega⟩ : Fin sA) q.1.1 + Finsupp.single ⟨1, by omega⟩ q.2.1 = e ↔ q = p := by
            constructor
            · intro heq
              have h0 := congrArg (fun u : Fin sA →₀ ℕ => u ⟨0, by omega⟩) heq
              have h1 := congrArg (fun u : Fin sA →₀ ℕ => u ⟨1, by omega⟩) heq
              simp only [e, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (show (⟨0, by omega⟩ : Fin sA) ≠ ⟨1, by omega⟩ by intro h; have := congrArg Fin.val h; simp at this),
                Finsupp.single_eq_of_ne (show (⟨1, by omega⟩ : Fin sA) ≠ ⟨0, by omega⟩ by intro h; have := congrArg Fin.val h; simp at this),
                add_zero, zero_add] at h0 h1
              exact Prod.ext (Fin.ext h0) (Fin.ext h1)
            · rintro rfl; rfl
          by_cases hqp : q = p
          · subst hqp; simp [e]
          · have hne : ¬ (Finsupp.single (⟨0, by omega⟩ : Fin sA) q.1.1 + Finsupp.single ⟨1, by omega⟩ q.2.1 = e) :=
              fun h => hqp (hiff.mp h)
            simp [hqp, hne]
        simp_rw [hterm] at hcoeff
        rw [Finset.sum_ite_eq'] at hcoeff
        simpa using hcoeff
      have : Module.Finite ℂ W :=
        Module.Finite.span_of_finite ℂ (Set.finite_range _)
      have hcard_le : Fintype.card (Fin (D + 1) × Fin (D + 1)) ≤ Module.finrank ℂ W :=
        hli.fintype_card_le_finrank
      let gW : Fin (2 * D * M_deg + 1) × Fin d₁ × Fin d₂ → B := fun p =>
        u ^ p.1.1 * x1 ^ p.2.1.1 * x2 ^ p.2.2.1
      have hrange_W : LinearMap.range (Fintype.linearCombination ℂ gW) = W := by
        rw [Fintype.range_linearCombination]
      have hfinrank_le : Module.finrank ℂ W ≤ Fintype.card (Fin (2 * D * M_deg + 1) × Fin d₁ × Fin d₂) := by
        rw [← hrange_W]
        calc Module.finrank ℂ (LinearMap.range (Fintype.linearCombination ℂ gW))
            ≤ Module.finrank ℂ (Fin (2 * D * M_deg + 1) × Fin d₁ × Fin d₂ → ℂ) :=
              LinearMap.finrank_range_le _
          _ = Fintype.card (Fin (2 * D * M_deg + 1) × Fin d₁ × Fin d₂) := Module.finrank_fintype_fun_eq_card ℂ
      have hnum := hcard_le.trans hfinrank_le
      simp only [Fintype.card_prod, Fintype.card_fin] at hnum
      have hcontr : (2 * D * M_deg + 1) * (d₁ * d₂) < (D + 1) * (D + 1) := by
        have h1 : 2 * D * M_deg * (d₁ * d₂) ≤ D * D := by
          have hle : 2 * M_deg * (d₁ * d₂) ≤ D := by
            dsimp only [D]; have : 2 * M_deg * (d₁ * d₂) = 2 * d₁ * d₂ * M_deg := by ring
            omega
          calc 2 * D * M_deg * (d₁ * d₂) = D * (2 * M_deg * (d₁ * d₂)) := by ring
            _ ≤ D * D := Nat.mul_le_mul_left D hle
        have h2 : d₁ * d₂ ≤ D := by
          dsimp only [D]
          have hM1 : 1 ≤ M_deg := by dsimp only [M_deg]; omega
          have hle1 : d₁ * d₂ ≤ d₁ * d₂ * M_deg := Nat.le_mul_of_pos_right _ (by omega)
          have hle2 : d₁ * d₂ * M_deg ≤ 2 * d₁ * d₂ * M_deg := by
            have : 2 * d₁ * d₂ * M_deg = 2 * (d₁ * d₂ * M_deg) := by ring
            omega
          omega
        calc (2 * D * M_deg + 1) * (d₁ * d₂)
            = 2 * D * M_deg * (d₁ * d₂) + d₁ * d₂ := by ring
          _ ≤ D * D + D := Nat.add_le_add h1 h2
          _ < (D + 1) * (D + 1) := by
              have : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by ring
              omega
      exact not_lt_of_ge hnum (by simpa [mul_assoc] using hcontr)
  have hstrict : StrictMono (PrimeSpectrum.comap gA.toRingHom) := by
    intro P Q hPQ
    obtain ⟨x, hxQ, hxP⟩ := IsConcreteLE.exists_of_lt (show P.asIdeal < Q.asIdeal from hPQ)
    exact Ideal.under_lt_under_of_integral_mem_sdiff (R := MvPolynomial (Fin sA) ℂ)
      (I := P.asIdeal) (J := Q.asIdeal) hPQ.le ⟨hxQ, hxP⟩ (hgA_int x)
  have hdim_le : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin sA) ℂ) :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap gA.toRingHom) hstrict
  have hmv : ringKrullDim (MvPolynomial (Fin sA) ℂ) = ((sA : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  rw [hmv] at hdim_le
  have hle1 : ((sA : ℕ) : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hsA_le1
  exact hdim_le.trans hle1

/-- **Affine-Intersecting Base Curve Dimension (`baseProjIdeal_ringKrullDim_eq_one`):**
For any prime saturated 1-dimensional ideal `I_bihom` on the embedded blow-up
(`MemSubvarietyBlowupBihom M gens k_seg I_bihom`, `projDim (comap weightedSegreEmb I_bihom) = 1`)
with `0 < A_geom · C`, surjective `M.phi`, and `X 0 ∉ Ideal.comap xEmbed I_bihom`, the projected
affine coordinate ring `EllipticAffineRing ℂ A_c B_c m ⧸ baseProjIdeal M I_bihom` has exact
Krull dimension `1`. -/
theorem baseProjIdeal_ringKrullDim_eq_one
    {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hSub : MemSubvarietyBlowupBihom M gens k_seg I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hSub.1.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom) :
    ringKrullDim (EllipticAffineRing ℂ A_c B_c m ⧸ baseProjIdeal M I_bihom) = 1 := by
  let I_base := Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  let p := baseProjIdeal M I_bihom
  have hI_base_hom := comap_xEmbed_isGradedSubmodule I_bihom hSub.1.1
  have hI_base_prime : I_base.IsPrime := Ideal.IsPrime.comap _
  have hp_prime : p.IsPrime :=
    baseProjIdeal_isPrime M hphi I_bihom hI_base_hom hI_base_prime hSub.2 hX0
  have : p.IsPrime := hp_prime
  let R_p := EllipticAffineRing ℂ A_c B_c m ⧸ p
  have : IsDomain R_p := Ideal.Quotient.isDomain p
  have : Algebra.FiniteType ℂ R_p := coordRing_finiteType ℂ A_c B_c m p
  have hle1 : ringKrullDim R_p ≤ 1 := by
    let N' := weightedSegreDim M.N M_gen k_seg
    let I_proj := Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom
    have hI_proj_hom := isGradedSubmodule_comap_weightedSegreEmb I_bihom hSub.1.1 k_seg
    obtain ⟨_, ⟨j₀, hj₀⟩⟩ :=
      exists_X_notMem_comap_xEmbed_and_exists_Y_notMem hk_seg I_bihom hSub.1.2.1 hSub.1.2.2.2
    let α_idx : Fin (M.N + 1) → DegIndex M.N k_seg := fun i =>
      ⟨Finsupp.single 0 (k_seg - 1) + Finsupp.single i 1, by
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
    let ν_idx : Fin (M.N + 1) → Fin (N' + 1) := fun i =>
      (weightedSegreEquiv M.N M_gen k_seg).symm (α_idx i, j₀)
    let J_proj : Ideal (PolyRing ℂ N') := I_proj ⊔ Ideal.span {MvPolynomial.X (ν_idx 0) - 1}
    have hXν0_not : MvPolynomial.X (ν_idx 0) ∉ I_proj := by
      intro hmem
      change weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X (ν_idx 0)) ∈ I_bihom at hmem
      rw [weightedSegreEmb_X_eq] at hmem
      have heq : weightedSegreEquiv M.N M_gen k_seg (ν_idx 0) = (α_idx 0, j₀) := by simp [ν_idx]
      rw [heq] at hmem
      have hxmon : xMonomial ℂ (α_idx 0).1 = (MvPolynomial.X (Sum.inl 0) : BihomRing M.N M_gen) ^ k_seg := by
        have hα0 : (α_idx 0).1 = Finsupp.single 0 k_seg := by
          dsimp only [α_idx]; rw [← Finsupp.single_add]; congr 1; omega
        rw [hα0]; unfold xMonomial
        rw [Finsupp.mapDomain_single, MvPolynomial.X_pow_eq_monomial]
      rw [hxmon] at hmem
      rcases hPrime.mem_or_mem hmem with hpow | hY
      · exact hX0 (hI_base_prime.mem_of_pow_mem k_seg (by
          change xEmbed M.N M_gen (MvPolynomial.X 0 ^ k_seg) ∈ I_bihom
          rw [map_pow, xEmbed_X]; exact hpow))
      · exact hj₀ hY
    have hI_proj_prime : I_proj.IsPrime := Ideal.IsPrime.comap _
    have hJ_proj_prime : J_proj.IsPrime := by
      let σ := Equiv.swap (0 : Fin (N' + 1)) (ν_idx 0)
      let eSwap : PolyRing ℂ N' ≃ₐ[ℂ] PolyRing ℂ N' := MvPolynomial.renameEquiv ℂ σ
      let I' := Ideal.comap eSwap.toRingHom I_proj
      have hI'_prime : I'.IsPrime := Ideal.IsPrime.comap _
      have hI'_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I' := by
        intro d f hf
        let f' : PolyRing ℂ N' := f
        have hf' : eSwap f' ∈ I_proj := hf
        change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) f' ∈ I'
        by_cases hd : 0 ≤ d
        · simp only [hd, ↓reduceIte]
          change eSwap (MvPolynomial.homogeneousComponent d.toNat f') ∈ I_proj
          rw [homogeneousComponent_renameEquiv σ d.toNat f']
          have h1 := hI_proj_hom (d.toNat : ℤ) hf'
          simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
          exact h1
        · simp only [hd, ↓reduceIte]; exact Ideal.zero_mem _
      have hX0' : MvPolynomial.X (0 : Fin (N' + 1)) ∉ I' := by
        intro hmem
        change eSwap (MvPolynomial.X 0) ∈ I_proj at hmem
        simp [eSwap, σ] at hmem
        exact hXν0_not hmem
      let J' := I' ⊔ Ideal.span {MvPolynomial.X (0 : Fin (N' + 1)) - 1}
      have hhom_mem : ∀ (D : ℕ) {a : PolyRing ℂ N'}, a ∈ I' → homogAtX0 D a ∈ I' := by
        intro D a ha; unfold homogAtX0; apply Submodule.sum_mem; intro d _
        have hcd : MvPolynomial.homogeneousComponent d a ∈ I' := by
          have h1 := hI'_hom (d : ℤ) ha
          simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
          exact h1
        exact Ideal.mul_mem_left _ _ hcd
      have hJ'_prime : J'.IsPrime := by
        constructor
        · intro htop
          have h1 : (1 : PolyRing ℂ N') ∈ J' := by rw [htop]; trivial
          rcases Submodule.mem_sup.mp h1 with ⟨a, ha, c, hc, hac⟩
          rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
          let D := b.totalDegree + 1
          have hhom1 := congrArg (homogAtX0 D) hac
          rw [homogAtX0_add, homogAtX0_one, mul_comm (MvPolynomial.X (0 : Fin (N' + 1)) - 1) b,
            homogAtX0_mul_X0_sub_one_eq_zero (Nat.lt_succ_self _), add_zero] at hhom1
          exact hX0' (hI'_prime.mem_of_pow_mem D (hhom1 ▸ hhom_mem D ha))
        · intro f g hfg
          rcases Submodule.mem_sup.mp hfg with ⟨a, ha, c, hc, hac⟩
          rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
          let D₁ := f.totalDegree; let D₂ := g.totalDegree
          let D := max (D₁ + D₂) (b.totalDegree + 1)
          have hb_lt : b.totalDegree < D := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
          have hhom_fg : homogAtX0 D (f * g) =
              MvPolynomial.X (0 : Fin (N' + 1)) ^ (D - (D₁ + D₂)) * (homogAtX0 D₁ f * homogAtX0 D₂ g) := by
            rw [← homogAtX0_mul (le_refl D₁) (le_refl D₂)]
            have hfg_deg : (f * g).totalDegree ≤ D₁ + D₂ := (MvPolynomial.totalDegree_mul f g).trans le_rfl
            unfold homogAtX0; rw [Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.range_mono (by omega : D₁ + D₂ + 1 ≤ D + 1))]
            · refine Finset.sum_congr rfl fun d hd => ?_
              have hd_le : d ≤ D₁ + D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              rw [← mul_assoc, ← pow_add, show D - (D₁ + D₂) + (D₁ + D₂ - d) = D - d by omega]
            · intro d _ hd; rw [Finset.mem_range] at hd
              rw [MvPolynomial.homogeneousComponent_eq_zero d (f * g) (by omega), mul_zero]
          have hhom_eq := congrArg (homogAtX0 D) hac
          rw [homogAtX0_add, mul_comm (MvPolynomial.X (0 : Fin (N' + 1)) - 1) b,
            homogAtX0_mul_X0_sub_one_eq_zero hb_lt, add_zero, hhom_fg] at hhom_eq
          have hfg_mem : homogAtX0 D₁ f * homogAtX0 D₂ g ∈ I' :=
            (hI'_prime.mem_or_mem (hhom_eq ▸ hhom_mem D ha)).resolve_left
              (fun hx => hX0' (hI'_prime.mem_of_pow_mem _ hx))
          rcases hI'_prime.mem_or_mem hfg_mem with hf_mem | hg_mem
          · left; rw [show f = homogAtX0 D₁ f + (f - homogAtX0 D₁ f) by ring]
            exact Ideal.add_mem J' (Ideal.mem_sup_left hf_mem)
              (Ideal.mem_sup_right (sub_homogAtX0_mem_span_X0_sub_one le_rfl))
          · right; rw [show g = homogAtX0 D₂ g + (g - homogAtX0 D₂ g) by ring]
            exact Ideal.add_mem J' (Ideal.mem_sup_left hg_mem)
              (Ideal.mem_sup_right (sub_homogAtX0_mem_span_X0_sub_one le_rfl))
      have hJ_eq : J_proj = Ideal.comap eSwap.symm.toRingHom J' := by
        ext x
        simp only [J_proj, J', I', Ideal.mem_comap]
        constructor
        · intro hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, rfl⟩
          rw [map_add]
          apply Ideal.add_mem
          · apply Ideal.mem_sup_left
            change eSwap (eSwap.symm a) ∈ I_proj; simpa using ha
          · rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
            apply Ideal.mem_sup_right
            change eSwap.symm ((MvPolynomial.X (ν_idx 0) - 1) * b) ∈ _
            rw [map_mul, map_sub, map_one]
            have hX : eSwap.symm (MvPolynomial.X (ν_idx 0)) = MvPolynomial.X (0 : Fin (N' + 1)) := by
              simp [eSwap, σ]
            rw [hX]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · intro hx
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, hac⟩
          have hx_eq : x = eSwap a + eSwap c := by
            have := congrArg eSwap hac; simpa [map_add] using this.symm
          rw [hx_eq]
          apply Ideal.add_mem
          · exact Ideal.mem_sup_left ha
          · rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
            apply Ideal.mem_sup_right
            rw [map_mul, map_sub, map_one]
            have hX : eSwap (MvPolynomial.X (0 : Fin (N' + 1))) = MvPolynomial.X (ν_idx 0) := by
              simp [eSwap, σ]
            rw [hX]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      rw [hJ_eq]
      exact Ideal.IsPrime.comap _
    have : J_proj.IsPrime := hJ_proj_prime
    have : IsDomain (PolyRing ℂ N' ⧸ J_proj) := Ideal.Quotient.isDomain J_proj
    have : Algebra.FiniteType ℂ (PolyRing ℂ N' ⧸ J_proj) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J_proj) Ideal.Quotient.mk_surjective
    let liftHom : PolyRing ℂ M.N →ₐ[ℂ] PolyRing ℂ N' :=
      MvPolynomial.aeval (fun i : Fin (M.N + 1) => MvPolynomial.X (ν_idx i))
    let ψ : PolyRing ℂ M.N →ₐ[ℂ] PolyRing ℂ N' ⧸ J_proj :=
      (Ideal.Quotient.mkₐ ℂ J_proj).comp liftHom
    let factor : BihomRing M.N M_gen :=
      (MvPolynomial.X (Sum.inl 0) : BihomRing M.N M_gen) ^ (k_seg - 1) * MvPolynomial.X (Sum.inr j₀)
    have hfactor_not : factor ∉ I_bihom := by
      intro hmem
      rcases hPrime.mem_or_mem hmem with hpow | hY
      · exact hX0 (hI_base_prime.mem_of_pow_mem (k_seg - 1) (by
          change xEmbed M.N M_gen (MvPolynomial.X 0 ^ (k_seg - 1)) ∈ I_bihom
          rw [map_pow, xEmbed_X]; exact hpow))
      · exact hj₀ hY
    have hseg_lift_X : ∀ i : Fin (M.N + 1),
        weightedSegreEmb M.N M_gen k_seg (liftHom (MvPolynomial.X i)) =
          factor * MvPolynomial.X (Sum.inl i) := by
      intro i
      simp only [liftHom, MvPolynomial.aeval_X, weightedSegreEmb_X_eq, ν_idx, Equiv.apply_symm_apply]
      dsimp only [α_idx, factor]
      have hxmon : xMonomial ℂ (Finsupp.single (0 : Fin (M.N + 1)) (k_seg - 1) + Finsupp.single i 1) =
          (MvPolynomial.X (Sum.inl 0) : BihomRing M.N M_gen) ^ (k_seg - 1) * MvPolynomial.X (Sum.inl i) := by
        unfold xMonomial
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hxmon]; ring
    have hseg_lift_hom : ∀ {d : ℕ} {f : PolyRing ℂ M.N}, f.IsHomogeneous d →
        weightedSegreEmb M.N M_gen k_seg (liftHom f) = factor ^ d * xEmbed M.N M_gen f := by
      intro d f hf
      conv_lhs => rw [f.as_sum, map_sum, map_sum]
      conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_deg : e.degree = d := by
        have h1 := hf (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        simpa [Finsupp.degree_eq_sum] using h1
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
      have hC1 : weightedSegreEmb M.N M_gen k_seg (liftHom (MvPolynomial.C (f.coeff e))) =
          MvPolynomial.C (f.coeff e) := by simp [liftHom]
      have hC2 : xEmbed M.N M_gen (MvPolynomial.C (f.coeff e)) = MvPolynomial.C (f.coeff e) := by
        simp [xEmbed]
      rw [hC1, hC2, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, map_prod, map_prod]
      have hprod : ∏ i : Fin (M.N + 1), weightedSegreEmb M.N M_gen k_seg (liftHom (MvPolynomial.X i ^ e i)) =
          factor ^ (∑ i : Fin (M.N + 1), e i) * ∏ i : Fin (M.N + 1), xEmbed M.N M_gen (MvPolynomial.X i ^ e i) := by
        calc ∏ i : Fin (M.N + 1), weightedSegreEmb M.N M_gen k_seg (liftHom (MvPolynomial.X i ^ e i))
            = ∏ i : Fin (M.N + 1), (factor ^ e i * xEmbed M.N M_gen (MvPolynomial.X i ^ e i)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [map_pow, map_pow, map_pow, hseg_lift_X i, mul_pow, xEmbed_X]
          _ = (∏ i : Fin (M.N + 1), factor ^ e i) * ∏ i : Fin (M.N + 1), xEmbed M.N M_gen (MvPolynomial.X i ^ e i) :=
              Finset.prod_mul_distrib
          _ = factor ^ (∑ i : Fin (M.N + 1), e i) * ∏ i : Fin (M.N + 1), xEmbed M.N M_gen (MvPolynomial.X i ^ e i) := by
              rw [Finset.prod_pow_eq_pow_sum]
      rw [hprod, ← Finsupp.degree_eq_sum, he_deg]; ring
    have hker_ψ : RingHom.ker ψ.toRingHom = I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
      apply le_antisymm
      · intro f hf
        have hmem : liftHom f ∈ J_proj := Ideal.Quotient.eq_zero_iff_mem.mp hf
        let D := f.totalDegree
        have hdiff : f - homogAtX0 D f ∈ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} :=
          sub_homogAtX0_mem_span_X0_sub_one le_rfl
        have hlift_X0 : liftHom (MvPolynomial.X (0 : Fin (M.N + 1)) - 1) = MvPolynomial.X (ν_idx 0) - 1 := by
          simp [liftHom]
        have hdiff_J : liftHom (f - homogAtX0 D f) ∈ J_proj := by
          rcases Ideal.mem_span_singleton.mp hdiff with ⟨b, hb⟩
          rw [hb, map_mul, hlift_X0]
          exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
        have hhom_J : liftHom (homogAtX0 D f) ∈ J_proj := by
          rw [map_sub] at hdiff_J
          have := J_proj.sub_mem hmem hdiff_J
          simpa using this
        have hhom_D : (liftHom (homogAtX0 D f)).IsHomogeneous D := by
          have h1 := homogAtX0_isHomogeneous D f
          have hlift_hom : ∀ {g : PolyRing ℂ M.N}, g.IsHomogeneous D → (liftHom g).IsHomogeneous D := by
            intro g hg
            rw [g.as_sum, map_sum]
            apply MvPolynomial.IsHomogeneous.sum
            intro e he
            have he_deg : e.degree = D := by
              have h2 := hg (MvPolynomial.mem_support_iff.mp he)
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at h2
              simpa [Finsupp.degree_eq_sum] using h2
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
            have hC : (liftHom (MvPolynomial.C (g.coeff e))).IsHomogeneous 0 := by
              simp [liftHom]; exact MvPolynomial.isHomogeneous_C _ _
            have hprod : (∏ i : Fin (M.N + 1), liftHom (MvPolynomial.X i ^ e i)).IsHomogeneous (∑ i, e i) := by
              have hgen : ∀ s : Finset (Fin (M.N + 1)),
                  (∏ i ∈ s, liftHom (MvPolynomial.X i ^ e i)).IsHomogeneous (∑ i ∈ s, e i) := by
                intro s; induction s using Finset.induction_on with
                | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (N' + 1)) ℂ
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.sum_insert ha]
                  have ha_h : (liftHom (MvPolynomial.X a ^ e a)).IsHomogeneous (e a) := by
                    rw [map_pow]; simp only [liftHom, MvPolynomial.aeval_X]
                    simpa using (MvPolynomial.isHomogeneous_X ℂ (ν_idx a)).pow (e a)
                  exact ha_h.mul ih
              exact hgen Finset.univ
            rw [← Finsupp.degree_eq_sum, he_deg] at hprod
            simpa [zero_add] using hC.mul hprod
          exact hlift_hom h1
        have hhom_Iproj : liftHom (homogAtX0 D f) ∈ I_proj := by
          let σ := Equiv.swap (0 : Fin (N' + 1)) (ν_idx 0)
          let eSwap : PolyRing ℂ N' ≃ₐ[ℂ] PolyRing ℂ N' := MvPolynomial.renameEquiv ℂ σ
          rcases Submodule.mem_sup.mp hhom_J with ⟨a, ha, c, hc, hac⟩
          rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
          let h_sw := eSwap.symm (liftHom (homogAtX0 D f))
          have hh_sw_hom : h_sw.IsHomogeneous D := isHomogeneous_renameEquiv σ.symm hhom_D
          let a_sw := eSwap.symm a
          let b_sw := eSwap.symm b
          have hac_sw : a_sw + b_sw * (MvPolynomial.X (0 : Fin (N' + 1)) - 1) = h_sw := by
            have h1 := congrArg eSwap.symm hac
            simp only [map_add, map_mul, map_sub, map_one] at h1
            have hX : eSwap.symm (MvPolynomial.X (ν_idx 0)) = MvPolynomial.X (0 : Fin (N' + 1)) := by
              simp [eSwap, σ]
            rw [hX, mul_comm (MvPolynomial.X 0 - 1)] at h1
            exact h1
          let D' := max D (b_sw.totalDegree + 1)
          have h1 := congrArg (homogAtX0 D') hac_sw
          rw [homogAtX0_add, homogAtX0_mul_X0_sub_one_eq_zero (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
            add_zero] at h1
          have h2 : homogAtX0 D' h_sw = MvPolynomial.X (0 : Fin (N' + 1)) ^ (D' - D) * h_sw := by
            unfold homogAtX0
            rw [Finset.sum_eq_single D]
            · rw [MvPolynomial.homogeneousComponent_of_mem hh_sw_hom]; simp
            · intro d _ hd; rw [MvPolynomial.homogeneousComponent_of_mem hh_sw_hom]; simp [hd]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          rw [h2] at h1
          have ha_sw_hom : eSwap (homogAtX0 D' a_sw) ∈ I_proj := by
            unfold homogAtX0; rw [map_sum]; apply Submodule.sum_mem; intro d _
            rw [map_mul, map_pow, homogeneousComponent_renameEquiv σ d a_sw]
            have h3 := hI_proj_hom (d : ℤ) ha
            simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h3
            have heq_a : eSwap a_sw = a := eSwap.apply_symm_apply a
            rw [heq_a]; exact I_proj.mul_mem_left _ h3
          have hpow_in : MvPolynomial.X (ν_idx 0) ^ (D' - D) * liftHom (homogAtX0 D f) ∈ I_proj := by
            have h3 := congrArg eSwap h1
            rw [map_mul, map_pow] at h3
            have hX : eSwap (MvPolynomial.X (0 : Fin (N' + 1))) = MvPolynomial.X (ν_idx 0) := by
              simp [eSwap, σ]
            have hh : eSwap h_sw = liftHom (homogAtX0 D f) := eSwap.apply_symm_apply _
            rw [hX, hh] at h3
            exact h3 ▸ ha_sw_hom
          exact (hI_proj_prime.mem_or_mem hpow_in).resolve_left
            (fun hx => hXν0_not (hI_proj_prime.mem_of_pow_mem _ hx))
        have hhom_Ibase : homogAtX0 D f ∈ I_base := by
          change xEmbed M.N M_gen (homogAtX0 D f) ∈ I_bihom
          have hmem_bi : factor ^ D * xEmbed M.N M_gen (homogAtX0 D f) ∈ I_bihom := by
            rw [← hseg_lift_hom (homogAtX0_isHomogeneous D f)]
            exact hhom_Iproj
          exact (hPrime.mem_or_mem hmem_bi).resolve_left
            (fun hf => hfactor_not (hPrime.mem_of_pow_mem D hf))
        rw [show f = homogAtX0 D f + (f - homogAtX0 D f) by ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hhom_Ibase) (Ideal.mem_sup_right hdiff)
      · refine sup_le ?_ ?_
        · intro f hf
          change Ideal.Quotient.mk J_proj (liftHom f) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.sum_homogeneousComponent f, map_sum]
          apply Submodule.sum_mem; intro d _
          apply Ideal.mem_sup_left
          change weightedSegreEmb M.N M_gen k_seg (liftHom (MvPolynomial.homogeneousComponent d f)) ∈ I_bihom
          rw [hseg_lift_hom (MvPolynomial.homogeneousComponent_isHomogeneous d f)]
          have hfd : MvPolynomial.homogeneousComponent d f ∈ I_base := by
            have h1 := hI_base_hom (d : ℤ) hf
            simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
            exact h1
          exact I_bihom.mul_mem_left _ hfd
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
          change Ideal.Quotient.mk J_proj (liftHom (MvPolynomial.X 0 - 1)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          simp only [liftHom, map_sub, MvPolynomial.aeval_X, map_one]
          exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have hcomap_p : Ideal.comap M.phi.toRingHom p = I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
      unfold p baseProjIdeal
      rw [Ideal.comap_map_of_surjective M.phi.toRingHom hphi]
      change I_base ⊔ RingHom.ker M.phi.toRingHom = _
      rw [ker_phi_eq_sup M, ← sup_assoc, sup_eq_left.mpr hSub.2]
    let compMap : PolyRing ℂ M.N →ₐ[ℂ] R_p := (Ideal.Quotient.mkₐ ℂ p).comp M.phi
    have hcomp_surj : Function.Surjective compMap := Ideal.Quotient.mk_surjective.comp hphi
    have hcomp_ker : RingHom.ker compMap.toRingHom = RingHom.ker ψ.toRingHom := by
      rw [hker_ψ, ← hcomap_p]
      ext x
      change Ideal.Quotient.mk p (M.phi x) = 0 ↔ M.phi x ∈ p
      exact Ideal.Quotient.eq_zero_iff_mem
    let eQ : (PolyRing ℂ M.N ⧸ RingHom.ker compMap.toRingHom) ≃ₐ[ℂ] R_p :=
      Ideal.quotientKerAlgEquivOfSurjective hcomp_surj
    let liftΨ : (PolyRing ℂ M.N ⧸ RingHom.ker compMap.toRingHom) →ₐ[ℂ] PolyRing ℂ N' ⧸ J_proj :=
      Ideal.Quotient.liftₐ (RingHom.ker compMap.toRingHom) ψ fun x hx => by
        rw [hcomp_ker] at hx; exact hx
    have hliftΨ_inj : Function.Injective liftΨ := by
      intro x y hxy
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      rw [Ideal.Quotient.eq]
      have h0 : ψ (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
      rw [hcomp_ker]; exact h0
    let emb : R_p →ₐ[ℂ] PolyRing ℂ N' ⧸ J_proj := liftΨ.comp eQ.symm.toAlgHom
    have hemb_inj : Function.Injective emb := hliftΨ_inj.comp eQ.symm.injective
    exact ringKrullDim_le_one_of_injective_algHom emb hemb_inj
      (ringKrullDim_quotient_affineChart_le_one I_proj hI_proj_hom hdim1 (ν_idx 0))
  have hge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim R_p := by
    obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ R_p
    let _ : Algebra (MvPolynomial (Fin s) ℂ) R_p := g.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) R_p := ⟨hg_int⟩
    have hs_ne0 : s ≠ 0 := by
      intro hs0; subst hs0
      have hall_const : ∀ u : R_p, ∃ c : ℂ, u = algebraMap ℂ R_p c := by
        intro u
        rcases hg_int u with ⟨P, hP_monic, hP_eval⟩
        let from0 : MvPolynomial (Fin 0) ℂ →+* ℂ := (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).toRingHom
        have hint : IsIntegral ℂ u := by
          refine ⟨P.map from0, hP_monic.map from0, ?_⟩
          rw [Polynomial.eval₂_map]
          have hcomp : (algebraMap ℂ R_p).comp from0 = g.toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [from0]
            · intro i; exact Fin.elim0 i
          rw [hcomp]; exact hP_eval
        exact eq_algebraMap_of_isIntegral_algClosed hint
      have hlin_mem : ∀ j : Fin (M.N + 1), ∃ c : ℂ,
          MvPolynomial.X j - MvPolynomial.C c * MvPolynomial.X (0 : Fin (M.N + 1)) ∈ I_base := by
        intro j
        obtain ⟨c, hc⟩ := hall_const (Ideal.Quotient.mk p (M.phi (MvPolynomial.X j)))
        refine ⟨c, ?_⟩
        have hmem_p : M.phi (MvPolynomial.X j - MvPolynomial.C c) ∈ p := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hc]
          have hC : Ideal.Quotient.mk p (M.phi (MvPolynomial.C c)) = algebraMap ℂ R_p c := by
            change (Ideal.Quotient.mkₐ ℂ p) (M.phi (algebraMap ℂ (PolyRing ℂ M.N) c)) = _
            rw [AlgHom.commutes, AlgHom.commutes]
          rw [hC, sub_self]
        have hcomap_p : Ideal.comap M.phi.toRingHom p = I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
          unfold p baseProjIdeal
          rw [Ideal.comap_map_of_surjective M.phi.toRingHom hphi]
          change I_base ⊔ RingHom.ker M.phi.toRingHom = _
          rw [ker_phi_eq_sup M, ← sup_assoc, sup_eq_left.mpr hSub.2]
        have hmem_sup : MvPolynomial.X j - MvPolynomial.C c ∈
            I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
          rw [← hcomap_p]; exact hmem_p
        rcases Submodule.mem_sup.mp hmem_sup with ⟨a, ha, u, hu, hau⟩
        rcases Ideal.mem_span_singleton.mp hu with ⟨b, rfl⟩
        let D := max 1 (b.totalDegree + 1)
        have hD_ge1 : 1 ≤ D := le_max_left 1 _
        have h1 := congrArg (homogAtX0 D) hau
        rw [homogAtX0_add, mul_comm (MvPolynomial.X 0 - 1) b,
          homogAtX0_mul_X0_sub_one_eq_zero (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
          add_zero] at h1
        have h2 : homogAtX0 D (MvPolynomial.X j - MvPolynomial.C c) =
            MvPolynomial.X (0 : Fin (M.N + 1)) ^ (D - 1) *
              (MvPolynomial.X j - MvPolynomial.C c * MvPolynomial.X 0) := by
          unfold homogAtX0
          have hsub_rng : ({0, 1} : Finset ℕ) ⊆ Finset.range (D + 1) := by
            intro d hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub_rng]
          · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
            rw [map_sub, map_sub,
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ j),
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c),
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ j),
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c)]
            simp only [Nat.zero_ne_one, ↓reduceIte, zero_sub, one_ne_zero, sub_zero, Nat.sub_zero]
            have hpow : (MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ^ D =
                MvPolynomial.X 0 ^ (D - 1) * MvPolynomial.X 0 := by
              rw [← pow_succ, Nat.sub_add_cancel hD_ge1]
            rw [hpow]
            ring
          · intro d _ hd
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
            rw [map_sub,
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℂ j),
              MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c)]
            simp [hd.1, hd.2]
        rw [h2] at h1
        have ha_hom : homogAtX0 D a ∈ I_base := by
          unfold homogAtX0; apply Submodule.sum_mem; intro d _
          have h3 := hI_base_hom (d : ℤ) ha
          simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h3
          exact I_base.mul_mem_left _ h3
        exact (hI_base_prime.mem_or_mem (h1 ▸ ha_hom)).resolve_left
          (fun hx => hX0 (hI_base_prime.mem_of_pow_mem _ hx))
      let L0 : BihomRing M.N M_gen := MvPolynomial.X (Sum.inl 0)
      have hL0_bihom : IsBihomogeneous L0 1 0 := by
        simpa [xEmbed_X] using xEmbed_isBihomogeneous (M_gen := M_gen) (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
      have hL0_nzd : ∀ x : BihomRing M.N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom L0 * x = 0 → x = 0 := by
        intro x hx
        rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (hPrime.mem_or_mem hx).resolve_left (fun h => hX0 (by simpa [xEmbed_X] using h))
      have hsat_top : bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {L0}) = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        refine ⟨1, fun ν => ?_⟩
        rw [pow_one, mul_one, weightedSegreEmb_X_eq]
        set α := (weightedSegreEquiv M.N M_gen k_seg ν).1
        have hpos : 0 < ∑ j : Fin (M.N + 1), α.1 j := by rw [← Finsupp.degree_eq_sum, α.2]; omega
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        obtain ⟨c, hc⟩ := hlin_mem j
        have hXj_in : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ∈ I_bihom ⊔ Ideal.span {L0} := by
          have hc' : MvPolynomial.X (Sum.inl j) - MvPolynomial.C c * L0 ∈ I_bihom := by
            have := hc
            change xEmbed M.N M_gen (MvPolynomial.X j - MvPolynomial.C c * MvPolynomial.X 0) ∈ I_bihom at this
            simpa [xEmbed, L0] using this
          rw [show (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) =
            (MvPolynomial.X (Sum.inl j) - MvPolynomial.C c * L0) + MvPolynomial.C c * L0 by ring]
          exact Ideal.add_mem _ (Ideal.mem_sup_left hc')
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
        have hdvd : (MvPolynomial.X (Sum.inl j) : BihomRing M.N M_gen) ∣ xMonomial ℂ α.1 := by
          let β : Fin (M.N + 1) →₀ ℕ := α.1 - Finsupp.single j 1
          have hadd : Finsupp.single j 1 + β = α.1 := by
            ext t; by_cases ht : t = j
            · subst ht; simp [β]; omega
            · simp [β, Finsupp.single_eq_of_ne ht]
          refine ⟨xMonomial ℂ β, ?_⟩
          unfold xMonomial
          rw [← hadd, Finsupp.mapDomain_add, Finsupp.mapDomain_single, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_assoc]
        exact Ideal.mul_mem_right _ _ hXj_in
      have hχ0 := bihomEulerChar_eq_zero_of_bihomSatIdeal_eq_top hk_seg
        (I_bihom ⊔ Ideal.span {L0}) (isBihomogeneousIdeal_sup_span_singleton I_bihom hSub.1.1 hL0_bihom)
        hsat_top 0 0
      rw [bihomEulerChar_sub_of_nzd hk_seg I_bihom hSub.1.1 L0 hL0_bihom hL0_nzd 0 0] at hχ0
      have hQ_deg : Q.totalDegree ≤ 1 := by
        rcases exists_bivariate_poly_of_diff_vanish 1
          (fun a b => bihomEulerChar hk_seg I_bihom hSub.1.1 a (-b))
          (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hSub.1.1 i j (by rw [hdim1]; exact hij) a b)
          with ⟨Q', hQ'_deg, hQ'_eval⟩
        have hQ_eq : Q = Q' := by
          apply sub_eq_zero.mp; apply mvPoly2_eq_zero_of_eval_int; intro a b
          rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
        rwa [hQ_eq]
      let c₁ : ℚ := Q.coeff (Finsupp.single (0 : Fin 2) 1)
      let c₀ : ℚ := Q.coeff (Finsupp.single (1 : Fin 2) 1)
      let c_const : ℚ := Q.coeff 0
      have hQ_lin : ∀ a b : ℚ, MvPolynomial.eval ![a, b] Q = c₁ * a + c₀ * b + c_const := by
        intro a b
        rw [MvPolynomial.eval_eq']
        have hsupp_sub : Q.support ⊆ {0, Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1} := by
          intro e he
          have hdeg : (e.sum fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree he).trans hQ_deg
          rw [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hdeg
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have h0 : e 0 = 0 ∨ e 0 = 1 := by omega
          rcases h0 with he0 | he0
          · have h1 : e 1 = 0 ∨ e 1 = 1 := by omega
            rcases h1 with he1 | he1
            · left; ext i; fin_cases i <;> simp [he0, he1]
            · right; right; ext i; fin_cases i <;> simp [he0, he1]
          · have he1 : e 1 = 0 := by omega
            right; left; ext i; fin_cases i <;> simp [he0, he1]
        rw [Finset.sum_subset hsupp_sub (fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he])]
        have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        have hne12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        rw [Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        simp only [c₁, c₀, c_const, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
          pow_zero, pow_one, mul_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      have hχQ : ((bihomEulerChar hk_seg I_bihom hSub.1.1 0 0 -
          bihomEulerChar hk_seg I_bihom hSub.1.1 (-1) 0 : ℤ) : ℚ) = 0 := by
        simpa using congrArg (Int.cast (R := ℚ)) hχ0
      push_cast at hχQ
      have h00 := hQ 0 0
      have hm10 := hQ (-1) 0
      simp only [neg_zero] at h00 hm10
      rw [h00, hm10, hQ_lin, hQ_lin] at hχQ
      have hc1_0 : c₁ = 0 := by push_cast at hχQ; linarith
      have hA_eq : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) = (c₁ : ℝ) := by
        rw [A_geom, A_div2, snapperKleimanForm_constArg, Fin.sum_univ_two]
        simp [snapperKleimanCoeffs, c₁]
      rw [hA_eq, hc1_0, Rat.cast_zero] at hA_pos
      exact lt_irrefl 0 hA_pos
    let i0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs_ne0⟩
    let ev1 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
      MvPolynomial.aeval (fun i => if i = i0 then 0 else MvPolynomial.X i)
    let q₁ : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker ev1.toRingHom
    have hq1_p : q₁.IsPrime := RingHom.ker_isPrime ev1.toRingHom
    have hbot_lt_q1 : (⊥ : Ideal (MvPolynomial (Fin s) ℂ)) < q₁ := by
      refine lt_of_le_of_ne bot_le fun h => ?_
      have hX0' : MvPolynomial.X i0 ∈ q₁ := by simp [q₁, ev1]
      rw [← h, Ideal.mem_bot] at hX0'; exact MvPolynomial.X_ne_zero i0 hX0'
    obtain ⟨Q₁, hQ1_p, hQ1_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R_p) q₁
        (fun x hx => by have h0 : x = 0 := hg_inj (hx.trans (map_zero g).symm); rw [h0]; exact q₁.zero_mem)
    have hbot_lt_Q1 : (⊥ : Ideal R_p) < Q₁ := lt_of_le_of_ne bot_le fun h =>
      hbot_lt_q1.ne (by rw [← hQ1_over, ← h, Ideal.under_def,
        Ideal.comap_bot_of_injective _ (show Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) R_p) from hg_inj)])
    let ch : LTSeries (PrimeSpectrum R_p) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Q₁, hQ1_p⟩]
        step := fun i => by fin_cases i; exact hbot_lt_Q1 }
    exact le_iSup (fun s : LTSeries (PrimeSpectrum R_p) => (s.length : WithBot ℕ∞)) ch
  exact le_antisymm hle1 hge1

/-- **Base Curve Extraction Dichotomy (`prime_horizontal_curve_model`):**
Given a **prime** saturated 1-dimensional ideal `I_bihom` on the embedded subvariety blow-up
(`MemBlowupBihom gens k_seg I_bihom`, `subvarietyBlowupRoot M gens k_seg ≤ I_bihom`,
`projDim (comap weightedSegreEmb I_bihom) = 1`, `0 < A_geom · C`), splits unconditionally into:
- **Case (a) (`X 0 ∈ comap xEmbed I_bihom`)**: `E_geom k₀_gen · C = 0`, hence
  `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` for every `σ ≥ 0`.
- **Case (b) (`X 0 ∉ comap xEmbed I_bihom`)**: produces `Γ : ConcreteCurveModel A_c B_c m`
  with `Γ.p = baseProjIdeal M I_bihom`. -/
theorem prime_horizontal_curve_model
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    (MvPolynomial.X (0 : Fin (M.N + 1)) ∈ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom ∧
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) = 0) ∨
    (MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom ∧
      ∃ Γ : ConcreteCurveModel A_c B_c m, Γ.p = baseProjIdeal M I_bihom) := by
  have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
  by_cases hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∈ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  · left
    exact ⟨hX0, curve_at_infinity_E_geom_eq_zero hk_seg M P d₀ d_aff g hg gens hgens_hom hspan hk₀_ge
      I_bihom hMem hPrime hdim1 Q hQ hX0⟩
  · right
    have hI_base_hom := comap_xEmbed_isGradedSubmodule I_bihom hMem.1
    have hI_base_prime : (Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom).IsPrime := Ideal.IsPrime.comap _
    have hp_prime := baseProjIdeal_isPrime M hphi I_bihom hI_base_hom hI_base_prime hSub.2 hX0
    have hdim_p := baseProjIdeal_ringKrullDim_eq_one hk_seg M hphi gens I_bihom hSub hPrime hdim1 Q hQ hA_pos hX0
    exact ⟨hX0, exists_concreteCurveModel_of_prime hΔ (baseProjIdeal M I_bihom) hp_prime hdim_p⟩

end BaseCurveExtraction

/-! ### Section 2: Projective Model Degree & Intersection Number Scaling -/

section ProjectiveModelDegree

variable {A_c B_c : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Local projective pole order of `M : ConcreteProjectiveModel` at a place `v : ProjPlace Γ`:
`max_{j : Fin (M.N + 1)} poleOrd Γ v (Γ.toFuncField (M.basisSec j))`. -/
def localModelPoleOrd
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) : ℕ :=
  Finset.univ.sup fun j : Fin (M.N + 1) => poleOrd Γ v (Γ.toFuncField (M.basisSec j))

/-- Total projective pole degree of `M` along `Γ`:
`modelProjDegree M Γ = ∑ᶠ v : ProjPlace Γ, (localModelPoleOrd M Γ v : ℝ)`. -/
def modelProjDegree
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) : ℝ :=
  ∑ᶠ v : ProjPlace Γ, (localModelPoleOrd M Γ v : ℝ)

lemma localModelPoleOrd_le_R_mul_localPolarWeight
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) :
    (localModelPoleOrd M Γ v : ℝ) ≤ R * localPolarWeight Γ w₀ w v := by
  unfold localModelPoleOrd
  obtain ⟨j₀, _, hsup⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin (M.N + 1) => poleOrd Γ v (Γ.toFuncField (M.basisSec j)))
  rw [hsup]
  exact poleOrd_toFuncField_le_of_inPolarSectionSpace Γ hw₀ hw hR.le (M.basisSec_mem j₀) v

lemma localModelPoleOrd_support_finite
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) :
    (Function.support (fun v : ProjPlace Γ => (localModelPoleOrd M Γ v : ℝ))).Finite := by
  refine (localPolarWeight_support_finite Γ hw₀ hw).subset fun v hv => ?_
  rw [Function.mem_support] at hv ⊢
  intro hlp0
  apply hv
  have hle := localModelPoleOrd_le_R_mul_localPolarWeight M Γ v
  rw [hlp0, mul_zero] at hle
  have hnn : (0 : ℝ) ≤ (localModelPoleOrd M Γ v : ℝ) := Nat.cast_nonneg _
  linarith

/-- Unconditional upper bound: `modelProjDegree M Γ ≤ R * curveWeightedDegree Γ w₀ w`. -/
theorem modelProjDegree_le_R_mul_curveWeightedDegree
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (Γ : ConcreteCurveModel A_c B_c m) :
    modelProjDegree M Γ ≤ R * curveWeightedDegree Γ w₀ w := by
  unfold modelProjDegree curveWeightedDegree
  have hsupp1 := localModelPoleOrd_support_finite M Γ
  have hsupp2 := localPolarWeight_support_finite Γ hw₀ hw
  let S : Finset (ProjPlace Γ) := hsupp1.toFinset ∪ hsupp2.toFinset
  rw [finsum_eq_sum_of_support_subset _ (fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp1.mem_toFinset.mpr hv))),
    finsum_eq_sum_of_support_subset _ (fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp2.mem_toFinset.mpr hv))),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => localModelPoleOrd_le_R_mul_localPolarWeight M Γ v

private lemma poleOrd_pow_eq (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ)
    (f : Γ.FuncField) (k : ℕ) :
    poleOrd Γ v (f ^ k) = k * poleOrd Γ v f := by
  by_cases hf : f = 0
  · cases k with
    | zero => simp [poleOrd, placeOrder]
    | succ k' => simp [hf, zero_pow (Nat.succ_ne_zero k'), poleOrd, placeOrder]
  · have hfk : f ^ k ≠ 0 := pow_ne_zero k hf
    have h1 := projEmbed_orderTop_eq_placeOrder Γ v hf
    have h2 := projEmbed_orderTop_eq_placeOrder Γ v hfk
    rw [map_pow, SmoothCurveModel.orderTop_pow_eq, h1, ← WithTop.coe_nsmul] at h2
    have hord : placeOrder Γ v (f ^ k) = (k : ℤ) * placeOrder Γ v f := by
      simpa [nsmul_eq_mul] using (WithTop.coe_injective h2).symm
    unfold poleOrd
    rw [hord]
    by_cases hneg : placeOrder Γ v f < 0
    · have : -((k : ℤ) * placeOrder Γ v f) = (k : ℤ) * (-placeOrder Γ v f) := by ring
      rw [this]
      have hnonneg : 0 ≤ -placeOrder Γ v f := by omega
      rw [Int.toNat_mul (Nat.cast_nonneg k) hnonneg, Int.toNat_natCast]
    · push Not at hneg
      have hnn : 0 ≤ (k : ℤ) * placeOrder Γ v f := mul_nonneg (Nat.cast_nonneg k) hneg
      have h0a : (-((k : ℤ) * placeOrder Γ v f)).toNat = 0 := Int.toNat_of_nonpos (by omega)
      have h0b : (-placeOrder Γ v f).toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [h0a, h0b, mul_zero]

/-- **Unconditional Lower Bound for the Canonical Model (`mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree`):**
For `M = ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR` and ANY `c_scale : ℝ`
with `0 ≤ c_scale`, `c_scale ≤ 2 * w₀ * ⌊R / (2 * w₀)⌋₊`, and `∀ i, c_scale ≤ w i * ⌊R / w i⌋₊`,
we have `c_scale * curveWeightedDegree Γ w₀ w ≤ modelProjDegree M Γ`. -/
theorem mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree
    (Γ : ConcreteCurveModel A_c B_c m)
    {c_scale : ℝ} (hc_nn : 0 ≤ c_scale)
    (hc0 : c_scale ≤ 2 * w₀ * (Nat.floor (R / (2 * w₀)) : ℝ))
    (hci : ∀ i : Fin m, c_scale ≤ w i * (Nat.floor (R / w i) : ℝ)) :
    c_scale * curveWeightedDegree Γ w₀ w ≤
      modelProjDegree (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) Γ := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  have hlocal : ∀ v : ProjPlace Γ, c_scale * localPolarWeight Γ w₀ w v ≤ (localModelPoleOrd M Γ v : ℝ) := by
    intro v
    let k_x : ℕ := Nat.floor (R / (2 * w₀))
    have hkx_mem : (⟨fun _ : Fin m => 0, (k_x, (0 : Fin 2))⟩ :
        Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R := by
      unfold polarSectionIndexSet
      rw [Finset.mem_sigma]
      refine ⟨(mem_weightedSimplex hR.le _).mpr (by simp [hR.le]), mem_polarBasisFinset.mpr ?_⟩
      simp only [Fin.val_zero, mul_zero, add_zero, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
      apply Nat.le_floor
      rw [le_div_iff₀ hw₀]
      have hfl : (k_x : ℝ) ≤ R / (2 * w₀) := Nat.floor_le (by positivity)
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * w₀)).mp hfl
      push_cast; linarith
    have hpb_x : polarBasisElem A_c B_c (fun _ : Fin m => 0) (k_x, (0 : Fin 2)) =
        (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) ^ k_x := by
      unfold polarBasisElem
      have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin m => 0) = (0 : Fin m →₀ ℕ) := by ext i; rfl
      rw [h0, MvPolynomial.monomial_zero', ← map_pow]
      apply congrArg MvPolynomial.C
      simp only [↓reduceIte]
      have hxpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A_c B_c : WeierstrassCoordRing ℂ A_c B_c) ^ k =
          ⟨Polynomial.X ^ k, 0⟩ := by
        intro k; induction k with
        | zero => apply WeierstrassCoordRing.ext <;> simp
        | succ k ih => rw [pow_succ, ih]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
      exact (hxpow k_x).symm
    let j_x : Fin (M.N + 1) :=
      (canonicalBasisEquiv (w₀ := w₀) hw hR).symm ⟨⟨fun _ => 0, (k_x, 0)⟩, hkx_mem⟩
    have hbx_eq : M.basisSec j_x = (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) ^ k_x := by
      dsimp only [M, ConcreteProjectiveModel.mkCanonical, j_x]
      simp only [Equiv.apply_symm_apply]
      exact hpb_x
    have hx_bound : c_scale * (((poleOrd Γ v Γ.xCoord : ℝ) / 2) / w₀) ≤ (localModelPoleOrd M Γ v : ℝ) := by
      have hle_sup : poleOrd Γ v (Γ.toFuncField (M.basisSec j_x)) ≤ localModelPoleOrd M Γ v :=
        Finset.le_sup (f := fun j => poleOrd Γ v (Γ.toFuncField (M.basisSec j))) (Finset.mem_univ j_x)
      have hord_x : poleOrd Γ v (Γ.toFuncField (M.basisSec j_x)) = k_x * poleOrd Γ v Γ.xCoord := by
        rw [hbx_eq, map_pow]; exact poleOrd_pow_eq Γ v Γ.xCoord k_x
      rw [hord_x] at hle_sup
      have hle_R : (k_x : ℝ) * (poleOrd Γ v Γ.xCoord : ℝ) ≤ (localModelPoleOrd M Γ v : ℝ) := by
        exact_mod_cast hle_sup
      have hsc : c_scale * (((poleOrd Γ v Γ.xCoord : ℝ) / 2) / w₀) ≤
          (2 * w₀ * (k_x : ℝ)) * (((poleOrd Γ v Γ.xCoord : ℝ) / 2) / w₀) :=
        mul_le_mul_of_nonneg_right hc0 (by positivity)
      have heq : (2 * w₀ * (k_x : ℝ)) * (((poleOrd Γ v Γ.xCoord : ℝ) / 2) / w₀) =
          (k_x : ℝ) * (poleOrd Γ v Γ.xCoord : ℝ) := by
        field_simp [hw₀.ne']
      linarith
    have hXi_bound : ∀ i : Fin m, c_scale * ((poleOrd Γ v (Γ.XCoord i) : ℝ) / w i) ≤ (localModelPoleOrd M Γ v : ℝ) := by
      intro i
      let k_i : ℕ := Nat.floor (R / w i)
      let d_i : Fin m → ℕ := fun t => if t = i then k_i else 0
      have hsum_d : ∑ t : Fin m, w t * (d_i t : ℝ) = w i * (k_i : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp [d_i]
        · intro t _ hti; simp [d_i, hti]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hki_mem : (⟨d_i, (0, (0 : Fin 2))⟩ :
          Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R := by
        unfold polarSectionIndexSet; rw [Finset.mem_sigma]
        refine ⟨(mem_weightedSimplex hR.le _).mpr ?_, mem_polarBasisFinset.mpr (by simp)⟩
        rw [hsum_d]
        have hfl : (k_i : ℝ) ≤ R / w i := Nat.floor_le (div_nonneg hR.le (hw i).le)
        exact (le_div_iff₀ (hw i)).mp hfl |>.trans_eq (by ring) |> fun h => by linarith
      have hpb_i : polarBasisElem A_c B_c d_i (0, (0 : Fin 2)) = (MvPolynomial.X i : R_EA A_c B_c m) ^ k_i := by
        unfold polarBasisElem
        have hd_eq : Finsupp.equivFunOnFinite.symm d_i = Finsupp.single i k_i := by
          ext t; change d_i t = Finsupp.single i k_i t
          by_cases hti : t = i
          · subst hti; simp [d_i]
          · simp [d_i, hti]
        rw [hd_eq]; simp only [↓reduceIte, pow_zero]
        change MvPolynomial.monomial (Finsupp.single i k_i) (1 : WeierstrassCoordRing ℂ A_c B_c) = _
        rw [MvPolynomial.X_pow_eq_monomial]
      let j_i : Fin (M.N + 1) :=
        (canonicalBasisEquiv (w₀ := w₀) hw hR).symm ⟨⟨d_i, (0, 0)⟩, hki_mem⟩
      have hbi_eq : M.basisSec j_i = (MvPolynomial.X i : R_EA A_c B_c m) ^ k_i := by
        dsimp only [M, ConcreteProjectiveModel.mkCanonical, j_i]
        simp only [Equiv.apply_symm_apply]
        exact hpb_i
      have hle_sup : poleOrd Γ v (Γ.toFuncField (M.basisSec j_i)) ≤ localModelPoleOrd M Γ v :=
        Finset.le_sup (f := fun j => poleOrd Γ v (Γ.toFuncField (M.basisSec j))) (Finset.mem_univ j_i)
      have hord_i : poleOrd Γ v (Γ.toFuncField (M.basisSec j_i)) = k_i * poleOrd Γ v (Γ.XCoord i) := by
        rw [hbi_eq, map_pow]; exact poleOrd_pow_eq Γ v (Γ.XCoord i) k_i
      rw [hord_i] at hle_sup
      have hle_R : (k_i : ℝ) * (poleOrd Γ v (Γ.XCoord i) : ℝ) ≤ (localModelPoleOrd M Γ v : ℝ) := by
        exact_mod_cast hle_sup
      have hsc : c_scale * ((poleOrd Γ v (Γ.XCoord i) : ℝ) / w i) ≤
          (w i * (k_i : ℝ)) * ((poleOrd Γ v (Γ.XCoord i) : ℝ) / w i) :=
        mul_le_mul_of_nonneg_right (hci i) (div_nonneg (Nat.cast_nonneg _) (hw i).le)
      have heq : (w i * (k_i : ℝ)) * ((poleOrd Γ v (Γ.XCoord i) : ℝ) / w i) =
          (k_i : ℝ) * (poleOrd Γ v (Γ.XCoord i) : ℝ) := by
        field_simp [(hw i).ne']
      linarith
    have hfold_bound : ∀ s : Finset (Fin m),
        c_scale * (s.fold max (0 : ℝ) fun i => (poleOrd Γ v (Γ.XCoord i) : ℝ) / w i) ≤
          (localModelPoleOrd M Γ v : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha, mul_max_of_nonneg _ _ hc_nn]
        exact max_le (hXi_bound a) ih
    unfold localPolarWeight
    rw [mul_max_of_nonneg _ _ hc_nn]
    exact max_le hx_bound (hfold_bound Finset.univ)
  unfold modelProjDegree curveWeightedDegree
  have hsupp1 := localModelPoleOrd_support_finite M Γ
  have hsupp2 := localPolarWeight_support_finite Γ hw₀ hw
  let S : Finset (ProjPlace Γ) := hsupp1.toFinset ∪ hsupp2.toFinset
  rw [finsum_eq_sum_of_support_subset _ (fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp1.mem_toFinset.mpr hv))),
    finsum_eq_sum_of_support_subset _ (fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp2.mem_toFinset.mpr hv))),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => hlocal v

/-- For `t ≥ 1`, `t / 2 ≤ ⌊t⌋₊`. -/
private lemma half_le_nat_floor {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (Nat.floor t : ℝ) := by
  by_cases h2 : t < 2
  · have h1 : (1 : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht)
    linarith
  · push Not at h2
    have hlt := Nat.lt_floor_add_one t
    linarith

/-- Unconditional `R / 2` lower bound for the canonical model whenever `2 * w₀ ≤ R` and `∀ i, w i ≤ R`. -/
theorem mkCanonical_half_R_mul_curveWeightedDegree_le_modelProjDegree
    (Γ : ConcreteCurveModel A_c B_c m)
    (hR0 : 2 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R) :
    (R / 2) * curveWeightedDegree Γ w₀ w ≤
      modelProjDegree (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) Γ := by
  apply mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree Γ (by positivity)
  · have ht : 1 ≤ R / (2 * w₀) := (one_le_div (by positivity)).mpr hR0
    have hf := half_le_nat_floor ht
    have hmul := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 2 * w₀)
    have heq : 2 * w₀ * (R / (2 * w₀) / 2) = R / 2 := by field_simp [hw₀.ne']
    linarith
  · intro i
    have ht : 1 ≤ R / w i := (one_le_div (hw i)).mpr (hRw i)
    have hf := half_le_nat_floor ht
    have hmul := mul_le_mul_of_nonneg_left hf (hw i).le
    have heq : w i * (R / w i / 2) = R / 2 := by field_simp [(hw i).ne']
    linarith

/-- **Exact Degree Identity (`mkCanonical_exact_R_mul_curveWeightedDegree_eq_modelProjDegree`):**
Whenever `R` is an exact integer multiple of `2 * w₀` and of every `w i`,
`modelProjDegree (mkCanonical ...) Γ = R * curveWeightedDegree Γ w₀ w`. -/
theorem mkCanonical_exact_R_mul_curveWeightedDegree_eq_modelProjDegree
    (Γ : ConcreteCurveModel A_c B_c m)
    (hdiv0 : ∃ n₀ : ℕ, R = (n₀ : ℝ) * (2 * w₀))
    (hdivi : ∀ i : Fin m, ∃ n_i : ℕ, R = (n_i : ℝ) * w i) :
    modelProjDegree (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) Γ =
      R * curveWeightedDegree Γ w₀ w := by
  apply le_antisymm (modelProjDegree_le_R_mul_curveWeightedDegree _ Γ)
  apply mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree Γ hR.le
  · rcases hdiv0 with ⟨n₀, hn₀⟩
    have hq : R / (2 * w₀) = (n₀ : ℝ) := by rw [hn₀]; field_simp [hw₀.ne']
    rw [hq, Nat.floor_natCast, hn₀]; ring_nf; exact le_rfl
  · intro i
    rcases hdivi i with ⟨n_i, hn_i⟩
    have hq : R / w i = (n_i : ℝ) := by rw [hn_i]; field_simp [(hw i).ne']
    rw [hq, Nat.floor_natCast, hn_i]; ring_nf; exact le_rfl

/-- **Intersection Number Scaling Bridge (`prime_curve_A_E_identities`):**
Combines `mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree` with the normalization
degree comparison `modelProjDegree M Γ ≤ A_geom · C` and exceptional multiplicity bound
`E_geom k₀_gen · C ≤ c_scale * H_sum` to produce the exact scaling inequalities needed by
`ConcreteCurveBridge.concrete_nonTorsion_component_ineq` and `concrete_originPeriod_component_ineq`. -/
theorem prime_curve_A_E_identities
    {k₀_gen : ℕ}
    (Γ : ConcreteCurveModel A_c B_c m)
    (Q : MvPolynomial (Fin 2) ℚ)
    {c_scale H_sum : ℝ} (hc_pos : 0 < c_scale)
    (hc0 : c_scale ≤ 2 * w₀ * (Nat.floor (R / (2 * w₀)) : ℝ))
    (hci : ∀ i : Fin m, c_scale ≤ w i * (Nat.floor (R / w i) : ℝ))
    (hA_norm : modelProjDegree (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) Γ ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (hE_mult : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      c_scale * H_sum) :
    c_scale * curveWeightedDegree Γ w₀ w ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) ∧
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      c_scale * H_sum :=
  ⟨(mkCanonical_c_scale_mul_curveWeightedDegree_le_modelProjDegree Γ hc_pos.le hc0 hci).trans hA_norm,
   hE_mult⟩

end ProjectiveModelDegree

/-! ### Section 3: Discharging `hvan_order`, `hpersist_bezout`, `hcoord_order`, `hdich`, and Prime Horizontal Curve Closures -/

section PrimeCurveClosure

/-- Discharges `hvan_order` from per-place local weighted multiplicity lower bounds `h_lam : Fin K → ℝ`
summing to `H_sum = ∑ lam, h_lam lam`. -/
theorem prime_hvan_order_of_local_mult
    {A_c B_c : ℂ} {m K : ℕ} (Γ : ConcreteCurveModel A_c B_c m)
    {w₀ v₀ θ σ : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (Q_pts : Fin K → ProjPlace Γ)
    (h_lam : Fin K → ℝ)
    (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hlocal : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        ∀ lam : Fin K,
          (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * h_lam lam ≤
            (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ)) :
    ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * (∑ lam : Fin K, h_lam lam) ≤
          ∑ lam : Fin K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ) := by
  intro N F_N hev γ hγ hnz
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun lam _ => hlocal N F_N hev γ hγ hnz lam

/-- Discharges `hcoord_order` from per-place local coordinate vanishing orders
when a single centre `lam₀` carries the total multiplicity `H_sum ≤ h_lam lam₀`. -/
theorem prime_hcoord_order_of_local_mult
    {A_c B_c : ℂ} {m K : ℕ} (Γ : ConcreteCurveModel A_c B_c m)
    {θ H_sum : ℝ} {w : Fin m → ℝ}
    (Q_pts : Fin K → ProjPlace Γ)
    (P : Fin K → AffinePoint ℂ A_c B_c m)
    (hsingle : 0 < H_sum →
      ∀ l : Fin m,
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
        ∃ lam₀ : Fin K, (w l / θ) * H_sum ≤
          (zeroOrd Γ (Q_pts lam₀)
            (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P lam₀).c l)))) : ℝ)) :
    0 < H_sum →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / θ) * H_sum ≤
          ∑ lam : Fin K,
            (zeroOrd Γ (Q_pts lam)
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ) := by
  intro hH l hnot
  obtain ⟨lam₀, hlam₀⟩ := hsingle hH l hnot
  refine ⟨(P lam₀).c l, hlam₀.trans ?_⟩
  exact Finset.single_le_sum
    (f := fun lam : Fin K => (zeroOrd Γ (Q_pts lam)
      (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P lam₀).c l)))) : ℝ))
    (fun lam _ => Nat.cast_nonneg _) (Finset.mem_univ lam₀)

/-- Discharges `hpersist_bezout` from transverse colength lower/upper bounds via
`WeightedBezout.lemma_4_3_weight_product_bound`. -/
theorem prime_hpersist_bezout_of_colength_bounds
    {A_c B_c : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A_c B_c m)
    {w₀ v₀ θ σ C_star : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hcolength : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M_mat B_set →
              ∃ (eB : Fin k ≃ B_set) (N' σ' ℓ₀ C dim : ℝ),
                0 < N' ∧ 0 < σ' ∧ 0 < ℓ₀ ∧
                C * ((Nat.factorial k : ℕ) : ℝ) * (ℓ₀ / σ') ^ k ≤ C_star ∧
                (σ' * N' / ℓ₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) *
                  ∏ j : Fin k, (Fin.cons v₀ (fun i => w i / θ) : Fin (m + 1) → ℝ) (eB j).1) ≤ dim ∧
                dim ≤ C * (N') ^ k / ∏ j : Fin k, (Fin.cons w₀ w : Fin (m + 1) → ℝ) (piv j))) :
    ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b) := by
  intro N F_N hN hF hvan r Z hZ_min hZ_le hstep n g hg_span
  obtain ⟨hW_ne, hbound⟩ := hcolength N F_N hN hF hvan r Z hZ_min hZ_le hstep n g hg_span
  refine ⟨hW_ne, fun k M_mat piv hRREF hspan B_set hB => ?_⟩
  obtain ⟨eB, N', σ', ℓ₀, C, dim, hN', hσ', hℓ₀, hC_le, hlow, hhigh⟩ :=
    hbound k M_mat piv hRREF hspan B_set hB
  let wFull : Fin (m + 1) → ℝ := Fin.cons w₀ w
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hwFull : ∀ a, 0 < wFull a := Fin.cases hw₀ hw
  have hvFull : ∀ b, 0 < vFull b := Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)
  have hprod := lemma_4_3_weight_product_bound
    (fun j : Fin k => wFull (piv j)) (fun j : Fin k => vFull (eB j).1)
    (fun j => hwFull (piv j)) (fun j => hvFull (eB j).1)
    hN' hσ' hℓ₀ hlow hhigh
  have hpiv_prod : ∏ a ∈ Finset.univ.image piv, wFull a = ∏ j : Fin k, wFull (piv j) :=
    Finset.prod_image (fun a _ b _ hab => hRREF.1 hab)
  have hB_prod : ∏ j : Fin k, vFull (eB j).1 = ∏ b ∈ B_set, vFull b := by
    rw [← Finset.prod_coe_sort B_set vFull]
    exact Fintype.prod_equiv eB (fun j => vFull (eB j).1) (fun b => vFull b.1) (fun _ => rfl)
  rw [← hpiv_prod, hB_prod] at hprod
  have hprod_v_nn : 0 ≤ ∏ b ∈ B_set, vFull b := Finset.prod_nonneg fun b _ => (hvFull b).le
  exact hprod.trans (mul_le_mul_of_nonneg_right hC_le hprod_v_nn)

/-- Directly wires `ConcreteCurveNormalization.concrete_conormal_rref_dichotomy`,
`NormalBasis.normalBasis_dichotomy`, and `ConcreteCurveZeroPole.concrete_omegaE_unconditionally_not_exact`
to deduce that `π_E` is constant on `Γ` (`∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c`). -/
theorem prime_conormal_rref_piE_const
    {A_c B_c : ℂ} {m n : ℕ} (Γ : ConcreteCurveModel A_c B_c m)
    {w v : Fin (m + 1) → ℝ} {C_star : ℝ}
    (hsep : SeparatedWeights w v C_star)
    (g : Fin n → EllipticAffineRing ℂ A_c B_c m)
    (hg : ∀ r : Fin n, g r ∈ Γ.p)
    (hW_ne : Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥)
    (htrans : ∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
      (piv : Fin k → Fin (m + 1)),
      IsDescRREF M_mat piv →
      Submodule.span Γ.FuncField (Set.range M_mat) =
        Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
      ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M_mat B_set →
        ∏ a ∈ Finset.univ.image piv, w a ≤ C_star * ∏ b ∈ B_set, v b) :
    ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c := by
  obtain ⟨k, M_mat, piv, hRREF, hspan, _, hcase1, hcase2⟩ :=
    Γ.concrete_conormal_rref_dichotomy g hg
  have hk : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    apply hW_ne
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨r, _⟩; exact Fin.elim0 r
    · exact bot_le
  rcases normalBasis_dichotomy hsep hRREF (htrans k M_mat piv hRREF hspan) with hc1 | hc2
  · exact (hcase1 hc1).2
  · by_contra hnonconst
    exact concrete_omegaE_unconditionally_not_exact Γ hnonconst (hcase2 ⟨hk, hc2.1, hc2.2⟩).2

/-- **Prime Horizontal Curve Inequality — Non-Torsion Branch (`prime_nonTorsion_hcurve_horiz`):**
Discharges the exact prime horizontal curve inequality
`(1 + (nonCircularSigma P : ℝ)) * (E_geom k₀_gen · C) ≤ A_geom · C`
on the embedded subvariety blow-up `subvarietyBlowupRoot M gens k_seg`:
- **Case (a) (`X 0 ∈ comap xEmbed I_bihom`)**: discharged **100% automatically** via
  `curve_at_infinity_E_geom_eq_zero` (`E_geom k₀_gen · C = 0`).
- **Case (b) (`X 0 ∉ comap xEmbed I_bihom`)**: automatically extracts `Γ : ConcreteCurveModel`
  with `Γ.p = baseProjIdeal M I_bihom` via `prime_horizontal_curve_model`, applies
  `prime_curve_A_E_identities` + `ConcreteCurveChain.unconditional_concrete_curve_inequality`! -/
theorem prime_nonTorsion_hcurve_horiz
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c P.m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin P.m → ℕ) (g_cent : Λ → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    {C_star : ℝ}
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) C_star)
    (I_bihom : Ideal (BihomRing
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
      gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N
      M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (haffine_data : ∀ (Γ : ConcreteCurveModel A_c B_c P.m),
      Γ.p = baseProjIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        I_bihom →
      ∃ (H_sum c_scale : ℝ)
        (Q_pts : Fin P.K → ProjPlace Γ) (_hQ_pts : Function.Injective Q_pts)
        (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N →ₗ[ℂ]
          (Fin P.K × {a // a ∈ strictWeightedSimplex
            (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)))
            (Fin.cases P.hv₀_pos (fun j => div_pos (hw j) P.hθ0))
            ((1 + 3 * (nonCircularSigma P : ℝ)) * N)} → ℂ)),
        0 < c_scale ∧
        c_scale ≤ 2 * (P.w₀ : ℝ) * (Nat.floor (R / (2 * (P.w₀ : ℝ))) : ℝ) ∧
        (∀ i : Fin P.m, c_scale ≤ w i * (Nat.floor (R / w i) : ℝ)) ∧
        modelProjDegree
          (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR) Γ ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) ∧
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          c_scale * H_sum ∧
        (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
          ev N F_N = 0 →
          ∀ (γ : Fin (P.m + 1) → ℕ),
            jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
              ((nonCircularSigma P : ℝ) /
                (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
            frameIter γ F_N.1 ∉ Γ.p →
            (1 + 3 * (nonCircularSigma P : ℝ) -
                (nonCircularSigma P : ℝ) /
                  (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N * H_sum ≤
              ∑ lam : Fin P.K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ)) ∧
        (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
          0 < N → F_N ≠ 0 →
          (∀ γ : Fin (P.m + 1) → ℕ,
            jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
              ((nonCircularSigma P : ℝ) /
                (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
            frameIter γ F_N.1 ∈ Γ.p) →
          ∀ (r : Fin (P.m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
            Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
            Z ≤ Γ.p →
            derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
            ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
              Ideal.span (Set.range g) = Z →
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
              (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
                (piv : Fin k → Fin (P.m + 1)),
                IsDescRREF M_mat piv →
                Submodule.span Γ.FuncField (Set.range M_mat) =
                  Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
                ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
                  ∏ a ∈ Finset.univ.image piv, Fin.cons (P.w₀ : ℝ) w a ≤
                    C_star * ∏ b ∈ B_set, Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)) b)) ∧
        (0 < H_sum →
          ∀ (l : Fin P.m),
            (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
            ∃ c : ℂ, (w l / (P.θ : ℝ)) * H_sum ≤
              ∑ lam : Fin P.K,
                (zeroOrd Γ (Q_pts lam)
                  (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ))) :
    (1 + (nonCircularSigma P : ℝ)) *
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c P.m (P.w₀ : ℝ)
      (nonCircular_hw₀_pos P) w hw R hR hR0 hRw
  rcases prime_horizontal_curve_model hk_seg hΔ M hphi P_pts d₀ d_aff g_cent hg_cent
    gens hgens_hom hspan hk₀_ge I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos with
    ⟨_, hE0⟩ | ⟨_, Γ, hΓp⟩
  · rw [hE0, mul_zero]; exact hA_pos.le
  · rcases haffine_data Γ hΓp with
      ⟨H_sum, c_scale, Q_pts, hQ_pts, ev, hc_pos, hc0, hci, hA_norm, hE_mult, hvan, hpers, hcoord⟩
    obtain ⟨hA_ge, hE_le⟩ :=
      prime_curve_A_E_identities Γ Q hc_pos hc0 hci hA_norm hE_mult
    exact concrete_nonTorsion_component_ineq P Γ hw hsep Q_pts hQ_pts ev
      hvan hpers hcoord hc_pos hA_ge hE_le

/-- **Prime Horizontal Curve Inequality — Origin-Period Branch (`prime_originPeriod_hcurve_horiz`):**
Discharges the exact prime horizontal curve inequality
`(1 + (nonCircularSigma P : ℝ)) * (E_geom k₀_gen · C) ≤ A_geom · C`
on the embedded subvariety blow-up `subvarietyBlowupRoot M gens k_seg`:
- **Case (a) (`X 0 ∈ comap xEmbed I_bihom`)**: discharged **100% automatically** via
  `curve_at_infinity_E_geom_eq_zero` (`E_geom k₀_gen · C = 0`).
- **Case (b) (`X 0 ∉ comap xEmbed I_bihom`)**: automatically extracts `Γ : ConcreteCurveModel`
  with `Γ.p = baseProjIdeal M I_bihom` via `prime_horizontal_curve_model`, applies
  `prime_curve_A_E_identities` + `PeriodInterpolationBridge.single_fiber_curve_bound_period`! -/
theorem prime_originPeriod_hcurve_horiz
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) (hR0 : 3 * (P.w₀ : ℝ) ≤ R) (hRw : ∀ i : Fin P.m, w i ≤ R)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c P.m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin P.m → ℕ) (g_cent : Λ → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin P.m, d_aff lam i) + 1)) ≤ k₀_gen)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (I_bihom : Ideal (BihomRing
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
      gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb
      (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR).N
      M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hA_pos : 0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (haffine_data : ∀ (Γ : ConcreteCurveModel A_c B_c P.m),
      Γ.p = baseProjIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
        I_bihom →
      ∃ (w_j H_sum c_scale : ℝ),
        0 < w_j ∧ 0 < c_scale ∧
        c_scale ≤ 2 * (P.w₀ : ℝ) * (Nat.floor (R / (2 * (P.w₀ : ℝ))) : ℝ) ∧
        (∀ i : Fin P.m, c_scale ≤ w i * (Nat.floor (R / w i) : ℝ)) ∧
        modelProjDegree
          (ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR) Γ ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) ∧
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          c_scale * H_sum ∧
        (0 < H_sum →
          ((w_j / (P.θ : ℝ)) * H_sum ≤ w_j * curveWeightedDegree Γ (P.w₀ : ℝ) w) ∨
          (1 / w₁ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w ∧
            H_sum ≤ (P.K : ℝ) * (P.θ : ℝ) / wₘ))) :
    (1 + (nonCircularSigma P : ℝ)) *
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c P.m (P.w₀ : ℝ)
      (nonCircular_hw₀_pos P) w hw R hR hR0 hRw
  rcases prime_horizontal_curve_model hk_seg hΔ M hphi P_pts d₀ d_aff g_cent hg_cent
    gens hgens_hom hspan hk₀_ge I_bihom hMem hRoot hPrime hdim1 Q hQ hA_pos with
    ⟨_, hE0⟩ | ⟨_, Γ, hΓp⟩
  · rw [hE0, mul_zero]; exact hA_pos.le
  · rcases haffine_data Γ hΓp with
      ⟨w_j, H_sum, c_scale, hw_j, hc_pos, hc0, hci, hA_norm, hE_mult, hdich⟩
    obtain ⟨hA_ge, hE_le⟩ :=
      prime_curve_A_E_identities Γ Q hc_pos hc0 hci hA_norm hE_mult
    exact concrete_originPeriod_component_ineq P hw₁ hwₘ hw_j hsep2
      (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)) hdich hc_pos hA_ge hE_le

end PrimeCurveClosure

end EllipticLog.PrimeCurveInequalityClosure
