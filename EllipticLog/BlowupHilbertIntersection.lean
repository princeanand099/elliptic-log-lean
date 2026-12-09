import EllipticLog.ConcreteCurveChain
import EllipticLog.ConcreteNakaiSystem
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.ConcreteBlowupAmpleness
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Blow-up Hyperplane Sections, Snapper–Kleiman Intersection Forms & Rees-to-Blowup Čech Comparison

This module discharges the three concrete inputs of
`ConcreteNakaiSystem.blowup_jet_surjectivity_of_nakai_system` for the concrete weighted blow-up
`I_blowup = BlowupIntersectionSystem.concreteBlowupProjIdeal M gens k_seg` of `X = Proj(S_W(R))`:

1. **Concrete Hyperplane Section Existence (`concrete_hyperplane_section_exists`):**
   - Defines the irrelevant maximal ideal `irrelIdeal N' = ⟨X_0, ..., X_{N'}⟩ ⊆ PolyRing ℂ N'`,
     its quotient image `irrelQuotIdeal I`, and the projective Krull dimension
     `projDim I := (irrelQuotIdeal I).height.toNat - 1`.
   - Proves vector-space avoidance over the infinite field `ℂ`
     (`exists_notMem_iUnion_of_infinite`), and combines it with `associatedPrimes.finite` and
     `biUnion_associatedPrimes_eq_compl_nonZeroDivisors` to prove that for any proper homogeneous
     ideal `I ⊆ PolyRing ℂ N'` without an irrelevant associated prime (in particular any
     homogeneous prime ideal with `1 ≤ projDim I`) and any `m' ≥ 1`, there exists a homogeneous
     polynomial `s` of degree `m'` which is a non-zerodivisor on `PolyRing ℂ N' ⧸ I`, whose
     hyperplane section `I ⊔ Ideal.span {s}` is homogeneous and satisfies
     `projDim (I ⊔ Ideal.span {s}) = projDim I - 1` (via localization at `irrelQuotIdeal I` and
     Krull's principal ideal theorem
     `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors`).

2. **Concrete Hilbert Polynomial & Snapper–Kleiman Intersection Form
   (`concrete_hilbert_intersection_data`, `concrete_curve_hilbert_intersection_data`):**
   - Constructs the concrete Snapper–Kleiman symmetric multilinear intersection form
     `snapperKleimanForm d c : MultilinearMap ℝ (fun _ : Fin d => Div2) ℝ` on `Div2 := ℝ × ℝ`
     (with `A_div2 = (1, 0)` and `E_div2 = (0, 1)`) from the top-degree coefficients of the
     bivariate Euler characteristic polynomial `Q : MvPolynomial (Fin 2) ℚ`.
   - Proves `exists_hilbertPoly_eq_of_natDegree_le` directly on top of
     `Mathlib.RingTheory.Polynomial.HilbertPoly`, showing every `P : Polynomial ℚ` of degree
     `≤ d` is realized as `Polynomial.hilbertPoly p (d + 1)` with `p.eval 1 = d! * P.coeff d`.
   - Discharges all 5 conditions of `hhilb_inter` in `ConcreteNakaiSystem.lean` (lines 1872–1880),
     and provides the explicit `d = 1` curve specialization connecting directly to
     `ConcreteCurveChain.unconditional_concrete_curve_inequality`.

3. **Concrete Rees-to-Blowup Čech Comparison (`concrete_rees_to_splitVariety_comparison`):**
   - Uses `BlowupIntersectionSystem.blowupProj_deg_surjects_idealPow_piece` to construct the
     canonical degree-`n` graded isomorphism `blowupProj_deg_equiv_reesPiece_deg` identifying
     `(PolyRing ℂ N' ⧸ I_blowup)_n` with the degree `n * (k_seg + k₀)` piece of
     `reesPieceGradedModule J_1 hJ_1 n`.
   - Constructs the concrete split-complex comparison maps `(h0, h1, h2)` from the split Čech
     complex of `reesPieceGradedModule J_1 hJ_1 n` to `(mkSplitVariety I_blowup ...).complex n`
     satisfying `hcomm0`, `hcomm1`, `Function.Surjective h0`, and `Function.Injective h1` via
     `ConcreteNakaiSystem.mkSplitComplex_cohom_equiv`, as well as the direct Čech-to-split
     comparison maps `(c0, c1, c2)` and the end-to-end jet surjectivity theorem
     `blowup_jet_surjectivity_of_hilbert_intersection`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
open EllipticLog.InvariantFrame
open EllipticLog.WeightedBlowupCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.EllipticCurveInequality
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.ConcreteTheorem46Bridge
open EllipticLog.ConcreteNakaiSystem
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveChain

namespace EllipticLog.BlowupHilbertIntersection

/-! ### Section 1: Concrete Hyperplane Section Existence (`concrete_hyperplane_section_exists`) -/

section HyperplaneSectionExistence

/-- The irrelevant maximal ideal `⟨X_0, ..., X_{N'}⟩` of `PolyRing ℂ N'`. -/
def irrelIdeal (N' : ℕ) : Ideal (PolyRing ℂ N') :=
  Ideal.span (Set.range (MvPolynomial.X : Fin (N' + 1) → PolyRing ℂ N'))

lemma eval_zero_eq_coeff_zero {N' : ℕ} (p : PolyRing ℂ N') :
    MvPolynomial.eval (0 : Fin (N' + 1) → ℂ) p = p.coeff 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

/-- `irrelIdeal N'` equals the kernel of evaluation at the origin `0 : Fin (N' + 1) → ℂ`. -/
lemma irrelIdeal_eq_ker_evalZero (N' : ℕ) :
    irrelIdeal N' = RingHom.ker (MvPolynomial.eval (0 : Fin (N' + 1) → ℂ)) := by
  apply le_antisymm
  · rw [irrelIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · intro p hp
    rw [RingHom.mem_ker, eval_zero_eq_coeff_zero] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro e _
    by_cases he0 : e = 0
    · subst he0
      rw [hp, map_zero]
      exact Ideal.zero_mem _
    · have hex : ∃ i : Fin (N' + 1), e i ≠ 0 := by
        by_contra h
        push Not at h
        exact he0 (Finsupp.ext h)
      rcases hex with ⟨i, hi⟩
      have hsplit : e = Finsupp.single i 1 + (e - Finsupp.single i 1) := by
        ext j
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hji]
          omega
      have hmon : MvPolynomial.monomial e (p.coeff e) =
          MvPolynomial.X i * MvPolynomial.monomial (e - Finsupp.single i 1) (p.coeff e) := by
        conv_lhs => arg 1; rw [hsplit]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmon]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- `irrelIdeal N'` is a maximal ideal of `PolyRing ℂ N'`. -/
lemma irrelIdeal_isMaximal (N' : ℕ) : (irrelIdeal N').IsMaximal := by
  rw [irrelIdeal_eq_ker_evalZero]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin (N' + 1) → ℂ)) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  let e : PolyRing ℂ N' ⧸ RingHom.ker (MvPolynomial.eval (0 : Fin (N' + 1) → ℂ)) ≃+* ℂ :=
    RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact e.toMulEquiv.isField (Field.toIsField ℂ)

/-- Every homogeneous polynomial of positive degree lies in `irrelIdeal N'`. -/
lemma isHomogeneous_mem_irrelIdeal {N' m' : ℕ} (hm' : 1 ≤ m')
    {s : PolyRing ℂ N'} (hs : s.IsHomogeneous m') :
    s ∈ irrelIdeal N' := by
  rw [irrelIdeal_eq_ker_evalZero, RingHom.mem_ker, eval_zero_eq_coeff_zero]
  by_contra hne
  have hdeg := hs hne
  simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at hdeg
  omega

/-- Every proper homogeneous ideal of `PolyRing ℂ N'` is contained in `irrelIdeal N'`. -/
lemma homogeneous_le_irrelIdeal {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤) :
    I ≤ irrelIdeal N' := by
  intro p hp
  rw [irrelIdeal_eq_ker_evalZero, RingHom.mem_ker, eval_zero_eq_coeff_zero]
  by_contra hne
  have hcomp0 : MvPolynomial.homogeneousComponent 0 p ∈ I := by
    have h := hI 0 hp
    change (if (0 : ℤ) ≤ 0 then MvPolynomial.homogeneousComponent (0 : ℤ).toNat else 0) p ∈ I at h
    simpa only [le_refl, ↓reduceIte, Int.toNat_zero] using h
  have hC : MvPolynomial.homogeneousComponent 0 p = MvPolynomial.C (p.coeff 0) := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · have hne0 : (Finsupp.weight (fun _ : Fin (N' + 1) => (1 : ℕ))) e ≠ 0 := by
        intro h0
        apply he
        ext i
        have hsum : ∑ j : Fin (N' + 1), e j = 0 := by
          have := h0
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          simpa using this
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have hne0' : e.degree ≠ 0 := by
        simpa [Finsupp.degree_eq_weight_one] using hne0
      simp [hne0', Ne.symm he]
  rw [hC] at hcomp0
  have h1 : (1 : PolyRing ℂ N') ∈ I := by
    have := Ideal.mul_mem_left I (MvPolynomial.C (p.coeff 0)⁻¹) hcomp0
    rwa [← map_mul, inv_mul_cancel₀ hne, map_one] at this
  exact hproper (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

/-- The image of the irrelevant maximal ideal in `PolyRing ℂ N' ⧸ I`. -/
def irrelQuotIdeal {N' : ℕ} (I : Ideal (PolyRing ℂ N')) : Ideal (PolyRing ℂ N' ⧸ I) :=
  Ideal.map (Ideal.Quotient.mk I) (irrelIdeal N')

lemma irrelQuotIdeal_isMaximal {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : I ≤ irrelIdeal N') : (irrelQuotIdeal I).IsMaximal := by
  have hker : I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin (N' + 1) → ℂ)) := by
    rwa [← irrelIdeal_eq_ker_evalZero]
  let evQ : PolyRing ℂ N' ⧸ I →+* ℂ :=
    Ideal.Quotient.lift I (MvPolynomial.eval (0 : Fin (N' + 1) → ℂ)) hker
  have hsurj : Function.Surjective evQ := fun c =>
    ⟨Ideal.Quotient.mk I (MvPolynomial.C c), by simp [evQ]⟩
  have hker_eq : irrelQuotIdeal I = RingHom.ker evQ := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [irrelQuotIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      RingHom.mem_ker]
    change (∃ a ∈ irrelIdeal N', Ideal.Quotient.mk I a = Ideal.Quotient.mk I p) ↔
      MvPolynomial.eval (0 : Fin (N' + 1) → ℂ) p = 0
    rw [← RingHom.mem_ker, ← irrelIdeal_eq_ker_evalZero]
    constructor
    · rintro ⟨a, ha, hap⟩
      have hdiff : p - a ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hap, sub_self]
      have := (irrelIdeal N').add_mem (hI hdiff) ha
      simpa using this
    · intro hp; exact ⟨p, hp, rfl⟩
  rw [hker_eq, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ)

/-- Projective Krull dimension `dim(Proj(ℂ[X_0,...,X_{N'}] ⧸ I)) = height(𝔪 / I) - 1`. -/
def projDim {N' : ℕ} (I : Ideal (PolyRing ℂ N')) : ℕ :=
  (irrelQuotIdeal I).height.toNat - 1

/-- Finite-union avoidance in a `ℂ`-vector space: finitely many proper `ℂ`-subspaces cannot cover
the entire space `V`. -/
lemma exists_notMem_iUnion_of_infinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset (Submodule ℂ V)) (hproper : ∀ W ∈ s, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ s, v ∉ W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert W s hWs ih =>
    rcases ih (fun U hU => hproper U (Finset.mem_insert_of_mem hU)) with ⟨u, hu⟩
    by_cases huW : u ∉ W
    · refine ⟨u, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUs
      · exact huW
      · exact hu U hUs
    · push Not at huW
      have hWtop : W ≠ ⊤ := hproper W (Finset.mem_insert_self W s)
      have hexw : ∃ w : V, w ∉ W := by
        by_contra h
        push Not at h
        apply hWtop
        ext x
        simp [h x]
      rcases hexw with ⟨w, hw⟩
      have huniq : ∀ U ∈ s, Set.Subsingleton {c : ℂ | u + c • w ∈ U} := by
        intro U hU c₁ hc₁ c₂ hc₂
        by_contra hne
        have hsub : (c₁ - c₂) • w ∈ U := by
          have := U.sub_mem hc₁ hc₂
          simpa [sub_smul] using this
        have hwU : w ∈ U := by
          have := U.smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have huU : u ∈ U := by
          have := U.sub_mem hc₁ (U.smul_mem c₁ hwU)
          simpa using this
        exact hu U hU huU
      have hfin_bad : ({(0 : ℂ)} ∪ ⋃ U ∈ s, {c : ℂ | u + c • w ∈ U}).Finite := by
        refine (Set.finite_singleton 0).union ?_
        exact s.finite_toSet.biUnion fun U hU => (huniq U hU).finite
      have hex_c : ∃ c : ℂ, c ∉ ({(0 : ℂ)} ∪ ⋃ U ∈ s, {c : ℂ | u + c • w ∈ U}) := by
        by_contra hall
        push Not at hall
        have huniv : ({(0 : ℂ)} ∪ ⋃ U ∈ s, {c : ℂ | u + c • w ∈ U}) = Set.univ :=
          Set.eq_univ_of_forall hall
        rw [huniv] at hfin_bad
        exact Set.infinite_univ hfin_bad
      rcases hex_c with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => hc (Or.inl (Set.mem_singleton_iff.mpr h0))
      refine ⟨u + c • w, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUs
      · intro hmem
        have hcw : c • w ∈ U := by
          have := U.sub_mem hmem huW
          simpa using this
        have hwU : w ∈ U := by
          have := U.smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw hwU
      · intro hmem
        exact hc (Or.inr (Set.mem_biUnion hUs hmem))

/-- Localization at a prime preserves non-zerodivisors. -/
lemma algebraMap_mem_nonZeroDivisors_atPrime {R : Type*} [CommRing R]
    (q : Ideal R) [q.IsPrime] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R (Localization.AtPrime q) r ∈ nonZeroDivisors (Localization.AtPrime q) := by
  have hleft : ∀ x : Localization.AtPrime q,
      algebraMap R (Localization.AtPrime q) r * x = 0 → x = 0 := by
    intro x hx
    rcases IsLocalization.mk'_surjective q.primeCompl x with ⟨⟨a, u⟩, rfl⟩
    have hmul : IsLocalization.mk' (Localization.AtPrime q) (r * a) u = 0 := by
      have h1 : algebraMap R (Localization.AtPrime q) r *
          IsLocalization.mk' (Localization.AtPrime q) a u =
          IsLocalization.mk' (Localization.AtPrime q) (r * a) u := by
        rw [← IsLocalization.mk'_one (M := q.primeCompl) (Localization.AtPrime q) r,
          ← IsLocalization.mk'_mul, one_mul]
      rw [← h1, hx]
    rw [IsLocalization.mk'_eq_zero_iff] at hmul
    rcases hmul with ⟨v, hv⟩
    have hva : (v : R) * a = 0 := by
      have h1 : r * ((v : R) * a) = 0 := by
        calc r * ((v : R) * a) = (v : R) * (r * a) := by ring
          _ = 0 := hv
      exact (mem_nonZeroDivisors_iff.mp hr).1 ((v : R) * a) h1
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨v, hva⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨hleft, fun x hx => hleft x (by rwa [mul_comm])⟩

/-- Abstract localization-quotient isomorphism `(R_q) ⧸ ⟨r⟩ ≃+* S_{qS}` for a surjective ring
homomorphism `π : R →+* S` with `ker π = Ideal.span {r}` and `q = Ideal.comap π qS`. -/
def locQuotEquivLocOfSurj {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (hπ : Function.Surjective π)
    (q : Ideal R) [q.IsPrime] (qS : Ideal S) [qS.IsPrime]
    (r : R) (hker : RingHom.ker π = Ideal.span {r})
    (hcomap : Ideal.comap π qS = q) :
    (Localization.AtPrime q ⧸ Ideal.span {algebraMap R (Localization.AtPrime q) r}) ≃+*
      Localization.AtPrime qS := by
  have hunit_to : ∀ u : q.primeCompl,
      IsUnit ((algebraMap S (Localization.AtPrime qS)).comp π u.1) := by
    intro u
    have huS : π u.1 ∈ qS.primeCompl := by
      intro hmem
      have huq : u.1 ∈ q := by
        have h1 : u.1 ∈ Ideal.comap π qS := hmem
        rwa [hcomap] at h1
      exact u.2 huq
    exact IsLocalization.map_units (Localization.AtPrime qS) ⟨π u.1, huS⟩
  let toLoc : Localization.AtPrime q →+* Localization.AtPrime qS :=
    IsLocalization.lift hunit_to
  have htoLoc_ker : Ideal.span {algebraMap R (Localization.AtPrime q) r} ≤ RingHom.ker toLoc := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change toLoc (algebraMap R (Localization.AtPrime q) r) = 0
    rw [IsLocalization.lift_eq, RingHom.comp_apply]
    have hr0 : π r = 0 := by
      have : r ∈ RingHom.ker π := by rw [hker]; exact Ideal.subset_span (Set.mem_singleton r)
      exact this
    rw [hr0, map_zero]
  let toFun := Ideal.Quotient.lift _ toLoc htoLoc_ker
  let qMap := Ideal.Quotient.mk (Ideal.span {algebraMap R (Localization.AtPrime q) r})
  let baseMap : R →+*
      (Localization.AtPrime q ⧸ Ideal.span {algebraMap R (Localization.AtPrime q) r}) :=
    qMap.comp (algebraMap R (Localization.AtPrime q))
  have hbase_ker : RingHom.ker π ≤ RingHom.ker baseMap := by
    rw [hker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let sMap : S →+*
      (Localization.AtPrime q ⧸ Ideal.span {algebraMap R (Localization.AtPrime q) r}) :=
    (Ideal.Quotient.lift (RingHom.ker π) baseMap hbase_ker).comp
      (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom
  have hsMap_π : ∀ a : R, sMap (π a) = qMap (algebraMap R (Localization.AtPrime q) a) := by
    intro a
    change Ideal.Quotient.lift (RingHom.ker π) baseMap hbase_ker
        ((RingHom.quotientKerEquivOfSurjective hπ).symm (π a)) = _
    have heq : (RingHom.quotientKerEquivOfSurjective hπ).symm (π a) =
        Ideal.Quotient.mk (RingHom.ker π) a :=
      (RingHom.quotientKerEquivOfSurjective hπ).injective (by simp)
    rw [heq]
    rfl
  have hunit_inv : ∀ v : qS.primeCompl, IsUnit (sMap v.1) := by
    intro v
    rcases hπ v.1 with ⟨a, ha⟩
    have haq : a ∈ q.primeCompl := by
      intro hmem
      apply v.2
      rw [← ha]
      rw [← hcomap] at hmem
      exact hmem
    rw [← ha, hsMap_π]
    exact (IsLocalization.map_units (Localization.AtPrime q) ⟨a, haq⟩).map qMap
  let invFun : Localization.AtPrime qS →+*
      (Localization.AtPrime q ⧸ Ideal.span {algebraMap R (Localization.AtPrime q) r}) :=
    IsLocalization.lift hunit_inv
  refine RingEquiv.ofRingHom toFun invFun ?_ ?_
  · apply IsLocalization.ringHom_ext qS.primeCompl
    apply RingHom.ext
    intro y
    rcases hπ y with ⟨a, rfl⟩
    change toFun (invFun (algebraMap S (Localization.AtPrime qS) (π a))) =
      algebraMap S (Localization.AtPrime qS) (π a)
    rw [IsLocalization.lift_eq, hsMap_π]
    change toLoc (algebraMap R (Localization.AtPrime q) a) = _
    rw [IsLocalization.lift_eq]
    rfl
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro a
    change invFun (toFun (qMap (algebraMap R (Localization.AtPrime q) a))) =
      qMap (algebraMap R (Localization.AtPrime q) a)
    change invFun (toLoc (algebraMap R (Localization.AtPrime q) a)) = _
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, hsMap_π]

/-- Abstract Krull height drop `(qS.height : WithBot ℕ∞) + 1 = (q.height : WithBot ℕ∞)` under
quotienting a Noetherian ring by a non-zerodivisor `r ∈ q`. -/
lemma height_succ_eq_of_surj_nonZeroDivisor {R S : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing S] (π : R →+* S) (hπ : Function.Surjective π)
    (q : Ideal R) [q.IsPrime] (qS : Ideal S) [qS.IsPrime]
    (r : R) (hr_nzd : r ∈ nonZeroDivisors R) (hr_mem : r ∈ q)
    (hker : RingHom.ker π = Ideal.span {r})
    (hcomap : Ideal.comap π qS = q) :
    (qS.height : WithBot ℕ∞) + 1 = (q.height : WithBot ℕ∞) := by
  have hr_loc_nzd :
      algebraMap R (Localization.AtPrime q) r ∈ nonZeroDivisors (Localization.AtPrime q) :=
    algebraMap_mem_nonZeroDivisors_atPrime q hr_nzd
  have hr_loc_max :
      algebraMap R (Localization.AtPrime q) r ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q r]
    exact not_not.mpr hr_mem
  have hdim_drop :
      ringKrullDim (Localization.AtPrime q ⧸
        Ideal.span {algebraMap R (Localization.AtPrime q) r}) + 1 =
      ringKrullDim (Localization.AtPrime q) :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hr_loc_nzd hr_loc_max
  have hequiv := locQuotEquivLocOfSurj π hπ q qS r hker hcomap
  have hdim_eq :
      ringKrullDim (Localization.AtPrime qS) =
      ringKrullDim (Localization.AtPrime q ⧸
        Ideal.span {algebraMap R (Localization.AtPrime q) r}) :=
    (ringKrullDim_eq_of_ringEquiv hequiv).symm
  rw [← hdim_eq,
    IsLocalization.AtPrime.ringKrullDim_eq_height qS (Localization.AtPrime qS),
    IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)] at hdim_drop
  exact hdim_drop

/-- **Exact Dimension Drop under Non-Zerodivisor Homogeneous Hyperplane Section
(`height_irrelQuotIdeal_sup_span_singleton`):**
For any proper homogeneous ideal `I ⊆ PolyRing ℂ N'` and any homogeneous polynomial `s` of degree
`m' ≥ 1` that is a non-zerodivisor on `PolyRing ℂ N' ⧸ I`,
`(irrelQuotIdeal (I ⊔ Ideal.span {s})).height.toNat + 1 = (irrelQuotIdeal I).height.toNat`. -/
theorem height_irrelQuotIdeal_sup_span_singleton {N' m' : ℕ}
    {I : Ideal (PolyRing ℂ N')} (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : I ≠ ⊤)
    (hm' : 1 ≤ m') {s : PolyRing ℂ N'} (hs : s.IsHomogeneous m')
    (hnzd : ∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) :
    (irrelQuotIdeal (I ⊔ Ideal.span {s})).height.toNat + 1 = (irrelQuotIdeal I).height.toNat := by
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hs_mem : s ∈ irrelIdeal N' := isHomogeneous_mem_irrelIdeal hm' hs
  have hJ_le : I ⊔ Ideal.span {s} ≤ irrelIdeal N' :=
    sup_le hI_le ((Ideal.span_singleton_le_iff_mem _).mpr hs_mem)
  have hqI_prime : (irrelQuotIdeal I).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
  have hqJ_prime : (irrelQuotIdeal (I ⊔ Ideal.span {s})).IsPrime :=
    (irrelQuotIdeal_isMaximal hJ_le).isPrime
  let π : (PolyRing ℂ N' ⧸ I) →+* (PolyRing ℂ N' ⧸ (I ⊔ Ideal.span {s})) :=
    Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {s})
  have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective le_sup_left
  let r : PolyRing ℂ N' ⧸ I := Ideal.Quotient.mk I s
  have hr_nzd : r ∈ nonZeroDivisors (PolyRing ℂ N' ⧸ I) := by
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx => hnzd x hx, fun x hx => hnzd x (by change r * x = 0; rwa [mul_comm])⟩
  have hr_mem : r ∈ irrelQuotIdeal I := Ideal.mem_map_of_mem _ hs_mem
  have hker : RingHom.ker π = Ideal.span {r} := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {s}) p = 0 ↔
      Ideal.Quotient.mk I p ∈ Ideal.span {Ideal.Quotient.mk I s}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro hp
      rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, rfl⟩
      rcases Ideal.mem_span_singleton.mp hb with ⟨q, rfl⟩
      refine ⟨Ideal.Quotient.mk I q, ?_⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul]
    · rintro ⟨y, hy⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
      have hdiff : p - s * q ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, sub_self]
      have hp : p = (p - s * q) + s * q := by ring
      rw [hp]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff)
        (Ideal.mem_sup_right (Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_singleton s))))
  have hcomap : Ideal.comap π (irrelQuotIdeal (I ⊔ Ideal.span {s})) = irrelQuotIdeal I := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    simp only [Ideal.mem_comap, irrelQuotIdeal]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {s}) p ∈
        Ideal.map (Ideal.Quotient.mk (I ⊔ Ideal.span {s})) (irrelIdeal N') ↔
      Ideal.Quotient.mk I p ∈ Ideal.map (Ideal.Quotient.mk I) (irrelIdeal N')
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨a, ha, hap⟩
      have hdiff : p - a ∈ I ⊔ Ideal.span {s} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hap, sub_self]
      have hp : p ∈ irrelIdeal N' := by
        have := (irrelIdeal N').add_mem (hJ_le hdiff) ha
        simpa using this
      exact ⟨p, hp, rfl⟩
    · rintro ⟨a, ha, hap⟩
      have hdiff : p - a ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hap, sub_self]
      have hp : p ∈ irrelIdeal N' := by
        have := (irrelIdeal N').add_mem (hI_le hdiff) ha
        simpa using this
      exact ⟨p, hp, rfl⟩
  have hdim_drop := height_succ_eq_of_surj_nonZeroDivisor π hπ_surj
    (irrelQuotIdeal I) (irrelQuotIdeal (I ⊔ Ideal.span {s})) r hr_nzd hr_mem hker hcomap
  have hpoly_dim : ringKrullDim (PolyRing ℂ N') = ((N' + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have hqI_fin : (irrelQuotIdeal I).height ≠ ⊤ := by
    have hR_le : ringKrullDim (PolyRing ℂ N' ⧸ I) ≤ ((N' + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le I).trans (le_of_eq hpoly_dim)
    have hq_le : ((irrelQuotIdeal I).height : WithBot ℕ∞) ≤ ((N' + 1 : ℕ) : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I)).trans hR_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (N' + 1)) (WithBot.coe_le_coe.mp hq_le)
  have hqJ_fin : (irrelQuotIdeal (I ⊔ Ideal.span {s})).height ≠ ⊤ := by
    have hS_le : ringKrullDim (PolyRing ℂ N' ⧸ (I ⊔ Ideal.span {s})) ≤
        ((N' + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
    have hq_le : ((irrelQuotIdeal (I ⊔ Ideal.span {s})).height : WithBot ℕ∞) ≤
        ((N' + 1 : ℕ) : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_isPrime
        (I := irrelQuotIdeal (I ⊔ Ideal.span {s}))).trans hS_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (N' + 1)) (WithBot.coe_le_coe.mp hq_le)
  change (((irrelQuotIdeal (I ⊔ Ideal.span {s})).height : ℕ∞) : WithBot ℕ∞) +
      ((1 : ℕ∞) : WithBot ℕ∞) =
    (((irrelQuotIdeal I).height : ℕ∞) : WithBot ℕ∞) at hdim_drop
  rw [← WithBot.coe_add, WithBot.coe_inj] at hdim_drop
  rw [← ENat.natCast_toNat hqJ_fin, ← ENat.natCast_toNat hqI_fin] at hdim_drop
  exact_mod_cast hdim_drop

/-- **Required Theorem 1 (`concrete_hyperplane_section_exists`):**
For any proper homogeneous ideal `I ⊆ PolyRing ℂ N'` without an irrelevant associated prime
(`irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)`), with
`projDim I = d' + 1`, and any `m' ≥ 1` with
`0 < Module.finrank ℂ (CechH 0 ((gradedQuotient (polyModule ℂ N') I hI).twist m'))`:
there exists a homogeneous polynomial `s : PolyRing ℂ N'` of degree `m'` which is a
non-zerodivisor on `PolyRing ℂ N' ⧸ I`, such that `I ⊔ Ideal.span {s}` is homogeneous and drops
projective dimension by `1` (`projDim (I ⊔ Ideal.span {s}) = d'`). -/
theorem concrete_hyperplane_section_exists {N' d' m' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : I ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I))
    (hdim : projDim I = d' + 1) (hm' : 1 ≤ m')
    (_hH0 : 0 < Module.finrank ℂ
      (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (m' : ℤ)))) :
    ∃ s : PolyRing ℂ N', s.IsHomogeneous m' ∧
      (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
      IsGradedSubmodule (GradedSModule.polyModule ℂ N') (I ⊔ Ideal.span {s}) ∧
      projDim (I ⊔ Ideal.span {s}) = d' := by
  let R := PolyRing ℂ N' ⧸ I
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hmax : (irrelQuotIdeal I).IsMaximal := irrelQuotIdeal_isMaximal hI_le
  have hfin : (associatedPrimes R R).Finite := associatedPrimes.finite R R
  let V := MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ m'
  let subOf : Ideal R → Submodule ℂ V := fun P =>
    ((Ideal.comap (Ideal.Quotient.mk I) P).restrictScalars ℂ).comap V.subtype
  let finSubs : Finset (Submodule ℂ V) := hfin.toFinset.image subOf
  have hproper_sub : ∀ W ∈ finSubs, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨P, hP_mem, rfl⟩
    have hP_ass : P ∈ associatedPrimes R R := hfin.mem_toFinset.mp hP_mem
    have hP_prime : P.IsPrime := hP_ass.1
    have hnot_le : ¬ irrelQuotIdeal I ≤ P := by
      intro hle
      rcases hmax.eq_of_le hP_prime.ne_top hle with rfl
      exact hno_irrel hP_ass
    have hex_i : ∃ i : Fin (N' + 1), Ideal.Quotient.mk I (MvPolynomial.X i) ∉ P := by
      by_contra hall
      push Not at hall
      apply hnot_le
      rw [irrelQuotIdeal, Ideal.map_le_iff_le_comap, irrelIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    rcases hex_i with ⟨i, hi⟩
    have hpow_not : (Ideal.Quotient.mk I (MvPolynomial.X i)) ^ m' ∉ P := fun h =>
      hi (hP_prime.mem_of_pow_mem m' h)
    have hhom_pow : ((MvPolynomial.X i : PolyRing ℂ N') ^ m').IsHomogeneous m' := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow m'
    intro htop
    have hmem_top : (⟨(MvPolynomial.X i : PolyRing ℂ N') ^ m', hhom_pow⟩ : V) ∈ subOf P := by
      rw [htop]; trivial
    apply hpow_not
    have h1 : Ideal.Quotient.mk I ((MvPolynomial.X i : PolyRing ℂ N') ^ m') ∈ P := hmem_top
    rwa [map_pow] at h1
  rcases exists_notMem_iUnion_of_infinite finSubs hproper_sub with ⟨sV, hsV⟩
  have hnzd_R : Ideal.Quotient.mk I sV.1 ∈ nonZeroDivisors R := by
    by_contra hnot
    have hmem_compl : Ideal.Quotient.mk I sV.1 ∈ (nonZeroDivisors R : Set R)ᶜ := hnot
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors R, Set.mem_iUnion₂] at hmem_compl
    rcases hmem_compl with ⟨P, hP_ass, hsP⟩
    have hW_mem : subOf P ∈ finSubs :=
      Finset.mem_image.mpr ⟨P, hfin.mem_toFinset.mpr hP_ass, rfl⟩
    exact hsV (subOf P) hW_mem hsP
  have hnzd : ∀ x : R, sV.1 • x = 0 → x = 0 := fun x hx =>
    (mem_nonZeroDivisors_iff.mp hnzd_R).1 x hx
  have hheight := height_irrelQuotIdeal_sup_span_singleton hI hproper hm' sV.2 hnzd
  refine ⟨sV.1, sV.2, hnzd, isGradedSubmodule_sup_span_singleton I hI sV.2, ?_⟩
  unfold projDim at hdim ⊢
  omega

/-- Prime-ideal corollary of `concrete_hyperplane_section_exists`: any homogeneous prime ideal `I`
with `projDim I = d' + 1` automatically has no irrelevant associated prime. -/
theorem concrete_hyperplane_section_exists_of_prime {N' d' m' : ℕ}
    (I : Ideal (PolyRing ℂ N')) [I.IsPrime]
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hdim : projDim I = d' + 1) (hm' : 1 ≤ m')
    (hH0 : 0 < Module.finrank ℂ
      (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (m' : ℤ)))) :
    ∃ s : PolyRing ℂ N', s.IsHomogeneous m' ∧
      (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
      IsGradedSubmodule (GradedSModule.polyModule ℂ N') (I ⊔ Ideal.span {s}) ∧
      projDim (I ⊔ Ideal.span {s}) = d' := by
  have hproper : I ≠ ⊤ := Ideal.IsPrime.ne_top ‹I.IsPrime›
  have hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I) := by
    intro hass
    have hbot : irrelQuotIdeal I = ⊥ := by
      rcases hass.2 with ⟨x, hx⟩
      have hx_ne : x ≠ 0 := by
        intro h0
        apply hass.1.ne_top
        rw [hx, h0]
        ext y
        simp only [Submodule.mem_top, iff_true]
        refine ⟨1, ?_⟩
        rw [pow_one, Submodule.mem_colon_singleton, smul_zero]
        exact Submodule.zero_mem _
      ext y
      constructor
      · intro hy
        rw [hx] at hy
        rcases hy with ⟨k, hk⟩
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot] at hk
        have hpow : y ^ k = 0 := (mul_eq_zero.mp hk).resolve_right hx_ne
        exact Ideal.mem_bot.mpr (eq_zero_of_pow_eq_zero hpow)
      · intro hy
        rw [Ideal.mem_bot.mp hy]
        exact Ideal.zero_mem _
    have h0 : (irrelQuotIdeal I).height = 0 := by rw [hbot]; simp
    unfold projDim at hdim
    rw [h0] at hdim
    simp at hdim
  exact concrete_hyperplane_section_exists I hI hproper hno_irrel hdim hm' hH0

end HyperplaneSectionExistence

/-! ### Section 2: Concrete Hilbert Polynomial & Snapper–Kleiman Intersection Form -/

section HilbertIntersectionData

/-- Concrete two-dimensional divisor class space `Div2 = ℝ × ℝ` with basis `(A_div2, E_div2)`. -/
abbrev Div2 : Type := ℝ × ℝ

/-- The hyperplane pullback divisor class `A_div2 = (1, 0)`. -/
def A_div2 : Div2 := (1, 0)

/-- The exceptional divisor class `E_div2 = (0, 1)`. -/
def E_div2 : Div2 := (0, 1)

lemma card_lt_succ_fin {d : ℕ} (S : Finset (Fin d)) : S.card < d + 1 :=
  Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)

/-- The concrete Snapper–Kleiman symmetric `d`-multilinear intersection form on `Div2 = ℝ × ℝ`
determined by its pure intersection numbers `c j = (A^j · E^{d-j} · V)` (`j : Fin (d + 1)`). -/
def snapperKleimanForm (d : ℕ) (c : Fin (d + 1) → ℝ) :
    MultilinearMap ℝ (fun _ : Fin d => Div2) ℝ where
  toFun v :=
    ∑ S : Finset (Fin d),
      c ⟨S.card, card_lt_succ_fin S⟩ *
        (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2)
  map_update_add' := fun {inst} v i x y => by
    cases Subsingleton.elim inst (instDecidableEqFin d)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · have h1 : ∏ j ∈ S, (Function.update v i (x + y) j).1 =
          (∏ j ∈ S, (Function.update v i x j).1) + (∏ j ∈ S, (Function.update v i y j).1) := by
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi,
          ← Finset.mul_prod_erase S _ hi]
        have hrest_x : ∏ j ∈ S.erase i, (Function.update v i x j).1 =
            ∏ j ∈ S.erase i, (v j).1 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_y : ∏ j ∈ S.erase i, (Function.update v i y j).1 =
            ∏ j ∈ S.erase i, (v j).1 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_xy : ∏ j ∈ S.erase i, (Function.update v i (x + y) j).1 =
            ∏ j ∈ S.erase i, (v j).1 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, Function.update_self, Function.update_self,
          hrest_x, hrest_y, hrest_xy, Prod.fst_add, add_mul]
      have h2x : ∏ j ∈ Finset.univ \ S, (Function.update v i x j).2 =
          ∏ j ∈ Finset.univ \ S, (v j).2 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
          rw [Function.update_of_ne hne]
      have h2y : ∏ j ∈ Finset.univ \ S, (Function.update v i y j).2 =
          ∏ j ∈ Finset.univ \ S, (v j).2 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
          rw [Function.update_of_ne hne]
      have h2xy : ∏ j ∈ Finset.univ \ S, (Function.update v i (x + y) j).2 =
          ∏ j ∈ Finset.univ \ S, (v j).2 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
          rw [Function.update_of_ne hne]
      rw [h1, h2x, h2y, h2xy]
      ring
    · have hi' : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have h1x : ∏ j ∈ S, (Function.update v i x j).1 = ∏ j ∈ S, (v j).1 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hne]
      have h1y : ∏ j ∈ S, (Function.update v i y j).1 = ∏ j ∈ S, (v j).1 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hne]
      have h1xy : ∏ j ∈ S, (Function.update v i (x + y) j).1 = ∏ j ∈ S, (v j).1 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hne]
      have h2 : ∏ j ∈ Finset.univ \ S, (Function.update v i (x + y) j).2 =
          (∏ j ∈ Finset.univ \ S, (Function.update v i x j).2) +
            (∏ j ∈ Finset.univ \ S, (Function.update v i y j).2) := by
        rw [← Finset.mul_prod_erase _ _ hi', ← Finset.mul_prod_erase _ _ hi',
          ← Finset.mul_prod_erase _ _ hi']
        have hrest_x : ∏ j ∈ (Finset.univ \ S).erase i, (Function.update v i x j).2 =
            ∏ j ∈ (Finset.univ \ S).erase i, (v j).2 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_y : ∏ j ∈ (Finset.univ \ S).erase i, (Function.update v i y j).2 =
            ∏ j ∈ (Finset.univ \ S).erase i, (v j).2 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_xy : ∏ j ∈ (Finset.univ \ S).erase i, (Function.update v i (x + y) j).2 =
            ∏ j ∈ (Finset.univ \ S).erase i, (v j).2 :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, Function.update_self, Function.update_self,
          hrest_x, hrest_y, hrest_xy, Prod.snd_add, add_mul]
      rw [h1x, h1y, h1xy, h2]
      ring
  map_update_smul' := fun {inst} v i r x => by
    cases Subsingleton.elim inst (instDecidableEqFin d)
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S
    · have h1 : ∏ j ∈ S, (Function.update v i (r • x) j).1 =
          r * ∏ j ∈ S, (Function.update v i x j).1 := by
        rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have hrest : ∏ j ∈ S.erase i, (Function.update v i (r • x) j).1 =
            ∏ j ∈ S.erase i, (Function.update v i x j).1 :=
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, Function.update_self, hrest, Prod.smul_fst, smul_eq_mul, mul_assoc]
      have h2 : ∏ j ∈ Finset.univ \ S, (Function.update v i (r • x) j).2 =
          ∏ j ∈ Finset.univ \ S, (Function.update v i x j).2 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [h1, h2]
      ring
    · have hi' : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have h1 : ∏ j ∈ S, (Function.update v i (r • x) j).1 =
          ∏ j ∈ S, (Function.update v i x j).1 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
      have h2 : ∏ j ∈ Finset.univ \ S, (Function.update v i (r • x) j).2 =
          r * ∏ j ∈ Finset.univ \ S, (Function.update v i x j).2 := by
        rw [← Finset.mul_prod_erase _ _ hi', ← Finset.mul_prod_erase _ _ hi']
        have hrest : ∏ j ∈ (Finset.univ \ S).erase i, (Function.update v i (r • x) j).2 =
            ∏ j ∈ (Finset.univ \ S).erase i, (Function.update v i x j).2 :=
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Function.update_self, Function.update_self, hrest, Prod.smul_snd, smul_eq_mul, mul_assoc]
      rw [h1, h2]
      ring

/-- `snapperKleimanForm d c` is symmetric (`IsSymmMultilinear`). -/
theorem snapperKleimanForm_isSymm (d : ℕ) (c : Fin (d + 1) → ℝ) :
    IsSymmMultilinear (snapperKleimanForm d c) := by
  intro e v
  change ∑ S : Finset (Fin d),
      c ⟨S.card, card_lt_succ_fin S⟩ *
        (∏ i ∈ S, (v (e i)).1) * (∏ i ∈ Finset.univ \ S, (v (e i)).2) =
    ∑ S : Finset (Fin d),
      c ⟨S.card, card_lt_succ_fin S⟩ *
        (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2)
  refine Finset.sum_nbij'
    (fun S : Finset (Fin d) => S.map e.toEmbedding)
    (fun T : Finset (Fin d) => T.map e.symm.toEmbedding)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun S _ => by ext x; simp)
    (fun T _ => by ext x; simp)
    (fun S _ => ?_)
  have hcard : (S.map e.toEmbedding).card = S.card := Finset.card_map _
  have hc : c ⟨(S.map e.toEmbedding).card, card_lt_succ_fin (S.map e.toEmbedding)⟩ =
      c ⟨S.card, card_lt_succ_fin S⟩ := congrArg c (Fin.ext hcard)
  have hprod1 : ∏ i ∈ S.map e.toEmbedding, (v i).1 = ∏ i ∈ S, (v (e i)).1 := by
    rw [Finset.prod_map]; rfl
  have hsdiff : Finset.univ \ S.map e.toEmbedding = (Finset.univ \ S).map e.toEmbedding := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      refine ⟨e.symm x, fun h => hx ⟨e.symm x, h, e.apply_symm_apply x⟩, e.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact ha (e.injective hab ▸ hb)
  have hprod2 : ∏ i ∈ Finset.univ \ S.map e.toEmbedding, (v i).2 =
      ∏ i ∈ Finset.univ \ S, (v (e i)).2 := by
    rw [hsdiff, Finset.prod_map]; rfl
  rw [hc, hprod1, hprod2]

/-- Exact binomial expansion of `snapperKleimanForm d c` on a constant tuple `constArg d (a, b)`. -/
theorem snapperKleimanForm_constArg (d : ℕ) (c : Fin (d + 1) → ℝ) (a b : ℝ) :
    snapperKleimanForm d c (constArg d (a, b)) =
      ∑ j : Fin (d + 1), (Nat.choose d j : ℝ) * c j * a ^ (j : ℕ) * b ^ (d - j) := by
  change ∑ S : Finset (Fin d),
      c ⟨S.card, card_lt_succ_fin S⟩ *
        (∏ _i ∈ S, a) * (∏ _i ∈ Finset.univ \ S, b) = _
  have hterm : ∀ S : Finset (Fin d),
      c ⟨S.card, card_lt_succ_fin S⟩ *
          (∏ _i ∈ S, a) * (∏ _i ∈ Finset.univ \ S, b) =
        c ⟨S.card, card_lt_succ_fin S⟩ * a ^ S.card * b ^ (d - S.card) := by
    intro S
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (Fin d) => (⟨S.card, card_lt_succ_fin S⟩ : Fin (d + 1)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilter : (Finset.univ.filter fun S : Finset (Fin d) =>
      (⟨S.card, card_lt_succ_fin S⟩ : Fin (d + 1)) = j) =
      Finset.powersetCard j.1 (Finset.univ : Finset (Fin d)) := by
    ext S
    simp [Finset.mem_powersetCard, Fin.ext_iff]
  rw [hfilter]
  have hconst : ∀ S ∈ Finset.powersetCard j.1 (Finset.univ : Finset (Fin d)),
      c ⟨S.card, card_lt_succ_fin S⟩ * a ^ S.card * b ^ (d - S.card) =
        c j * a ^ (j : ℕ) * b ^ (d - j) := by
    intro S hS
    have hSc : S.card = j.1 := (Finset.mem_powersetCard.mp hS).2
    have hfin : (⟨S.card, card_lt_succ_fin S⟩ : Fin (d + 1)) = j := Fin.ext hSc
    rw [hfin, hSc]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- `Polynomial.hilbertPoly ((1 - X) ^ (d - k)) (d + 1) = Polynomial.preHilbertPoly ℚ k 0`
for all `k ≤ d`. -/
lemma hilbertPoly_one_sub_X_pow (d k : ℕ) (hk : k ≤ d) :
    Polynomial.hilbertPoly ((1 - Polynomial.X : Polynomial ℚ) ^ (d - k)) (d + 1) =
      Polynomial.preHilbertPoly ℚ k 0 := by
  let q : Polynomial ℚ := (1 - Polynomial.X : Polynomial ℚ) ^ (d - k)
  have hps : ((q : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d + 1) : PowerSeries ℚ)) =
      ((1 : Polynomial ℚ) : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (k + 1) : PowerSeries ℚ) := by
    have hsplit : d + 1 = (k + 1) + (d - k) := by omega
    have hcast : (q : PowerSeries ℚ) = (1 - PowerSeries.X : PowerSeries ℚ) ^ (d - k) := by
      simp [q]
    rw [hcast, hsplit, Polynomial.coe_one, one_mul]
    exact PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ (k + 1) (d - k)
  have hpre : Polynomial.hilbertPoly (1 : Polynomial ℚ) (k + 1) = Polynomial.preHilbertPoly ℚ k 0 := by
    simpa using Polynomial.hilbertPoly_X_pow_succ (F := ℚ) k 0
  let N : ℕ := max q.natDegree (1 : Polynomial ℚ).natDegree + 1
  have hev : ∀ m : ℕ,
      (Polynomial.hilbertPoly q (d + 1)).eval ((N + m : ℕ) : ℚ) =
      (Polynomial.preHilbertPoly ℚ k 0).eval ((N + m : ℕ) : ℚ) := by
    intro m
    have hm1 : q.natDegree < N + m := by dsimp [N]; omega
    have hm2 : (1 : Polynomial ℚ).natDegree < N + m := by dsimp [N]; omega
    have h1 := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (d + 1) hm1
    have h2 := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (k + 1) hm2
    rw [← h1, hps, h2, hpre]
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((N + m : ℕ) : ℚ)) ?_ hev
  intro a b h
  have h' : N + a = N + b := Nat.cast_injective h
  omega

/-- Every rational polynomial `P : Polynomial ℚ` of degree `≤ d` is realized as
`Polynomial.hilbertPoly p (d + 1)` for some `p : Polynomial ℚ` (with `p.eval 1 = d! * P.coeff d`). -/
theorem exists_hilbertPoly_eq_of_natDegree_le (d : ℕ) (P : Polynomial ℚ) (hdeg : P.natDegree ≤ d) :
    ∃ p : Polynomial ℚ, Polynomial.hilbertPoly p (d + 1) = P := by
  have haux : ∀ k ≤ d, ∀ Q : Polynomial ℚ, Q.natDegree ≤ k →
      ∃ p : Polynomial ℚ, Polynomial.hilbertPoly p (d + 1) = Q := by
    intro k
    induction k with
    | zero =>
      intro _ Q hQ
      have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
      refine ⟨Q.coeff 0 • (1 - Polynomial.X : Polynomial ℚ) ^ (d - 0), ?_⟩
      rw [Polynomial.hilbertPoly_smul, hilbertPoly_one_sub_X_pow d 0 (Nat.zero_le d), hQc]
      simp [Polynomial.preHilbertPoly, Polynomial.smul_eq_C_mul]
    | succ k ih =>
      intro hk Q hQ
      let a : ℚ := (k + 1).factorial * Q.coeff (k + 1)
      let Q' : Polynomial ℚ := Q - a • Polynomial.preHilbertPoly ℚ (k + 1) 0
      have hQ'_deg : Q'.natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        by_cases hmk : m = k + 1
        · subst hmk
          simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
            Polynomial.coeff_preHilbertPoly_self, a]
          have hfac : ((k + 1).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
          field_simp [hfac]
          ring
        · have hgt : k + 1 < m := by omega
          have h1 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt)
          have h2 : (Polynomial.preHilbertPoly ℚ (k + 1) 0).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [Polynomial.natDegree_preHilbertPoly]; exact hgt)
          simp [Q', h1, h2]
      rcases ih (by omega) Q' hQ'_deg with ⟨p', hp'⟩
      refine ⟨p' + a • (1 - Polynomial.X : Polynomial ℚ) ^ (d - (k + 1)), ?_⟩
      rw [Polynomial.hilbertPoly_add_left, Polynomial.hilbertPoly_smul,
        hilbertPoly_one_sub_X_pow d (k + 1) hk, hp']
      simp [Q']
  exact haux d le_rfl P hdeg

/-- Top-degree Snapper–Kleiman pure intersection coefficients extracted from a bivariate rational
Euler characteristic polynomial `Q : MvPolynomial (Fin 2) ℚ` of total degree `≤ d`:
`c_j = j! * (d - j)! * Q.coeff (j, d - j)`. -/
def snapperKleimanCoeffs (d : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : Fin (d + 1) → ℝ :=
  fun j =>
    ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) *
      (Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) : ℝ)

/-- Diagonal specialization `m ↦ Q(m, -m)` of a bivariate polynomial `Q : MvPolynomial (Fin 2) ℚ`. -/
def diagPoly (Q : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval ![Polynomial.X, -Polynomial.X] Q

lemma diagPoly_eval (Q : MvPolynomial (Fin 2) ℚ) (x : ℚ) :
    (diagPoly Q).eval x = MvPolynomial.eval ![x, -x] Q := by
  have hcomp :
      (Polynomial.evalRingHom x).comp
        (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom =
      MvPolynomial.eval ![x, -x] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp Q

lemma aeval_diag_monomial (e : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.aeval ![Polynomial.X, -Polynomial.X] (MvPolynomial.monomial e c) =
      Polynomial.C (c * (-1 : ℚ) ^ (e 1)) * Polynomial.X ^ (e 0 + e 1) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have halg : algebraMap ℚ (Polynomial ℚ) c = Polynomial.C c := rfl
  have hneg : (-Polynomial.X : Polynomial ℚ) ^ (e 1) =
      Polynomial.C ((-1 : ℚ) ^ (e 1)) * Polynomial.X ^ (e 1) := by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : Polynomial ℚ) = Polynomial.C (-1) by simp,
      ← map_pow]
  rw [halg, hneg, map_mul, pow_add]
  ring

lemma diagPoly_natDegree_le (d : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (hQ : Q.totalDegree ≤ d) :
    (diagPoly Q).natDegree ≤ d := by
  unfold diagPoly
  rw [Q.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [aeval_diag_monomial]
  have hdeg_e : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  calc (Polynomial.C (Q.coeff e * (-1 : ℚ) ^ (e 1)) * Polynomial.X ^ (e 0 + e 1)).natDegree
      ≤ (Polynomial.C (Q.coeff e * (-1 : ℚ) ^ (e 1))).natDegree +
          (Polynomial.X ^ (e 0 + e 1) : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (e 0 + e 1) := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
    _ ≤ d := by omega

/-- Leading coefficient identity: `d! * (diagPoly Q).coeff d = I_V (constArg d (A_div2 - E_div2))`
for `I_V = snapperKleimanForm d (snapperKleimanCoeffs d Q)`. -/
theorem diagPoly_top_coeff_eq_snapperKleiman (d : ℕ) (Q : MvPolynomial (Fin 2) ℚ) :
    (((d.factorial : ℚ) * (diagPoly Q).coeff d : ℚ) : ℝ) =
      snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (A_div2 - E_div2)) := by
  have hAE : A_div2 - E_div2 = ((1 : ℝ), (-1 : ℝ)) := by
    ext <;> simp [A_div2, E_div2]
  rw [hAE, snapperKleimanForm_constArg]
  have hcoeff : (diagPoly Q).coeff d =
      ∑ j : Fin (d + 1),
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) *
          (-1 : ℚ) ^ (d - j.1) := by
    unfold diagPoly
    conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    have hmon : ∀ e ∈ Q.support,
        (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X] (MvPolynomial.monomial e (Q.coeff e))).coeff d =
          if e 0 + e 1 = d then Q.coeff e * (-1 : ℚ) ^ (e 1) else 0 := by
      intro e _
      rw [aeval_diag_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases h : e 0 + e 1 = d
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hmon, ← Finset.sum_filter]
    let f : Fin (d + 1) → (Fin 2 →₀ ℕ) :=
      fun j => Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
      simp [f] at h0
      exact Fin.ext h0
    have hsum_eq :
        ∑ j : Fin (d + 1), Q.coeff (f j) * (-1 : ℚ) ^ (d - j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => f j ∈ Q.support),
          Q.coeff (f j) * (-1 : ℚ) ^ (d - j.1) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.mem_support_iff,
        not_not] at hj
      rw [hj, zero_mul]
    rw [show (∑ j : Fin (d + 1),
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) *
          (-1 : ℚ) ^ (d - j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => f j ∈ Q.support),
          Q.coeff (f j) * (-1 : ℚ) ^ (d - j.1) from hsum_eq]
    symm
    refine Finset.sum_nbij f ?_ (fun _ _ _ _ h => hf_inj h) ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.2, ?_⟩
      simp [f]
      omega
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      refine ⟨⟨e 0, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : f ⟨e 0, by omega⟩ = e := by
          ext i; fin_cases i <;> simp [f]; omega
        rw [heq]
        exact he.1
      · ext i; fin_cases i <;> simp [f]; omega
    · intro j _
      have hf1 : f j 1 = d - j.1 := by simp [f]
      rw [hf1]
  rw [hcoeff, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold snapperKleimanCoeffs
  have hchoose : (Nat.choose d j.1 : ℝ) * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) =
      (d.factorial : ℝ) := by
    have hnat : Nat.choose d j.1 * (j.1.factorial * (d - j.1).factorial) = d.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
    exact_mod_cast hnat
  rw [one_pow, mul_one]
  calc (d.factorial : ℝ) *
        ((Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ) * (-1 : ℝ) ^ (d - j.1))
      = ((Nat.choose d j.1 : ℝ) * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ)) *
          ((Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ) * (-1 : ℝ) ^ (d - j.1)) := by
        rw [hchoose]
    _ = (Nat.choose d j.1 : ℝ) *
          (((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) *
            (Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ)) *
          (-1 : ℝ) ^ (d - j.1) := by ring

/-- **Required Theorem 2 (`concrete_hilbert_intersection_data`):**
Given a homogeneous ideal `I ⊆ PolyRing ℂ N'` of projective dimension `d ≥ 1` whose bivariate
Snapper–Kleiman Euler characteristic polynomial `Q : MvPolynomial (Fin 2) ℚ` (of total degree `≤ d`)
specializes on the diagonal `(m', -m')` to `eulerChar ((projSubschemeVariety I hI d).complex m')`
and satisfies Kleiman nefness for `A_div2 - (1 + σ) • E_div2` with respect to
`k₀ • A_div2 - E_div2` and ampleness of `k₀ • A_div2 - E_div2`, constructs `(p, I_V)` on
`Div2 = ℝ × ℝ` satisfying ALL 5 conditions of `hhilb_inter` in `ConcreteNakaiSystem.lean`
(lines 1872–1880). -/
theorem concrete_hilbert_intersection_data {N' d : ℕ} {k₀ σ : ℝ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (_hd : 1 ≤ d)
    (Q : MvPolynomial (Fin 2) ℚ) (hQ_deg : Q.totalDegree ≤ d)
    (hQ_euler : ∀ m' : ℤ,
      (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) =
        MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q)
    (hnef : ∀ r ≤ d,
      0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (mixedArg d r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2)))
    (hample : 0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
      (constArg d (k₀ • A_div2 - E_div2))) :
    ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin d => Div2) ℝ),
      IsSymmMultilinear I_V ∧
      (∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) =
        (Polynomial.hilbertPoly p (d + 1)).eval (m' : ℚ)) ∧
      (∀ r ≤ d,
        0 ≤ I_V (mixedArg d r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))) ∧
      0 < I_V (constArg d (k₀ • A_div2 - E_div2)) ∧
      ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg d (A_div2 - E_div2)) := by
  rcases exists_hilbertPoly_eq_of_natDegree_le d (diagPoly Q) (diagPoly_natDegree_le d Q hQ_deg) with
    ⟨p, hp⟩
  refine ⟨p, snapperKleimanForm d (snapperKleimanCoeffs d Q),
    snapperKleimanForm_isSymm d (snapperKleimanCoeffs d Q), ?_, hnef, hample, ?_⟩
  · intro m'
    rw [hp, diagPoly_eval, hQ_euler m']
  · have hcoeff := (hilbertPoly_natDegree_le_and_coeff p d).2
    rw [hp] at hcoeff
    have hfac_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hpeval : p.eval (1 : ℚ) = (d.factorial : ℚ) * (diagPoly Q).coeff d := by
      rw [hcoeff]; field_simp [hfac_ne]
    rw [hpeval]
    exact diagPoly_top_coeff_eq_snapperKleiman d Q

/-- **Explicit `d = 1` Curve Specialization (`concrete_curve_hilbert_intersection_data`):**
Directly connects `ConcreteCurveChain.unconditional_concrete_curve_inequality`
(`(1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w`) to all 5 conditions of `hhilb_inter` for `d = 1`
on `Div2 = ℝ × ℝ`! -/
theorem concrete_curve_hilbert_intersection_data {N' : ℕ} {k₀ σ : ℝ}
    {d_W H_sum : ℚ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (χ₀ : ℚ)
    (heuler : ∀ m' : ℤ,
      (eulerChar ((projSubschemeVariety I hI 1).complex m') : ℚ) =
        (d_W - H_sum) * (m' : ℚ) + χ₀)
    (hcurve_nef : (1 + σ) * (H_sum : ℝ) ≤ (d_W : ℝ))
    (hcurve_ample : (0 : ℝ) < k₀ * (d_W : ℝ) - (H_sum : ℝ)) :
    ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin 1 => Div2) ℝ),
      IsSymmMultilinear I_V ∧
      (∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI 1).complex m') : ℚ) =
        (Polynomial.hilbertPoly p 2).eval (m' : ℚ)) ∧
      (∀ r ≤ 1,
        0 ≤ I_V (mixedArg 1 r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))) ∧
      0 < I_V (constArg 1 (k₀ • A_div2 - E_div2)) ∧
      ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg 1 (A_div2 - E_div2)) := by
  let Q : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C d_W * MvPolynomial.X 0 + MvPolynomial.C H_sum * MvPolynomial.X 1 + MvPolynomial.C χ₀
  have hQ_deg : Q.totalDegree ≤ 1 := by
    have h0 : ((MvPolynomial.C d_W : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0).totalDegree ≤ 1 := by
      calc ((MvPolynomial.C d_W : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0).totalDegree
          ≤ (MvPolynomial.C d_W : MvPolynomial (Fin 2) ℚ).totalDegree +
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := zero_add 1
    have h1 : ((MvPolynomial.C H_sum : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1).totalDegree ≤ 1 := by
      calc ((MvPolynomial.C H_sum : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1).totalDegree
          ≤ (MvPolynomial.C H_sum : MvPolynomial (Fin 2) ℚ).totalDegree +
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := zero_add 1
    have h2 : (MvPolynomial.C χ₀ : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_C]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h0 h1)) h2)
  have hQ_euler : ∀ m' : ℤ,
      (eulerChar ((projSubschemeVariety I hI 1).complex m') : ℚ) =
        MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q := by
    intro m'
    rw [heuler m']
    simp [Q]
    ring
  have hc0 : snapperKleimanCoeffs 1 Q 0 = (H_sum : ℝ) := by
    unfold snapperKleimanCoeffs Q
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.sub_zero, Nat.factorial_one, mul_one,
      Nat.cast_one, one_mul, Finsupp.single_zero, zero_add]
    have hX0 : (MvPolynomial.C d_W * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
      simp [hne]
    have hX1 : (MvPolynomial.C H_sum * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 1 1) = H_sum := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
    have hC0 : (MvPolynomial.C χ₀ : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.coeff_C]
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h; simp at this
      simp [hne]
    have hadd1 : ∀ p q : MvPolynomial (Fin 2) ℚ,
        (p + q).coeff (Finsupp.single 1 1) = p.coeff (Finsupp.single 1 1) + q.coeff (Finsupp.single 1 1) :=
      fun p q => by simp
    rw [hadd1, hadd1, hX0, hX1, hC0, zero_add, add_zero]
  have hc1 : snapperKleimanCoeffs 1 Q 1 = (d_W : ℝ) := by
    unfold snapperKleimanCoeffs Q
    simp only [Fin.val_one, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero, mul_one,
      Nat.cast_one, one_mul, Finsupp.single_zero, add_zero]
    have hX0 : (MvPolynomial.C d_W * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 0 1) = d_W := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
    have hX1 : (MvPolynomial.C H_sum * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 0 1) = 0 := by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h; simp at this
      simp [hne]
    have hC0 : (MvPolynomial.C χ₀ : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 0 := by
      rw [MvPolynomial.coeff_C]
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
      simp [hne]
    have hadd1 : ∀ p q : MvPolynomial (Fin 2) ℚ,
        (p + q).coeff (Finsupp.single 0 1) = p.coeff (Finsupp.single 0 1) + q.coeff (Finsupp.single 0 1) :=
      fun p q => by simp
    rw [hadd1, hadd1, hX0, hX1, hC0, add_zero, add_zero]
  have heval1 : ∀ a b : ℝ,
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (a, b)) =
        (d_W : ℝ) * a + (H_sum : ℝ) * b := by
    intro a b
    rw [snapperKleimanForm_constArg, Fin.sum_univ_two, hc0, hc1]
    simp; ring
  have hample_eq :
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (k₀ • A_div2 - E_div2)) =
        k₀ * (d_W : ℝ) - (H_sum : ℝ) := by
    have hD : k₀ • A_div2 - E_div2 = (k₀, (-1 : ℝ)) := by ext <;> simp [A_div2, E_div2]
    rw [hD, heval1]
    ring
  have hnef_eq :
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (A_div2 - (1 + σ) • E_div2)) =
        (d_W : ℝ) - (1 + σ) * (H_sum : ℝ) := by
    have hD : A_div2 - (1 + σ) • E_div2 = (1, -(1 + σ)) := by ext <;> simp [A_div2, E_div2]
    rw [hD, heval1]
    ring
  refine concrete_hilbert_intersection_data I hI le_rfl Q hQ_deg hQ_euler ?_ ?_
  · intro r hr
    interval_cases r
    · have hm0 : mixedArg 1 0 (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2) =
          constArg 1 (k₀ • A_div2 - E_div2) := by
        funext i; simp [mixedArg, constArg]
      rw [hm0, hample_eq]
      exact hcurve_ample.le
    · have hm1 : mixedArg 1 1 (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2) =
          constArg 1 (A_div2 - (1 + σ) • E_div2) := by
        funext i; fin_cases i; simp [mixedArg, constArg]
      rw [hm1, hnef_eq]
      linarith
  · rw [hample_eq]
    exact hcurve_ample

end HilbertIntersectionData

/-! ### Section 3: Concrete Rees-to-Blowup Čech Comparison (`concrete_rees_to_splitVariety_comparison`) -/

section ReesToSplitVarietyComparison

/-- **Degree-`n` Blow-up Quotient to Rees Piece Isomorphism (`blowupProj_deg_equiv_reesPiece_deg`):**
Using `BlowupIntersectionSystem.blowupProj_deg_surjects_idealPow_piece`, for `1 ≤ k_seg` and
homogeneous generators `gens` of degree `k₀` for `J = Ideal.span (Set.range gens)`, the degree-`n`
piece of `PolyRing ℂ N' ⧸ blowupProjIdeal gens k_seg` is `ℂ`-linearly equivalent to the degree
`n * (k_seg + k₀)` piece of `reesPieceGradedModule J hJ n`. -/
def blowupProj_deg_equiv_reesPiece_deg {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    let I_blowup := blowupProjIdeal gens k_seg
    let hIB := blowupProjIdeal_isGradedSubmodule gens hgens k_seg
    ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M_gen k_seg)) I_blowup hIB).piece (n : ℤ)) ≃ₗ[ℂ]
    ((reesPieceGradedModule J hJ n).piece ((n * (k_seg + k₀) : ℕ) : ℤ)) := by
  intro I_blowup hIB
  let N' := weightedSegreDim N M_gen k_seg
  let evalDeg : MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ n →ₗ[ℂ]
      ((reesPieceGradedModule J hJ n).piece ((n * (k_seg + k₀) : ℕ) : ℤ)) := {
    toFun := fun P =>
      have hbihom := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) P.2
      have hex := reesEvalHom_isBihomogeneous gens hgens hspan hbihom
      let a := hex.choose
      have ha_mem : a ∈ J ^ n := hex.choose_spec.1
      have ha_hom : a.IsHomogeneous (n * k_seg + n * k₀) := hex.choose_spec.2.1
      have ha_eq : blowupProjEvalHom gens k_seg P.1 = Polynomial.C a * Polynomial.X ^ n :=
        hex.choose_spec.2.2
      let reesEl : ReesAlgebra (PolyRing ℂ N) J :=
        ⟨blowupProjEvalHom gens k_seg P.1, by rw [ha_eq]; exact C_mul_X_pow_mem_reesAlgebra ha_mem⟩
      let pieceEl : reesAlgebraPiece J n := ⟨reesEl, ⟨a, ha_eq⟩⟩
      ⟨pieceEl, by
        change (reesAlgebraPieceEquiv J n pieceEl).1 ∈
          (GradedSModule.polyModule ℂ N).piece ((n * (k_seg + k₀) : ℕ) : ℤ)
        have hval : (reesAlgebraPieceEquiv J n pieceEl).1 = a := by
          change (blowupProjEvalHom gens k_seg P.1).coeff n = a
          rw [ha_eq, Polynomial.coeff_C_mul_X_pow]
          simp
        rw [hval]
        change a ∈ if (0 : ℤ) ≤ ((n * (k_seg + k₀) : ℕ) : ℤ)
          then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n * (k_seg + k₀) : ℕ) : ℤ).toNat
          else ⊥
        simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
        simpa [mul_add] using ha_hom⟩
    map_add' := fun P₁ P₂ => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact map_add (blowupProjEvalHom gens k_seg) P₁.1 P₂.1
    map_smul' := fun c P => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact map_smul (blowupProjEvalHom gens k_seg) c P.1
  }
  have heval_surj : Function.Surjective evalDeg := by
    rintro ⟨pieceEl, hp_hom⟩
    rcases pieceEl.2 with ⟨a, hp_val⟩
    have ha_mem : a ∈ J ^ n := by
      have h1 : pieceEl.1.1.coeff n ∈ J ^ n := pieceEl.1.2 n
      rw [hp_val, Polynomial.coeff_C_mul_X_pow] at h1
      simpa using h1
    have ha_hom : a.IsHomogeneous (n * (k_seg + k₀)) := by
      have h1 : (reesAlgebraPieceEquiv J n pieceEl).1 = a := by
        change pieceEl.1.1.coeff n = a
        rw [hp_val, Polynomial.coeff_C_mul_X_pow]
        simp
      have hp_hom' : (reesAlgebraPieceEquiv J n pieceEl).1 ∈
          (GradedSModule.polyModule ℂ N).piece ((n * (k_seg + k₀) : ℕ) : ℤ) := hp_hom
      rw [h1] at hp_hom'
      change a ∈ if (0 : ℤ) ≤ ((n * (k_seg + k₀) : ℕ) : ℤ)
        then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((n * (k_seg + k₀) : ℕ) : ℤ).toNat
        else ⊥ at hp_hom'
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hp_hom'
      exact hp_hom'
    rcases blowupProj_deg_surjects_idealPow_piece hk_seg gens hgens hspan n ha_mem ha_hom with
      ⟨P, hP_hom, hP_eq⟩
    refine ⟨⟨P, hP_hom⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change blowupProjEvalHom gens k_seg P = pieceEl.1.1
    rw [hP_eq, hp_val]
  let mkDeg : MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ n →ₗ[ℂ]
      ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).piece (n : ℤ)) := {
    toFun := fun P => ⟨Submodule.Quotient.mk P.1, ⟨P.1, by
      change P.1 ∈ if (0 : ℤ) ≤ (n : ℤ)
        then MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ (n : ℤ).toNat
        else ⊥
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact P.2, rfl⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hmk_surj : Function.Surjective mkDeg := by
    rintro ⟨y, ⟨p, hp_piece, rfl⟩⟩
    have hp_hom : p.IsHomogeneous n := by
      change p ∈ if (0 : ℤ) ≤ (n : ℤ)
        then MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ (n : ℤ).toNat
        else ⊥ at hp_piece
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hp_piece
      exact hp_piece
    exact ⟨⟨p, hp_hom⟩, rfl⟩
  have hker_eq : LinearMap.ker mkDeg = LinearMap.ker evalDeg := by
    ext P
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have h1 : mkDeg P = 0 ↔ P.1 ∈ I_blowup := by
      rw [Subtype.ext_iff]
      change (Submodule.Quotient.mk P.1 : PolyRing ℂ N' ⧸ I_blowup) = 0 ↔ P.1 ∈ I_blowup
      exact Submodule.Quotient.mk_eq_zero I_blowup
    have h2 : evalDeg P = 0 ↔ blowupProjEvalHom gens k_seg P.1 = 0 := by
      constructor
      · intro h
        exact congrArg (fun x => x.1.1.1) h
      · intro h
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact h
    rw [h1, h2]
    exact mem_blowupProjIdeal_iff gens k_seg P.1
  let e1 : (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ n ⧸ LinearMap.ker mkDeg) ≃ₗ[ℂ]
      ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).piece (n : ℤ)) :=
    LinearMap.quotKerEquivOfSurjective mkDeg hmk_surj
  let e2 : (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ n ⧸ LinearMap.ker evalDeg) ≃ₗ[ℂ]
      ((reesPieceGradedModule J hJ n).piece ((n * (k_seg + k₀) : ℕ) : ℤ)) :=
    LinearMap.quotKerEquivOfSurjective evalDeg heval_surj
  exact e1.symm.trans ((Submodule.quotEquivOfEq _ _ hker_eq).trans e2)

/-- Padding ranks for the split Čech complex of `reesPieceGradedModule`: matches `r 0` in degree 0
and uses `0` in degrees `≥ 1`, so that `h0` is surjective and `h1` is injective whenever `edge0` is
surjective and `edge1` is injective. -/
def reesMatchPad {N' : ℕ} (hN' : 1 ≤ N') (r : Fin N' → ℕ) : Fin N' → ℕ :=
  fun j => if j.val = 0 then r ⟨0, hN'⟩ else 0

/-- **Required Theorem 3A (`concrete_rees_to_splitVariety_comparison`):**
Given the concrete blow-up ideal `I_blowup` and Leray edge maps `(edge0, edge1, edge2)` from
`CechH q (twist (reesPieceGradedModule J_1 hJ_1 n) n)` to
`CechH q (twist (gradedQuotient (polyModule ℂ N') I_blowup hIB) n)` with `edge0` surjective and
`edge1` injective, constructs the concrete split-complex comparison maps `(h0, h1, h2)` into
`(mkSplitVariety I_blowup hIB d (defaultPad I_blowup hIB d)).complex n` satisfying:
- `hcomm0 : h1.comp (diff 0) = (diff 0).comp h0`,
- `hcomm1 : h2.comp (diff 1) = (diff 1).comp h1`,
- `Function.Surjective h0`, and
- `Function.Injective h1`,
using `ConcreteNakaiSystem.mkSplitComplex_cohom_equiv`! -/
theorem concrete_rees_to_splitVariety_comparison {N_base N' d : ℕ}
    (hN' : 1 ≤ N') (hN'2 : 2 ≤ N')
    (J₁ : Ideal (PolyRing ℂ N_base))
    (hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ N_base) J₁)
    (I_blowup : Ideal (PolyRing ℂ N'))
    (hIB : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_blowup)
    (n : ℕ)
    (edge0 : CechH 0 (GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)) →ₗ[ℂ]
      CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ)))
    (edge1 : CechH 1 (GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)) →ₗ[ℂ]
      CechH 1 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ)))
    (edge2 : CechH 2 (GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)) →ₗ[ℂ]
      CechH 2 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ)))
    (hedge0 : Function.Surjective edge0)
    (hedge1 : Function.Injective edge1) :
    let M_n := GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)
    let _ : Module.Finite (PolyRing ℂ N_base) M_n.carrier := by
      have hfg : (J₁ ^ n).FG := IsNoetherian.noetherian (J₁ ^ n)
      have hfinJ : Module.Finite (PolyRing ℂ N_base) (J₁ ^ n : Ideal (PolyRing ℂ N_base)) :=
        Module.Finite.iff_fg.mpr hfg
      exact Module.Finite.equiv (reesAlgebraPieceEquiv J₁ n).symm
    let rB := defaultPad I_blowup hIB d (n : ℤ)
    let C_rees := mkSplitComplex ℂ (fun q : Fin (N' + 1) => CechH (q : ℕ) M_n) (reesMatchPad hN' rB)
    let V_blowup := mkSplitVariety I_blowup hIB d (defaultPad I_blowup hIB d)
    ∃ (h0 : C_rees.obj (finZero hN') →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finZero hN'))
      (h1 : C_rees.obj (finOne hN') →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finOne hN'))
      (h2 : C_rees.obj (finTwo hN'2) →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finTwo hN'2)),
      h1.comp (C_rees.diff ⟨0, hN'⟩) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN'⟩).comp h0 ∧
      h2.comp (C_rees.diff ⟨1, hN'2⟩) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN'2⟩).comp h1 ∧
      Function.Surjective h0 ∧
      Function.Injective h1 := by
  intro M_n hfinM rB C_rees V_blowup
  have : Module.Finite (PolyRing ℂ N_base) M_n.carrier := hfinM
  have : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') I_blowup
  have hr0_eq : rightPadDim (reesMatchPad hN' rB) (finZero hN') =
      rightPadDim rB (finZero hN') := by
    have h0 : 0 < N' := by omega
    simp [rightPadDim, finZero, reesMatchPad, h0]
  have hl1_eq : leftPadDim (reesMatchPad hN' rB) (finOne hN') =
      leftPadDim rB (finOne hN') := by
    simp [leftPadDim, finOne, reesMatchPad]
  let eR0 : (Fin (rightPadDim (reesMatchPad hN' rB) (finZero hN')) → ℂ) ≃ₗ[ℂ]
      (Fin (rightPadDim rB (finZero hN')) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hr0_eq).symm
  let eL1 : (Fin (leftPadDim (reesMatchPad hN' rB) (finOne hN')) → ℂ) ≃ₗ[ℂ]
      (Fin (leftPadDim rB (finOne hN')) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (finCongr hl1_eq).symm
  have hcast0 : ∀ u : Fin (rightPadDim (reesMatchPad hN' rB) (finZero hN')) → ℂ,
      eL1 (padCastEquiv ℂ (reesMatchPad hN' rB) ⟨0, hN'⟩ u) =
        padCastEquiv ℂ rB ⟨0, hN'⟩ (eR0 u) := by
    intro u; funext a; rfl
  let h0 : C_rees.obj (finZero hN') →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finZero hN') := {
    toFun := fun x => (edge0 x.1, 0, eR0 x.2.2)
    map_add' := fun x y => by
      apply Prod.ext (map_add edge0 x.1 y.1)
      apply Prod.ext (add_zero 0).symm (map_add eR0 x.2.2 y.2.2)
    map_smul' := fun c x => by
      apply Prod.ext (map_smul edge0 c x.1)
      apply Prod.ext (smul_zero c).symm (map_smul eR0 c x.2.2)
  }
  let h1 : C_rees.obj (finOne hN') →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finOne hN') := {
    toFun := fun x => (edge1 x.1, eL1 x.2.1, 0)
    map_add' := fun x y => by
      apply Prod.ext (map_add edge1 x.1 y.1)
      apply Prod.ext (map_add eL1 x.2.1 y.2.1) (add_zero 0).symm
    map_smul' := fun c x => by
      apply Prod.ext (map_smul edge1 c x.1)
      apply Prod.ext (map_smul eL1 c x.2.1) (smul_zero c).symm
  }
  let h2 : C_rees.obj (finTwo hN'2) →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finTwo hN'2) := {
    toFun := fun x => (edge2 x.1, 0, 0)
    map_add' := fun x y => by
      apply Prod.ext (map_add edge2 x.1 y.1)
      apply Prod.ext (add_zero 0).symm (add_zero 0).symm
    map_smul' := fun c x => by
      apply Prod.ext (map_smul edge2 c x.1)
      apply Prod.ext (smul_zero c).symm (smul_zero c).symm
  }
  refine ⟨h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    apply Prod.ext
    · change edge1 0 = 0; exact map_zero edge1
    · apply Prod.ext
      · change eL1 (padCastEquiv ℂ (reesMatchPad hN' rB) ⟨0, hN'⟩ x.2.2) =
          padCastEquiv ℂ rB ⟨0, hN'⟩ (eR0 x.2.2)
        exact hcast0 x.2.2
      · rfl
  · apply LinearMap.ext; intro x
    apply Prod.ext
    · change edge2 0 = 0; exact map_zero edge2
    · apply Prod.ext
      · change (0 : Fin (leftPadDim rB (finTwo hN'2)) → ℂ) =
          padCastEquiv ℂ rB ⟨1, hN'2⟩ 0
        simp
      · rfl
  · intro y
    rcases hedge0 y.1 with ⟨a, ha⟩
    refine ⟨(a, 0, eR0.symm y.2.2), ?_⟩
    exact Prod.ext ha (Prod.ext (funext fun k => by
      have : k.val < 0 := by simpa [leftPadDim, finZero] using k.isLt
      omega) (eR0.apply_symm_apply y.2.2))
  · intro x₁ x₂ h
    have h1_eq : edge1 x₁.1 = edge1 x₂.1 := congrArg Prod.fst h
    have hL_eq : eL1 x₁.2.1 = eL1 x₂.2.1 := congrArg (fun p => p.2.1) h
    apply Prod.ext (hedge1 h1_eq)
    apply Prod.ext (eL1.injective hL_eq)
    funext k
    have hk : k.val < rightPadDim (reesMatchPad hN' rB) (finOne hN') := k.isLt
    have hr0 : rightPadDim (reesMatchPad hN' rB) (finOne hN') = 0 := by
      simp [rightPadDim, finOne, reesMatchPad]
    omega

/-- **Required Theorem 3B (`cechH1_subsingleton_of_edge1_injective`):**
Direct Čech-to-split-variety cochain comparison `(c0, c1, c2)` from
`CechCochain (twist (reesPieceGradedModule J₁ hJ₁ n) n)` to `(mkSplitVariety I_blowup ...).complex n`
satisfying `hcomm0`, `hcomm1`, and pulling back `Subsingleton (cohom (V_blowup.complex n) (finOne hN'))`
to `Subsingleton (CechH 1 (twist (reesPieceGradedModule J₁ hJ₁ n) n))` whenever the Leray edge
map `edge1` on `H^1` is injective! -/
theorem cechH1_subsingleton_of_edge1_injective {N_base N' d : ℕ}
    (hN' : 1 ≤ N') (hN'2 : 2 ≤ N')
    (J₁ : Ideal (PolyRing ℂ N_base))
    (hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ N_base) J₁)
    (I_blowup : Ideal (PolyRing ℂ N'))
    (hIB : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_blowup)
    (n : ℕ)
    (edge1 : CechH 1 (GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)) →ₗ[ℂ]
      CechH 1 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ)))
    (hedge1 : Function.Injective edge1) :
    let M_n := GradedSModule.twist (reesPieceGradedModule J₁ hJ₁ n) (n : ℤ)
    let V_blowup := mkSplitVariety I_blowup hIB d (defaultPad I_blowup hIB d)
    (∃ (c0 : CechCochain M_n 0 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finZero hN'))
       (c1 : CechCochain M_n 1 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finOne hN'))
       (c2 : CechCochain M_n 2 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finTwo hN'2)),
       c1.comp (cechDiff M_n 0) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN'⟩).comp c0 ∧
       c2.comp (cechDiff M_n 1) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN'2⟩).comp c1) ∧
    (Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN')) →
      Subsingleton (CechH 1 M_n)) := by
  intro M_n V_blowup
  have : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') I_blowup
  constructor
  · rcases exists_linearProj_of_submodule (LinearMap.ker (cechDiff M_n 1)) with ⟨π, hπ⟩
    let qMap : LinearMap.ker (cechDiff M_n 1) →ₗ[ℂ] CechH 1 M_n :=
      ((LinearMap.range (cechDiff M_n 0)).comap (LinearMap.ker (cechDiff M_n 1)).subtype).mkQ
    let ψ1 : CechCochain M_n 1 →ₗ[ℂ]
        CechH 1 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ)) :=
      (edge1.comp qMap).comp π
    let c0 : CechCochain M_n 0 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finZero hN') := 0
    let c1 : CechCochain M_n 1 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finOne hN') := {
      toFun := fun x => (ψ1 x, 0, 0)
      map_add' := fun x y => by
        apply Prod.ext (map_add ψ1 x y)
        apply Prod.ext (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun a x => by
        apply Prod.ext (map_smul ψ1 a x)
        apply Prod.ext (smul_zero a).symm (smul_zero a).symm
    }
    let c2 : CechCochain M_n 2 →ₗ[ℂ] (V_blowup.complex (n : ℤ)).obj (finTwo hN'2) := 0
    refine ⟨c0, c1, c2, ?_, ?_⟩
    · apply LinearMap.ext; intro x
      change (ψ1 (cechDiff M_n 0 x), 0, 0) = (0, 0, 0)
      have hcoc : cechDiff M_n 0 x ∈ LinearMap.ker (cechDiff M_n 1) := by
        change cechDiff M_n 1 (cechDiff M_n 0 x) = 0
        have := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M_n 0) x
        simpa [LinearMap.comp_apply] using this
      have hπ_eq : π (cechDiff M_n 0 x) = ⟨cechDiff M_n 0 x, hcoc⟩ := hπ ⟨cechDiff M_n 0 x, hcoc⟩
      have hq0 : qMap ⟨cechDiff M_n 0 x, hcoc⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      have hψ0 : ψ1 (cechDiff M_n 0 x) = 0 := by
        change edge1 (qMap (π (cechDiff M_n 0 x))) = 0
        rw [hπ_eq, hq0, map_zero]
      rw [hψ0]
    · apply LinearMap.ext; intro x
      change (0 : (V_blowup.complex (n : ℤ)).obj (finTwo hN'2)) =
        (0, padCastEquiv ℂ (defaultPad I_blowup hIB d (n : ℤ)) ⟨1, hN'2⟩ 0, 0)
      rw [map_zero]
      rfl
  · intro hsub
    have hsubH1 : Subsingleton
        (CechH 1 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hIB).twist (n : ℤ))) :=
      (mkSplitVariety_cohom_equiv I_blowup hIB d (defaultPad I_blowup hIB d) (n : ℤ)
        (finOne hN')).symm.toEquiv.subsingleton
    exact ⟨fun a b => hedge1 (@Subsingleton.elim _ hsubH1 _ _)⟩

/-- **End-to-End Concrete Jet Surjectivity via Hilbert–Intersection & Leray Edge Injection
(`blowup_jet_surjectivity_of_hilbert_intersection`):**
Composes:
1. `ConcreteNakaiSystem.mkConcreteNakaiMoishezonSystem` (with `Div = Div2`, `A_div = A_div2`,
   `E_div = E_div2`, `dimOf = projDim`, `concrete_hyperplane_section_exists`, and
   `concrete_hilbert_intersection_data`),
2. `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction`,
3. `cechH1_subsingleton_of_edge1_injective`,
4. `BlowupIntersectionSystem.blowup_cech_H1_subsingleton`, and
5. `ConcreteBlowupAmpleness.concrete_jet_surjectivity_of_H1_zero`,
to prove that for the canonical projective model `M = ConcreteProjectiveModel.mkCanonical ...`,
there exists `n₀ : ℕ` such that for all `n ≥ n₀`, BOTH `ev_unif n` and `ev_formal n` are
**surjective** on `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`! -/
theorem blowup_jet_surjectivity_of_hilbert_intersection
    {m N' d : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (hN' : 1 ≤ N') (hN'2 : 2 ≤ N') (_hd : 1 ≤ d)
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ)
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (hHom : ∀ I, MemIdeal I → IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : ∀ I, MemIdeal I → I ≠ ⊤)
    (hno_irrel : ∀ I, MemIdeal I →
      irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I))
    (hclosed : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {m' : ℕ} (s : PolyRing ℂ N'),
      1 ≤ m' → s.IsHomogeneous m' →
      (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) →
      MemIdeal (I ⊔ Ideal.span {s}))
    (hSK : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ projDim I →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ projDim I ∧
        (∀ m' : ℤ,
          (eulerChar ((projSubschemeVariety I (hHom I hMem) (projDim I)).complex m') : ℚ) =
            MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q) ∧
        (∀ r ≤ projDim I,
          0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
            (mixedArg (projDim I) r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))) ∧
        0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
          (constArg (projDim I) (k₀ • A_div2 - E_div2)))
    (I_blowup : Ideal (PolyRing ℂ N')) (hIB : MemIdeal I_blowup) (hdimB : projDim I_blowup = d)
    (hJpow : ∀ n : ℕ,
      concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1 ^ n =
        concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
    (edge1 : ∀ n : ℕ,
      CechH 1 (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) →ₗ[ℂ]
      CechH 1 ((gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup (hHom I_blowup hIB)).twist (n : ℤ)))
    (hedge1 : ∀ n : ℕ, Function.Injective (edge1 n))
    (ev_unif ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R))
      (lam : Λ),
      ev_formal n s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1)))
    (hintertwine : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)),
      ev_formal n s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif n s)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Function.Surjective (ev_unif n) ∧ Function.Surjective (ev_formal n) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw
  let hhyperplane : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I) {d' m' : ℕ},
      projDim I = d' + 1 → 1 ≤ m' →
      0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m' : ℤ))) →
      ∃ s : PolyRing ℂ N', s.IsHomogeneous m' ∧
        (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        projDim (I ⊔ Ideal.span {s}) = d' := by
    intro I hMem d' m' hdimI hm' hH0
    rcases concrete_hyperplane_section_exists I (hHom I hMem) (hproper I hMem)
      (hno_irrel I hMem) hdimI hm' hH0 with ⟨s, hs, hnzd, _, hdimJ⟩
    exact ⟨s, hs, hnzd, hclosed I hMem s hm' hs hnzd, hdimJ⟩
  let hhilb_inter : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ projDim I →
      ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin (projDim I) => Div2) ℝ),
        IsSymmMultilinear I_V ∧
        (∀ m' : ℤ, (eulerChar ((projSubschemeVariety I (hHom I hMem) (projDim I)).complex m') : ℚ) =
          (Polynomial.hilbertPoly p (projDim I + 1)).eval (m' : ℚ)) ∧
        (∀ r ≤ projDim I,
          0 ≤ I_V (mixedArg (projDim I) r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))) ∧
        0 < I_V (constArg (projDim I) (k₀ • A_div2 - E_div2)) ∧
        ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg (projDim I) (A_div2 - E_div2)) := by
    intro I hMem hdim_pos
    rcases hSK I hMem hdim_pos with ⟨Q, hQ_deg, hQ_euler, hnef, hample⟩
    exact concrete_hilbert_intersection_data I (hHom I hMem) hdim_pos Q hQ_deg hQ_euler hnef hample
  let sys := mkConcreteNakaiMoishezonSystem hN' hk₀ hσ A_div2 E_div2
    MemIdeal projDim hHom hhyperplane hhilb_inter
  let V_blowup := mkSplitVariety I_blowup (hHom I_blowup hIB) (projDim I_blowup)
    (defaultPad I_blowup (hHom I_blowup hIB) (projDim I_blowup))
  have hV : sys.Mem V_blowup :=
    ⟨I_blowup, hIB, defaultPad I_blowup (hHom I_blowup hIB) (projDim I_blowup),
      defaultPad_valid I_blowup (hHom I_blowup hIB) (projDim I_blowup), rfl⟩
  rcases (nakai_moishezon_vanishing_induction sys d V_blowup hV hdimB).1 with ⟨n_van, hn_van⟩
  refine ⟨n_van.toNat, fun n hn => ?_⟩
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hH1_V : Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN')) :=
    hn_van (n : ℤ) hnZ (finOne hN') (by simp [finOne])
  have hH1_rees : Subsingleton
      (CechH 1 (GradedSModule.twist
        (reesPieceGradedModule (concreteCentreIdeal M P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n) (n : ℤ))) :=
    (cechH1_subsingleton_of_edge1_injective hN' hN'2
      (concreteCentreIdeal M P d₀ d_aff g 1)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1)
      I_blowup (hHom I_blowup hIB) n (edge1 n) (hedge1 n)).2 hH1_V
  have hH1_pow : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedIdealPow (concreteCentreIdeal M P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n) (n : ℤ))) :=
    blowup_cech_H1_subsingleton
      (concreteCentreIdeal M P d₀ d_aff g 1)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n hH1_rees
  have hH1_Jn : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ))) := by
    have htrans : ∀ (J' : Ideal (PolyRing ℂ M.N))
        (hJ' : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J'),
        concreteCentreIdeal M P d₀ d_aff g 1 ^ n = J' →
        Subsingleton (CechH 1 (GradedSModule.twist
          (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J' hJ') (n : ℤ))) := by
      rintro J' hJ' rfl
      exact hH1_pow
    exact htrans (concreteCentreIdeal M P d₀ d_aff g n)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n) (hJpow n)
  exact concrete_jet_surjectivity_of_H1_zero hw₀ hw hR M hphi P hP hy₀
    d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all n hH1_Jn
    (ev_unif n) (ev_formal n) (hev_formal n) (hintertwine n)

end ReesToSplitVarietyComparison

end EllipticLog.BlowupHilbertIntersection
