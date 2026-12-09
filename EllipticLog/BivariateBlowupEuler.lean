import EllipticLog.SnapperKleimanBlowup
import EllipticLog.BlowupHilbertIntersection
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.GradedBlowupCohomology
import EllipticLog.NefAmpleCore
import EllipticLog.ConcreteCurveChain
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Bivariate Čech Euler Characteristic on `ℙ^N × ℙ^M ↪ ℙ^{N'}` and Snapper–Kleiman Discharge

This module constructs the concrete bivariate Čech Euler characteristic `bihomEulerChar` on
closed subschemes `V(I_bihom) ⊆ ℙ^N × ℙ^M ↪ ℙ^{N'}` (embedded via `weightedSegreEmb N M k_seg`),
proves its bivariate polynomiality (`bihomEulerChar_diff_vanish`), its independence of the
Segre weight `k_seg ≥ 1` (`bihomEulerChar_indep_k_seg`), and discharges the bivariate
Euler-characteristic hypotheses (`hvanish`, `hdiag`, `hseg_ideal`, `hhyperplane_ample`,
`hray_section`) of `SnapperKleimanBlowup.discharge_hSK_from_snapper_kleiman`.
-/

noncomputable section

open scoped BigOperators
open scoped Classical
open Polynomial
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup

namespace EllipticLog.BivariateBlowupEuler

/-! ### Section 1: Bihomogeneous Ideals, `bihomSliceModule`, and `bihomEulerChar` -/

section BihomogeneousComponents

variable {N M : ℕ}

lemma coeff_bihomComponent (d₁ d₂ : ℕ) (F : BihomRing N M)
    (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    (bihomComponent d₁ d₂ F).coeff e =
      if xDeg e = d₁ ∧ yDeg e = d₂ then F.coeff e else 0 := by
  unfold bihomComponent
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases h : xDeg e = d₁ ∧ yDeg e = d₂
  · simp only [h, and_self, ↓reduceIte]
    by_cases hsupp : e ∈ F.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hsupp, h⟩)
    · have hzero : F.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hsupp
      rw [hzero]
      apply Finset.sum_eq_zero
      intro e' he'
      have hne : e' ≠ e := fun heq => hsupp (heq ▸ (Finset.mem_filter.mp he').1)
      simp [hne]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro e' he'
    have hne : e' ≠ e := fun heq => h (heq ▸ (Finset.mem_filter.mp he').2)
    simp [hne]

lemma bihomComponent_zero (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (0 : BihomRing N M) = 0 := by
  ext e; simp [coeff_bihomComponent]

lemma bihomComponent_add (d₁ d₂ : ℕ) (F G : BihomRing N M) :
    bihomComponent d₁ d₂ (F + G) = bihomComponent d₁ d₂ F + bihomComponent d₁ d₂ G := by
  ext e
  rw [coeff_bihomComponent, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, coeff_bihomComponent, coeff_bihomComponent]
  split_ifs <;> simp

lemma bihomComponent_smul (d₁ d₂ : ℕ) (c : ℂ) (F : BihomRing N M) :
    bihomComponent d₁ d₂ (c • F) = c • bihomComponent d₁ d₂ F := by
  ext e
  simp only [MvPolynomial.coeff_smul, coeff_bihomComponent, smul_eq_mul]
  split_ifs <;> simp

lemma bihomComponent_neg (d₁ d₂ : ℕ) (F : BihomRing N M) :
    bihomComponent d₁ d₂ (-F) = -bihomComponent d₁ d₂ F := by
  ext e
  simp only [MvPolynomial.coeff_neg, coeff_bihomComponent]
  split_ifs <;> simp

/-- `bihomComponent d₁ d₂` as a `ℂ`-linear endomorphism of `BihomRing N M`. -/
def bihomComponentLM (N M d₁ d₂ : ℕ) : BihomRing N M →ₗ[ℂ] BihomRing N M where
  toFun := bihomComponent d₁ d₂
  map_add' := bihomComponent_add d₁ d₂
  map_smul' := bihomComponent_smul d₁ d₂

lemma bihomComponent_sum {ι : Type*} (s : Finset ι) (f : ι → BihomRing N M) (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (∑ i ∈ s, f i) = ∑ i ∈ s, bihomComponent d₁ d₂ (f i) :=
  map_sum (bihomComponentLM N M d₁ d₂) f s

lemma bihomComponent_bihomComponent (d₁ d₂ d₁' d₂' : ℕ) (F : BihomRing N M) :
    bihomComponent d₁' d₂' (bihomComponent d₁ d₂ F) =
      if d₁' = d₁ ∧ d₂' = d₂ then bihomComponent d₁ d₂ F else 0 := by
  ext e
  by_cases h : d₁' = d₁ ∧ d₂' = d₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, coeff_bihomComponent]
    split_ifs <;> rfl
  · simp only [h, ↓reduceIte, coeff_bihomComponent]
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h1 h2
    · exfalso; exact h ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
    · rfl
    · rfl

lemma bihomComponent_of_isBihomogeneous {d₁ d₂ : ℕ} {F : BihomRing N M}
    (hF : IsBihomogeneous F d₁ d₂) (d₁' d₂' : ℕ) :
    bihomComponent d₁' d₂' F = if d₁' = d₁ ∧ d₂' = d₂ then F else 0 := by
  ext e
  by_cases h : d₁' = d₁ ∧ d₂' = d₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, coeff_bihomComponent]
    by_cases hc : F.coeff e = 0
    · simp [hc]
    · have hxy := hF hc
      simp [hxy]
  · simp only [h, ↓reduceIte, coeff_bihomComponent]
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with he
    · by_contra hc
      have hxy := hF hc
      exact h ⟨he.1.symm.trans hxy.1, he.2.symm.trans hxy.2⟩
    · rfl

lemma bihomComponent_eq_zero_of_gt {d₁ d₂ : ℕ} {F : BihomRing N M}
    (h : F.totalDegree < d₁ ∨ F.totalDegree < d₂) :
    bihomComponent d₁ d₂ F = 0 := by
  ext e
  rw [coeff_bihomComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hxy
  · by_contra hc
    have hdeg : e.degree ≤ F.totalDegree := by
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using h1
    have hsum := xDeg_add_yDeg e
    omega
  · rfl

lemma bihomComponent_mul_of_isBihomogeneous {α β : ℕ} {F : BihomRing N M}
    (hF : IsBihomogeneous F α β) (G : BihomRing N M) (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (F * G) =
      if α ≤ d₁ ∧ β ≤ d₂ then F * bihomComponent (d₁ - α) (d₂ - β) G else 0 := by
  conv_lhs => rw [← sum_bihomComponent G]
  rw [Finset.mul_sum, bihomComponent_sum]
  have hterm : ∀ i ∈ Finset.range (G.totalDegree + 1),
      bihomComponent d₁ d₂ (F * ∑ j ∈ Finset.range (G.totalDegree + 1), bihomComponent i j G) =
        ∑ j ∈ Finset.range (G.totalDegree + 1),
          if d₁ = α + i ∧ d₂ = β + j then F * bihomComponent i j G else 0 := by
    intro i _
    rw [Finset.mul_sum, bihomComponent_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact bihomComponent_of_isBihomogeneous
      (hF.mul (bihomComponent_isBihomogeneous i j G)) d₁ d₂
  rw [Finset.sum_congr rfl hterm]
  by_cases hle : α ≤ d₁ ∧ β ≤ d₂
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
    by_cases hmem : d₁ - α ∈ Finset.range (G.totalDegree + 1) ∧
        d₂ - β ∈ Finset.range (G.totalDegree + 1)
    · rw [Finset.sum_eq_single (d₁ - α)]
      · rw [Finset.sum_eq_single (d₂ - β)]
        · have h1 : d₁ = α + (d₁ - α) ∧ d₂ = β + (d₂ - β) := by omega
          exact ite_eq_left_iff.mpr (fun h => absurd h1 h)
        · intro j _ hj
          have hne : ¬ (d₁ = α + (d₁ - α) ∧ d₂ = β + j) := by omega
          exact ite_eq_right_iff.mpr (fun h => absurd h hne)
        · intro hnot; exact absurd hmem.2 hnot
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro j _
        have hne : ¬ (d₁ = α + i ∧ d₂ = β + j) := by omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      · intro hnot; exact absurd hmem.1 hnot
    · have hgt : G.totalDegree < d₁ - α ∨ G.totalDegree < d₂ - β := by
        simp only [Finset.mem_range, not_and_or, not_lt] at hmem
        omega
      rw [bihomComponent_eq_zero_of_gt hgt, mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hi hj
      have hne : ¬ (d₁ = α + i ∧ d₂ = β + j) := by omega
      exact ite_eq_right_iff.mpr (fun h => absurd h hne)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hne : ¬ (d₁ = α + i ∧ d₂ = β + j) := by omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hne)

/-- A bihomogeneous ideal in `BihomRing N M`: closed under taking all `(d₁, d₂)`-bihomogeneous
components. -/
def IsBihomogeneousIdeal (I : Ideal (BihomRing N M)) : Prop :=
  ∀ F ∈ I, ∀ d₁ d₂ : ℕ, bihomComponent d₁ d₂ F ∈ I

lemma isBihomogeneousIdeal_sup_span_singleton (I : Ideal (BihomRing N M))
    (hI : IsBihomogeneousIdeal I) {α β : ℕ} {F : BihomRing N M}
    (hF : IsBihomogeneous F α β) :
    IsBihomogeneousIdeal (I ⊔ Ideal.span {F}) := by
  intro G hG d₁ d₂
  rcases Submodule.mem_sup.mp hG with ⟨G₁, hG₁, G₂, hG₂, rfl⟩
  rw [bihomComponent_add]
  apply Submodule.add_mem_sup (hI G₁ hG₁ d₁ d₂)
  rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
  rw [bihomComponent_mul_of_isBihomogeneous hF H d₁ d₂]
  split_ifs
  · exact Ideal.mem_span_singleton.mpr ⟨bihomComponent (d₁ - α) (d₂ - β) H, rfl⟩
  · exact (Ideal.span {F}).zero_mem

lemma isBihomogeneousIdeal_reesBlowupIdeal {k₀ : ℕ}
    (gens : Fin (M + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀) :
    IsBihomogeneousIdeal (reesBlowupIdeal gens) :=
  fun _ hF d₁ d₂ => reesBlowupIdeal_bihomogeneous gens hgens hF d₁ d₂

/-- Pullback of any bihomogeneous ideal along `weightedSegreEmb N M k_seg` is a homogeneous ideal
of `PolyRing ℂ (weightedSegreDim N M k_seg)`. -/
theorem isGradedSubmodule_comap_weightedSegreEmb (I : Ideal (BihomRing N M))
    (hI : IsBihomogeneousIdeal I) (k_seg : ℕ) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg))
      (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I) := by
  intro d P hP
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) P ∈
    Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    let n : ℕ := d.toNat
    have hcomp_eq :
        weightedSegreEmb N M k_seg (MvPolynomial.homogeneousComponent n P) =
          bihomComponent (n * k_seg) n (weightedSegreEmb N M k_seg P) := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      rw [map_sum, bihomComponent_sum]
      have hterm : ∀ m ∈ Finset.range (P.totalDegree + 1),
          bihomComponent (n * k_seg) n
            (weightedSegreEmb N M k_seg (MvPolynomial.homogeneousComponent m P)) =
          if m = n then weightedSegreEmb N M k_seg (MvPolynomial.homogeneousComponent m P) else 0 := by
        intro m _
        rw [bihomComponent_of_isBihomogeneous
          (weightedSegreEmb_isBihomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous m P))]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn, Ne.symm hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : n ∈ Finset.range (P.totalDegree + 1)
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have hgt : P.totalDegree < n := by rw [Finset.mem_range] at hmem; omega
        rw [MvPolynomial.homogeneousComponent_eq_zero n P hgt, map_zero]
    rw [hcomp_eq]
    exact hI _ hP (n * k_seg) n
  · simp only [hd, ↓reduceIte]
    exact (Ideal.comap _ I).zero_mem

/-- Exact equality for pulling back a principal bihomogeneous extension by `weightedSegreEmb s`:
`comap φ (I_bihom ⊔ ⟨φ s⟩) = comap φ I_bihom ⊔ ⟨s⟩` for homogeneous `s` when `1 ≤ k_seg`. -/
theorem comap_weightedSegreEmb_sup_span {k_seg m' : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (s : PolyRing ℂ (weightedSegreDim N M k_seg)) (hs : s.IsHomogeneous m') :
    Ideal.comap (weightedSegreEmb N M k_seg).toRingHom
      (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k_seg s}) =
    Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom ⊔ Ideal.span {s} := by
  let φ := weightedSegreEmb N M k_seg
  apply le_antisymm
  · intro P hP
    rw [← MvPolynomial.sum_homogeneousComponent P]
    apply Submodule.sum_mem
    intro n _
    have hPn_mem : φ (MvPolynomial.homogeneousComponent n P) ∈ I_bihom ⊔ Ideal.span {φ s} := by
      have hgr := isGradedSubmodule_comap_weightedSegreEmb
        (I_bihom ⊔ Ideal.span {φ s})
        (isBihomogeneousIdeal_sup_span_singleton I_bihom hI (weightedSegreEmb_isBihomogeneous hs))
        k_seg
      have h1 := hgr (n : ℤ) hP
      change (if 0 ≤ (n : ℤ) then MvPolynomial.homogeneousComponent (n : ℤ).toNat else 0) P ∈
        Ideal.comap φ.toRingHom (I_bihom ⊔ Ideal.span {φ s}) at h1
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
      exact h1
    rcases Submodule.mem_sup.mp hPn_mem with ⟨G, hG, G₂, hG₂, hsum⟩
    rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
    have hbihom_Pn : IsBihomogeneous (φ (MvPolynomial.homogeneousComponent n P)) (n * k_seg) n :=
      weightedSegreEmb_isBihomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n P)
    have hcomp := congrArg (bihomComponent (n * k_seg) n) hsum.symm
    rw [bihomComponent_of_isBihomogeneous hbihom_Pn,
      ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h),
      bihomComponent_add,
      bihomComponent_mul_of_isBihomogeneous (weightedSegreEmb_isBihomogeneous hs)] at hcomp
    by_cases hle : m' * k_seg ≤ n * k_seg ∧ m' ≤ n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)] at hcomp
      have hsub_eq : n * k_seg - m' * k_seg = (n - m') * k_seg := by
        rw [Nat.sub_mul]
      have hHcomp : IsBihomogeneous (bihomComponent ((n - m') * k_seg) (n - m') H)
          ((n - m') * k_seg) (n - m') :=
        bihomComponent_isBihomogeneous _ _ H
      rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hHcomp with ⟨Q₀, _, hQ₀_eq⟩
      let Q : PolyRing ℂ (weightedSegreDim N M k_seg) :=
        MvPolynomial.rename (weightedSegreEquiv N M k_seg).symm Q₀
      have hφQ : φ Q = bihomComponent ((n - m') * k_seg) (n - m') H := by
        dsimp only [φ, weightedSegreEmb, Q]
        rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
        have hid : (weightedSegreEquiv N M k_seg) ∘ (weightedSegreEquiv N M k_seg).symm = id := by
          funext x; simp
        rw [hid, MvPolynomial.rename_id]
        exact hQ₀_eq
      rw [hsub_eq, ← hφQ] at hcomp
      have hdiff_mem : MvPolynomial.homogeneousComponent n P - s * Q ∈
          Ideal.comap φ.toRingHom I_bihom := by
        change φ (MvPolynomial.homogeneousComponent n P - s * Q) ∈ I_bihom
        rw [map_sub, map_mul, hcomp, add_sub_cancel_right]
        exact hI G hG (n * k_seg) n
      have hdecomp : MvPolynomial.homogeneousComponent n P =
          (MvPolynomial.homogeneousComponent n P - s * Q) + s * Q := by ring
      rw [hdecomp]
      exact Submodule.add_mem_sup hdiff_mem (Ideal.mem_span_singleton.mpr ⟨Q, rfl⟩)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), add_zero] at hcomp
      have hmemI : MvPolynomial.homogeneousComponent n P ∈ Ideal.comap φ.toRingHom I_bihom := by
        change φ (MvPolynomial.homogeneousComponent n P) ∈ I_bihom
        rw [hcomp]
        exact hI G hG (n * k_seg) n
      exact Ideal.mem_sup_left hmemI
  · refine sup_le (Ideal.comap_mono le_sup_left) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

end BihomogeneousComponents

/-! ### Section 1B: `bihomSliceModule` and `bihomEulerChar` -/

section BihomSliceModule

variable {N M : ℕ}

/-- Projection onto the `(d₁, d₂)`-bihomogeneous piece of `BihomRing N M ⧸ I`. -/
def bihomQuotProj (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I) (d₁ d₂ : ℕ) :
    (BihomRing N M ⧸ I) →ₗ[ℂ] (BihomRing N M ⧸ I) :=
  Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (bihomComponentLM N M d₁ d₂)
    (fun F hF => hI F hF d₁ d₂)

lemma bihomQuotProj_mk (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I) (d₁ d₂ : ℕ)
    (F : BihomRing N M) :
    bihomQuotProj I hI d₁ d₂ (Ideal.Quotient.mk I F) =
      Ideal.Quotient.mk I (bihomComponent d₁ d₂ F) := rfl

lemma bihomQuotProj_bihomQuotProj (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (d₁ d₂ d₁' d₂' : ℕ) (x : BihomRing N M ⧸ I) :
    bihomQuotProj I hI d₁' d₂' (bihomQuotProj I hI d₁ d₂ x) =
      if d₁' = d₁ ∧ d₂' = d₂ then bihomQuotProj I hI d₁ d₂ x else 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H F =>
    change Ideal.Quotient.mk I (bihomComponent d₁' d₂' (bihomComponent d₁ d₂ F)) = _
    rw [bihomComponent_bihomComponent]
    split_ifs <;> rfl

/-- The `(r, s)`-bihomogeneous `ℂ`-submodule of `BihomRing N M ⧸ I` (zero if `r < 0` or `s < 0`). -/
def bihomQuotPiece (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I) (r s : ℤ) :
    Submodule ℂ (BihomRing N M ⧸ I) where
  carrier := { x | (0 ≤ r ∧ 0 ≤ s → bihomQuotProj I hI r.toNat s.toNat x = x) ∧
      (¬ (0 ≤ r ∧ 0 ≤ s) → x = 0) }
  zero_mem' := ⟨fun _ => map_zero _, fun _ => rfl⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun h => by rw [map_add, hx.1 h, hy.1 h],
     fun h => by rw [hx.2 h, hy.2 h, add_zero]⟩
  smul_mem' := fun c {x} hx =>
    ⟨fun h => by rw [map_smul, hx.1 h],
     fun h => by rw [hx.2 h, smul_zero]⟩

lemma mk_mem_bihomQuotPiece {I : Ideal (BihomRing N M)} {hI : IsBihomogeneousIdeal I}
    {d₁ d₂ : ℕ} {F : BihomRing N M} (hF : IsBihomogeneous F d₁ d₂) :
    Ideal.Quotient.mk I F ∈ bihomQuotPiece I hI (d₁ : ℤ) (d₂ : ℤ) := by
  refine ⟨fun _ => ?_, fun h => absurd ⟨Int.natCast_nonneg d₁, Int.natCast_nonneg d₂⟩ h⟩
  simp only [Int.toNat_natCast, bihomQuotProj_mk]
  rw [bihomComponent_of_isBihomogeneous hF, ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h)]

lemma mul_mem_bihomQuotPiece {I : Ideal (BihomRing N M)} {hI : IsBihomogeneousIdeal I}
    {α β : ℕ} {F : BihomRing N M} (hF : IsBihomogeneous F α β)
    {r s : ℤ} {x : BihomRing N M ⧸ I} (hx : x ∈ bihomQuotPiece I hI r s) :
    Ideal.Quotient.mk I F * x ∈ bihomQuotPiece I hI (r + (α : ℤ)) (s + (β : ℤ)) := by
  by_cases h : 0 ≤ r ∧ 0 ≤ s
  · have h' : 0 ≤ r + (α : ℤ) ∧ 0 ≤ s + (β : ℤ) := ⟨by omega, by omega⟩
    refine ⟨fun _ => ?_, fun hn => absurd h' hn⟩
    rw [← hx.1 h]
    rcases Ideal.Quotient.mk_surjective x with ⟨G, rfl⟩
    rw [bihomQuotProj_mk, ← map_mul, bihomQuotProj_mk]
    have h1 : (r + (α : ℤ)).toNat = α + r.toNat := by omega
    have h2 : (s + (β : ℤ)).toNat = β + s.toNat := by omega
    rw [h1, h2, bihomComponent_of_isBihomogeneous (hF.mul (bihomComponent_isBihomogeneous _ _ G))]
    simp
  · rw [hx.2 h, mul_zero]
    exact (bihomQuotPiece I hI _ _).zero_mem

/-- The `PolyRing ℂ (weightedSegreDim N M k_seg)`-module structure on `BihomRing N M ⧸ I` via
`weightedSegreEmb N M k_seg`. -/
@[instance_reducible]
def bihomSegreModule (I : Ideal (BihomRing N M)) (k_seg : ℕ) :
    Module (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) :=
  Module.compHom (BihomRing N M ⧸ I)
    ((Ideal.Quotient.mk I).comp (weightedSegreEmb N M k_seg).toRingHom)

/-- The `PolyRing ℂ (weightedSegreDim N M k_seg)`-submodule of `BihomRing N M ⧸ I` supported on
bidegrees `(p + n * k_seg, q + n)` for `n : ℤ`. -/
def bihomSliceSubmodule (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg : ℕ) (p q : ℤ) :
    @Submodule (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) _ _
      (bihomSegreModule I k_seg) :=
  letI : Module (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) :=
    bihomSegreModule I k_seg
  { carrier := { x | ∀ d₁ d₂ : ℕ, bihomQuotProj I hI d₁ d₂ x ≠ 0 →
      ∃ n : ℤ, (d₁ : ℤ) = p + n * (k_seg : ℤ) ∧ (d₂ : ℤ) = q + n }
    zero_mem' := fun _ _ h => absurd (map_zero _) h
    add_mem' := fun {x y} hx hy d₁ d₂ hne => by
      rw [map_add] at hne
      by_cases hx0 : bihomQuotProj I hI d₁ d₂ x = 0
      · rw [hx0, zero_add] at hne; exact hy d₁ d₂ hne
      · exact hx d₁ d₂ hx0
    smul_mem' := fun P {x} hx d₁ d₂ hne => by
      have hmul : P • x = Ideal.Quotient.mk I (weightedSegreEmb N M k_seg P) * x := rfl
      rw [hmul] at hne
      rcases Ideal.Quotient.mk_surjective x with ⟨G, rfl⟩
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_mul, map_sum] at hne
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hG_sum : Ideal.Quotient.mk I G =
          ∑ i ∈ Finset.range (G.totalDegree + 1),
            ∑ j ∈ Finset.range (G.totalDegree + 1),
              bihomQuotProj I hI i j (Ideal.Quotient.mk I G) := by
        conv_lhs => rw [← sum_bihomComponent G]
        simp only [map_sum, bihomQuotProj_mk]
      rw [hG_sum, Finset.mul_sum, map_sum] at hm
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finset.mul_sum, map_sum] at hi
      obtain ⟨j, _, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      have hproj_ne : bihomQuotProj I hI i j (Ideal.Quotient.mk I G) ≠ 0 := by
        intro h0; rw [h0, mul_zero, map_zero] at hij; exact hij rfl
      rcases hx i j hproj_ne with ⟨n, hi_eq, hj_eq⟩
      have hP_bihom := weightedSegreEmb_isBihomogeneous
        (N := N) (M_gen := M) (k_seg := k_seg) (MvPolynomial.homogeneousComponent_isHomogeneous m P)
      rw [bihomQuotProj_mk, ← map_mul, bihomQuotProj_mk,
        bihomComponent_of_isBihomogeneous (hP_bihom.mul (bihomComponent_isBihomogeneous i j G))] at hij
      by_cases heq : d₁ = m * k_seg + i ∧ d₂ = m + j
      · refine ⟨n + (m : ℤ), ?_, ?_⟩
        · push_cast [heq.1]; rw [hi_eq]; ring
        · push_cast [heq.2]; rw [hj_eq]; ring
      · simp [heq] at hij }

/-- Helper projection into `bihomSliceSubmodule`. -/
def bihomSliceProjFun (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg : ℕ) (p q n : ℤ) (x : bihomSliceSubmodule I hI k_seg p q) :
    bihomSliceSubmodule I hI k_seg p q :=
  if h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
    ⟨bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1,
      fun d₁ d₂ hne => by
        rw [bihomQuotProj_bihomQuotProj] at hne
        split_ifs at hne with heq
        · exact ⟨n, by omega, by omega⟩
        · exact absurd rfl hne⟩
  else 0

lemma bihomSliceProjFun_val (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg : ℕ) (p q n : ℤ) (x : bihomSliceSubmodule I hI k_seg p q) :
    (bihomSliceProjFun I hI k_seg p q n x).1 =
      if 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
        bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1
      else 0 := by
  unfold bihomSliceProjFun
  split_ifs <;> rfl

/-- The `ℤ`-graded `PolyRing ℂ (weightedSegreDim N M k_seg)`-module `bihomSliceModule I hI k_seg p q`
whose degree-`n` piece is `(BihomRing N M ⧸ I)_{p + n * k_seg, q + n}`. -/
def bihomSliceModule (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg : ℕ) (p q : ℤ) :
    GradedSModule ℂ (weightedSegreDim N M k_seg) :=
  letI : Module (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) :=
    bihomSegreModule I k_seg
  letI : IsScalarTower ℂ (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) := {
    smul_assoc := fun c P x => by
      change Ideal.Quotient.mk I (weightedSegreEmb N M k_seg (c • P)) * x =
        c • (Ideal.Quotient.mk I (weightedSegreEmb N M k_seg P) * x)
      rw [map_smul]
      rcases Ideal.Quotient.mk_surjective x with ⟨G, rfl⟩
      change Ideal.Quotient.mk I ((c • weightedSegreEmb N M k_seg P) * G) =
        Ideal.Quotient.mk I (c • (weightedSegreEmb N M k_seg P * G))
      rw [smul_mul_assoc]
  }
  let Sub := bihomSliceSubmodule I hI k_seg p q
  { carrier := Sub
    addCommGroup := inferInstance
    moduleK := inferInstance
    moduleS := inferInstance
    isScalarTower := inferInstance
    piece := fun n => {
      carrier := { x : Sub | x.1 ∈ bihomQuotPiece I hI (p + n * (k_seg : ℤ)) (q + n) }
      zero_mem' := (bihomQuotPiece I hI _ _).zero_mem
      add_mem' := fun hx hy => (bihomQuotPiece I hI _ _).add_mem hx hy
      smul_mem' := fun c _ hx => (bihomQuotPiece I hI _ _).smul_mem c hx
    }
    proj := fun n => {
      toFun := bihomSliceProjFun I hI k_seg p q n
      map_add' := fun x y => by
        apply Subtype.ext
        change (bihomSliceProjFun I hI k_seg p q n (x + y)).1 =
          (bihomSliceProjFun I hI k_seg p q n x).1 + (bihomSliceProjFun I hI k_seg p q n y).1
        simp only [bihomSliceProjFun_val]
        split_ifs
        · exact map_add (bihomQuotProj I hI _ _) x.1 y.1
        · simp
      map_smul' := fun c x => by
        apply Subtype.ext
        change (bihomSliceProjFun I hI k_seg p q n (c • x)).1 =
          c • (bihomSliceProjFun I hI k_seg p q n x).1
        simp only [bihomSliceProjFun_val]
        split_ifs
        · exact map_smul (bihomQuotProj I hI _ _) c x.1
        · simp
    }
    proj_mem := fun n x => by
      change (bihomSliceProjFun I hI k_seg p q n x).1 ∈
        bihomQuotPiece I hI (p + n * (k_seg : ℤ)) (q + n)
      rw [bihomSliceProjFun_val]
      split_ifs with h
      · refine ⟨fun _ => ?_, fun hn => absurd h hn⟩
        rw [bihomQuotProj_bihomQuotProj, ite_eq_left_iff.mpr (fun hn => absurd ⟨rfl, rfl⟩ hn)]
      · exact (bihomQuotPiece I hI _ _).zero_mem
    proj_of_mem := fun {n n' x} hx => by
      apply Subtype.ext
      change (bihomSliceProjFun I hI k_seg p q n' x).1 = (if n' = n then x else 0).1
      rw [bihomSliceProjFun_val]
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
      · by_cases h' : 0 ≤ p + n' * (k_seg : ℤ) ∧ 0 ≤ q + n'
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
          rw [← hx.1 h, bihomQuotProj_bihomQuotProj]
          by_cases hnn : n' = n
          · subst hnn
            rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨rfl, rfl⟩ hn), hx.1 h,
              ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
          · have hne : ¬ ((p + n' * (k_seg : ℤ)).toNat = (p + n * (k_seg : ℤ)).toNat ∧
                (q + n').toNat = (q + n).toNat) := by omega
            simp [hne, hnn]
        · have hnn : n' ≠ n := fun heq => h' (heq ▸ h)
          simp [h', hnn]
      · have hx0 : x.1 = 0 := hx.2 h
        split_ifs <;> simp [hx0]
    proj_support := fun x => by
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      refine Set.Finite.subset (Finset.Icc (-q) ((G.totalDegree : ℤ) - q)).finite_toSet ?_
      intro n hn
      have hval_ne : (bihomSliceProjFun I hI k_seg p q n x).1 ≠ 0 :=
        fun h0 => hn (Subtype.ext h0)
      rw [bihomSliceProjFun_val] at hval_ne
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
      · rw [ite_eq_left_iff.mpr (fun hn' => absurd h hn')] at hval_ne
        rw [← hG, bihomQuotProj_mk] at hval_ne
        have hle : (q + n).toNat ≤ G.totalDegree := by
          by_contra hgt
          push Not at hgt
          rw [bihomComponent_eq_zero_of_gt (Or.inr hgt), map_zero] at hval_ne
          exact hval_ne rfl
        simp only [Finset.coe_Icc, Set.mem_Icc]
        omega
      · simp [h] at hval_ne
    sum_proj := fun x S hS => by
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change (∑ n ∈ S, (bihomSliceProjFun I hI k_seg p q n x).1) = x.1
      simp_rw [bihomSliceProjFun_val]
      let T : Finset ℤ := Finset.Icc (-q) ((G.totalDegree : ℤ) - q)
      have hS_inter :
          (∑ n ∈ S ∩ T, if 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
            bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1 else 0) =
          (∑ n ∈ S, if 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
            bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1 else 0) := by
        apply Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left
        · intro n hn
          rw [Finset.mem_sdiff, Finset.mem_inter] at hn
          have hnT : n ∉ T := fun hT => hn.2 ⟨hn.1, hT⟩
          split_ifs with h
          · rw [← hG, bihomQuotProj_mk]
            have hgt : G.totalDegree < (q + n).toNat := by
              simp only [T, Finset.mem_Icc, not_and_or, not_le] at hnT
              omega
            rw [bihomComponent_eq_zero_of_gt (Or.inr hgt), map_zero]
          · rfl
        · intro _ _; rfl
      have hT_inter :
          (∑ n ∈ S ∩ T, if 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
            bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1 else 0) =
          (∑ n ∈ T, if 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n then
            bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1 else 0) := by
        apply Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
        · intro n hn
          rw [Finset.mem_sdiff, Finset.mem_inter] at hn
          have hnS : n ∉ S := fun hS' => hn.2 ⟨hS', hn.1⟩
          have hzero : bihomSliceProjFun I hI k_seg p q n x = 0 := by
            by_contra hne
            exact hnS (hS hne)
          have hv := congrArg Subtype.val hzero
          rwa [bihomSliceProjFun_val] at hv
        · intro _ _; rfl
      rw [← hS_inter, hT_inter]
      have hx_sum : x.1 =
          ∑ d₁ ∈ Finset.range (G.totalDegree + 1),
            ∑ d₂ ∈ Finset.range (G.totalDegree + 1),
              bihomQuotProj I hI d₁ d₂ x.1 := by
        rw [← hG]
        conv_lhs => rw [← sum_bihomComponent G]
        simp only [map_sum, bihomQuotProj_mk]
      conv_rhs => rw [hx_sum]
      rw [Finset.sum_comm]
      have hreindex :
          ∑ d₂ ∈ Finset.range (G.totalDegree + 1),
            ∑ d₁ ∈ Finset.range (G.totalDegree + 1), bihomQuotProj I hI d₁ d₂ x.1 =
          ∑ n ∈ T,
            ∑ d₁ ∈ Finset.range (G.totalDegree + 1),
              bihomQuotProj I hI d₁ (q + n).toNat x.1 := by
        refine Finset.sum_bij (fun (d₂ : ℕ) _ => (d₂ : ℤ) - q) ?_ ?_ ?_ ?_
        · intro d₂ hd₂
          rw [Finset.mem_range] at hd₂
          simp only [T, Finset.mem_Icc]; omega
        · intro a₁ _ a₂ _ h; omega
        · intro n hn
          simp only [T, Finset.mem_Icc] at hn
          refine ⟨(q + n).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d₂ _
          congr 1; funext d₁
          have htoNat : (q + ((d₂ : ℤ) - q)).toNat = d₂ := by omega
          rw [htoNat]
      rw [hreindex]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [T, Finset.mem_Icc] at hn
      have hqn : 0 ≤ q + n := by omega
      by_cases hpn : 0 ≤ p + n * (k_seg : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hpn, hqn⟩ h)]
        by_cases hle : (p + n * (k_seg : ℤ)).toNat < G.totalDegree + 1
        · rw [Finset.sum_eq_single (p + n * (k_seg : ℤ)).toNat]
          · intro d₁ _ hd₁
            by_contra hne
            rcases x.2 d₁ (q + n).toNat hne with ⟨n', hn'1, hn'2⟩
            have hn_eq : n' = n := by omega
            subst hn_eq
            exact hd₁ (by omega)
          · intro hnot; exact absurd (Finset.mem_range.mpr hle) hnot
        · have hzero_lhs : bihomQuotProj I hI (p + n * (k_seg : ℤ)).toNat (q + n).toNat x.1 = 0 := by
            rw [← hG, bihomQuotProj_mk, bihomComponent_eq_zero_of_gt (Or.inl (by omega)), map_zero]
          rw [hzero_lhs]
          symm
          apply Finset.sum_eq_zero
          intro d₁ hd₁
          rw [Finset.mem_range] at hd₁
          by_contra hne
          rcases x.2 d₁ (q + n).toNat hne with ⟨n', hn'1, hn'2⟩
          have hn_eq : n' = n := by omega
          subst hn_eq
          omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hpn)]
        symm
        apply Finset.sum_eq_zero
        intro d₁ _
        by_contra hne
        rcases x.2 d₁ (q + n).toNat hne with ⟨n', hn'1, hn'2⟩
        have hn_eq : n' = n := by omega
        subst hn_eq
        omega
    smul_X := fun l n {x} hx => by
      change (Ideal.Quotient.mk I (weightedSegreEmb N M k_seg (MvPolynomial.X l)) * x.1) ∈
        bihomQuotPiece I hI (p + (n + 1) * (k_seg : ℤ)) (q + (n + 1))
      have h1 := mul_mem_bihomQuotPiece
        (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M) (k_seg := k_seg)
          (MvPolynomial.isHomogeneous_X ℂ l)) hx
      have heq1 : p + n * (k_seg : ℤ) + ((1 * k_seg : ℕ) : ℤ) =
          p + (n + 1) * (k_seg : ℤ) := by push_cast; ring
      have heq2 : q + n + (1 : ℕ) = q + (n + 1) := by push_cast; ring
      rwa [heq1, heq2] at h1 }

/-- Finite generation of `bihomSliceModule I hI k_seg p q` over `PolyRing ℂ (weightedSegreDim N M k_seg)`
whenever `1 ≤ k_seg`. -/
theorem bihomSliceModule_finite {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I) (p q : ℤ) :
    Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg))
      (bihomSliceModule I hI k_seg p q).carrier := by
  let _ : Module (PolyRing ℂ (weightedSegreDim N M k_seg)) (BihomRing N M ⧸ I) :=
    bihomSegreModule I k_seg
  let Sub := bihomSliceSubmodule I hI k_seg p q
  change Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) Sub
  let D_max : ℕ := (p.natAbs + q.natAbs + 2) * (k_seg + 1) + p.natAbs + q.natAbs
  let ExpType := { e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ // xDeg e ≤ D_max ∧ yDeg e ≤ D_max }
  have hfinExp : Finite ExpType := by
    refine Finite.of_injective
      (f := fun (e : ExpType) (v : Fin (N + 1) ⊕ Fin (M + 1)) =>
        (⟨e.1 v, by
          cases v with
          | inl i =>
            have hle : e.1 (Sum.inl i) ≤ ∑ i' : Fin (N + 1), e.1 (Sum.inl i') :=
              Finset.single_le_sum (f := fun i' : Fin (N + 1) => e.1 (Sum.inl i'))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            change e.1 (Sum.inl i) ≤ xDeg e.1 at hle
            omega
          | inr j =>
            have hle : e.1 (Sum.inr j) ≤ ∑ j' : Fin (M + 1), e.1 (Sum.inr j') :=
              Finset.single_le_sum (f := fun j' : Fin (M + 1) => e.1 (Sum.inr j'))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change e.1 (Sum.inr j) ≤ yDeg e.1 at hle
            omega⟩ : Fin (D_max + 1))) ?_
    intro e₁ e₂ h
    apply Subtype.ext; ext v
    exact congrArg Fin.val (congrFun h v)
  let _ : Fintype ExpType := Fintype.ofFinite ExpType
  let genElem : ExpType → Sub := fun e =>
    if h : ∃ n : ℤ, (xDeg e.1 : ℤ) = p + n * (k_seg : ℤ) ∧ (yDeg e.1 : ℤ) = q + n then
      ⟨Ideal.Quotient.mk I (MvPolynomial.monomial e.1 (1 : ℂ)), fun d₁ d₂ hne => by
        rw [bihomQuotProj_mk,
          bihomComponent_of_isBihomogeneous (IsBihomogeneous.monomial (d₁ := xDeg e.1) (d₂ := yDeg e.1) rfl rfl)] at hne
        split_ifs at hne with heq
        · rcases h with ⟨n, hn1, hn2⟩
          exact ⟨n, by omega, by omega⟩
        · exact absurd (map_zero _) hne⟩
    else 0
  let S_gen : Finset Sub := Finset.univ.image genElem
  have hmon_mem : ∀ (s : ℕ) (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) (n : ℤ)
      (hx : (xDeg e : ℤ) = p + n * (k_seg : ℤ)) (hy : (yDeg e : ℤ) = q + n), yDeg e = s →
      (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : ℂ)), fun d₁ d₂ hne => by
        rw [bihomQuotProj_mk,
          bihomComponent_of_isBihomogeneous (IsBihomogeneous.monomial (d₁ := xDeg e) (d₂ := yDeg e) rfl rfl)] at hne
        split_ifs at hne with heq
        · exact ⟨n, by rw [heq.1, hx], by rw [heq.2, hy]⟩
        · exact absurd (map_zero _) hne⟩ : Sub) ∈
        Submodule.span (PolyRing ℂ (weightedSegreDim N M k_seg)) (S_gen : Set Sub) := by
    intro s
    induction s with
    | zero =>
      intro e n hx hy hs0
      have hn_eq : n = -q := by omega
      have hx_le : xDeg e ≤ D_max := by
        have h1 : (xDeg e : ℤ) ≤ (p.natAbs : ℤ) + (q.natAbs : ℤ) * (k_seg : ℤ) := by
          rw [hx, hn_eq]
          have hp : p ≤ (p.natAbs : ℤ) := Int.le_natAbs
          have hq : -q ≤ (q.natAbs : ℤ) := by omega
          have hmul : (-q) * (k_seg : ℤ) ≤ (q.natAbs : ℤ) * (k_seg : ℤ) :=
            mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
          linarith
        have h2 : p.natAbs + q.natAbs * k_seg ≤ D_max := by
          have hm : q.natAbs * k_seg ≤ (p.natAbs + q.natAbs + 2) * (k_seg + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          dsimp only [D_max]; omega
        have h3 : (xDeg e : ℤ) ≤ (D_max : ℤ) := by
          have : (p.natAbs : ℤ) + (q.natAbs : ℤ) * (k_seg : ℤ) ≤ (D_max : ℤ) := by exact_mod_cast h2
          linarith
        exact_mod_cast h3
      have hy_le : yDeg e ≤ D_max := by omega
      apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨⟨e, hx_le, hy_le⟩, Finset.mem_univ _, ?_⟩
      dsimp only [genElem]
      split_ifs with hex
      · rfl
      · exact absurd ⟨n, hx, hy⟩ hex
    | succ s' ih =>
      intro e n hx hy hs
      by_cases hxk : k_seg ≤ xDeg e
      · let α_full : Fin (N + 1) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i => e (Sum.inl i))
        have hα_deg : α_full.degree = k_seg + (xDeg e - k_seg) := by
          rw [Finsupp.degree_eq_sum]
          change (∑ i : Fin (N + 1), e (Sum.inl i)) = _
          change xDeg e = k_seg + (xDeg e - k_seg)
          omega
        rcases exists_add_of_degree_eq α_full hα_deg with ⟨α₁, α₂, hα₁, hα₂, hα_add⟩
        have hex_j : ∃ j : Fin (M + 1), 1 ≤ e (Sum.inr j) := by
          by_contra hall
          push Not at hall
          have hsum0 : yDeg e = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have := hall j; omega
          omega
        rcases hex_j with ⟨j, hj⟩
        let e₁ : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ :=
          Finsupp.mapDomain Sum.inl α₁ + Finsupp.single (Sum.inr j) 1
        let β₂ : Fin (M + 1) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun j' => if j' = j then e (Sum.inr j') - 1 else e (Sum.inr j'))
        let e₂ : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ :=
          Finsupp.mapDomain Sum.inl α₂ + Finsupp.mapDomain Sum.inr β₂
        have he_eq : e₁ + e₂ = e := by
          ext v
          cases v with
          | inl i =>
            simp only [e₁, e₂, Finsupp.add_apply, mapDomain_inl_apply_inl, mapDomain_inr_apply_inl,
              Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
            have h := DFunLike.congr_fun hα_add i
            simpa [α_full, Finsupp.add_apply] using h
          | inr j' =>
            simp only [e₁, e₂, Finsupp.add_apply, mapDomain_inl_apply_inr, mapDomain_inr_apply_inr,
              Finsupp.single_apply, Sum.inr.injEq, zero_add]
            change (if j = j' then 1 else 0) + (if j' = j then e (Sum.inr j') - 1 else e (Sum.inr j')) = e (Sum.inr j')
            by_cases hjj : j' = j
            · subst hjj; simp; omega
            · have hjj' : j ≠ j' := Ne.symm hjj
              simp [hjj, hjj']
        have hx₂ : (xDeg e₂ : ℤ) = p + (n - 1) * (k_seg : ℤ) := by
          have h1 : xDeg e₁ = k_seg := by
            simp only [e₁, xDeg_add, xDeg_mapDomain_inl, xDeg_single_inr, add_zero, hα₁]
          have h2 : xDeg e₁ + xDeg e₂ = xDeg e := by rw [← xDeg_add, he_eq]
          have h3 : (xDeg e₁ : ℤ) + (xDeg e₂ : ℤ) = (xDeg e : ℤ) := by exact_mod_cast h2
          rw [h1] at h3
          linarith
        have hy₂ : (yDeg e₂ : ℤ) = q + (n - 1) := by
          have h1 : yDeg e₁ = 1 := by
            simp only [e₁, yDeg_add, yDeg_mapDomain_inl, yDeg_single_inr, zero_add]
          have h2 : yDeg e₁ + yDeg e₂ = yDeg e := by rw [← yDeg_add, he_eq]
          omega
        have hs₂ : yDeg e₂ = s' := by omega
        have hih := ih e₂ (n - 1) hx₂ hy₂ hs₂
        let ν : Fin (weightedSegreDim N M k_seg + 1) :=
          (weightedSegreEquiv N M k_seg).symm (⟨α₁, hα₁⟩, j)
        have hφν : weightedSegreEmb N M k_seg (MvPolynomial.X ν) =
            MvPolynomial.monomial e₁ (1 : ℂ) := by
          dsimp only [weightedSegreEmb, ν]
          rw [AlgHom.comp_apply, MvPolynomial.rename_X, Equiv.apply_symm_apply, weightedSegreHom_X]
          dsimp only [xMonomial, e₁]
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        have hsmul_eq :
            (MvPolynomial.X ν : PolyRing ℂ (weightedSegreDim N M k_seg)) •
              (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e₂ (1 : ℂ)), fun d₁ d₂ hne => by
                rw [bihomQuotProj_mk,
                  bihomComponent_of_isBihomogeneous (IsBihomogeneous.monomial (d₁ := xDeg e₂) (d₂ := yDeg e₂) rfl rfl)] at hne
                split_ifs at hne with heq
                · exact ⟨n - 1, by rw [heq.1, hx₂], by rw [heq.2, hy₂]⟩
                · exact absurd (map_zero _) hne⟩ : Sub) =
            (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : ℂ)), fun d₁ d₂ hne => by
                rw [bihomQuotProj_mk,
                  bihomComponent_of_isBihomogeneous (IsBihomogeneous.monomial (d₁ := xDeg e) (d₂ := yDeg e) rfl rfl)] at hne
                split_ifs at hne with heq
                · exact ⟨n, by rw [heq.1, hx], by rw [heq.2, hy]⟩
                · exact absurd (map_zero _) hne⟩ : Sub) := by
          apply Subtype.ext
          change Ideal.Quotient.mk I (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) *
            Ideal.Quotient.mk I (MvPolynomial.monomial e₂ (1 : ℂ)) =
            Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : ℂ))
          rw [hφν, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one, he_eq]
        rw [← hsmul_eq]
        exact Submodule.smul_mem _ _ hih
      · have hx_le : xDeg e ≤ D_max := by
          have h1 : k_seg ≤ D_max := by
            have hm : 1 * k_seg ≤ (p.natAbs + q.natAbs + 2) * (k_seg + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            dsimp only [D_max]; omega
          omega
        have hn_le : n ≤ (p.natAbs : ℤ) + 1 := by
          have h1 : n * (k_seg : ℤ) < (k_seg : ℤ) - p := by omega
          have h2 : n * (k_seg : ℤ) ≤ ((p.natAbs : ℤ) + 1) * (k_seg : ℤ) := by
            have hp : -p ≤ (p.natAbs : ℤ) := by omega
            have h3 : (k_seg : ℤ) - p ≤ (k_seg : ℤ) + (p.natAbs : ℤ) := by linarith
            have h4 : (p.natAbs : ℤ) ≤ (p.natAbs : ℤ) * (k_seg : ℤ) :=
              le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk_seg)
            linarith
          have hkpos : (0 : ℤ) < (k_seg : ℤ) := by omega
          exact le_of_mul_le_mul_right h2 hkpos
        have hy_le : yDeg e ≤ D_max := by
          have h1 : (yDeg e : ℤ) ≤ (q.natAbs : ℤ) + (p.natAbs : ℤ) + 1 := by
            rw [hy]
            have hq : q ≤ (q.natAbs : ℤ) := Int.le_natAbs
            linarith
          have h2 : q.natAbs + p.natAbs + 1 ≤ D_max := by
            have hm : 1 ≤ (p.natAbs + q.natAbs + 2) * (k_seg + 1) :=
              Nat.mul_pos (by omega) (by omega)
            dsimp only [D_max]; omega
          have h3 : (yDeg e : ℤ) ≤ (D_max : ℤ) := by
            have : (q.natAbs : ℤ) + (p.natAbs : ℤ) + 1 ≤ (D_max : ℤ) := by exact_mod_cast h2
            linarith
          exact_mod_cast h3
        apply Submodule.subset_span
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨⟨e, hx_le, hy_le⟩, Finset.mem_univ _, ?_⟩
        dsimp only [genElem]
        split_ifs with hex
        · rfl
        · exact absurd ⟨n, hx, hy⟩ hex
  refine Module.Finite.of_fg_top ⟨S_gen, ?_⟩
  rw [eq_top_iff]
  intro x _
  let M_mod := bihomSliceModule I hI k_seg p q
  have hx_sum : x = ∑ n ∈ (M_mod.proj_support x).toFinset, bihomSliceProjFun I hI k_seg p q n x :=
    (M_mod.sum_proj x (M_mod.proj_support x).toFinset
      (fun _ hn => (M_mod.proj_support x).mem_toFinset.mpr hn)).symm
  rw [hx_sum]
  apply Submodule.sum_mem
  intro n _
  by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
  · rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
    let F := bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
    have hproj_eq : bihomSliceProjFun I hI k_seg p q n x =
        ⟨Ideal.Quotient.mk I F, fun d₁ d₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · exact ⟨n, by omega, by omega⟩
          · exact absurd (map_zero _) hne⟩ := by
      apply Subtype.ext
      rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG, bihomQuotProj_mk]
    rw [hproj_eq]
    have hF_mem : Ideal.Quotient.mk I F ∈ Sub := fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
      split_ifs at hne with heq
      · exact ⟨n, by omega, by omega⟩
      · exact absurd (map_zero _) hne
    have hF_sum : (⟨Ideal.Quotient.mk I F, hF_mem⟩ : Sub) =
        ∑ e ∈ F.support.attach,
          (MvPolynomial.C (F.coeff e.1) : PolyRing ℂ (weightedSegreDim N M k_seg)) •
            (⟨Ideal.Quotient.mk I (MvPolynomial.monomial e.1 (1 : ℂ)), fun d₁ d₂ hne => by
              have hxy := bihomComponent_isBihomogeneous (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
                (MvPolynomial.mem_support_iff.mp e.2)
              rw [bihomQuotProj_mk,
                bihomComponent_of_isBihomogeneous
                  (IsBihomogeneous.monomial (d₁ := xDeg e.1) (d₂ := yDeg e.1) rfl rfl)] at hne
              split_ifs at hne with heq
              · exact ⟨n, by omega, by omega⟩
              · exact absurd (map_zero _) hne⟩ : Sub) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change Ideal.Quotient.mk I F =
        ∑ e ∈ F.support.attach,
          Ideal.Quotient.mk I (weightedSegreEmb N M k_seg (MvPolynomial.C (F.coeff e.1))) *
            Ideal.Quotient.mk I (MvPolynomial.monomial e.1 (1 : ℂ))
      conv_lhs => rw [F.as_sum, map_sum, ← Finset.sum_attach F.support]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hC : weightedSegreEmb N M k_seg (MvPolynomial.C (F.coeff e.1)) = MvPolynomial.C (F.coeff e.1) := by
        simp [MvPolynomial.algebraMap_eq]
      rw [hC, ← map_mul]
      congr 1
      change MvPolynomial.monomial e.1 (F.coeff e.1) =
        MvPolynomial.C (F.coeff e.1) * MvPolynomial.monomial e.1 1
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hF_sum]
    apply Submodule.sum_mem
    intro e _
    apply Submodule.smul_mem
    have hxy := bihomComponent_isBihomogeneous (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
      (MvPolynomial.mem_support_iff.mp e.2)
    exact hmon_mem (yDeg e.1) e.1 n (by omega) (by omega) rfl
  · have hproj0 : bihomSliceProjFun I hI k_seg p q n x = 0 := by
      apply Subtype.ext
      rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      rfl
    rw [hproj0]
    exact Submodule.zero_mem _

/-- **Bivariate Čech Euler Characteristic (`bihomEulerChar`):**
For a bihomogeneous ideal `I_bihom ⊆ BihomRing N M` and `k_seg ≥ 1`, defines
`χ_biv(I_bihom, p, q) = χ(ℙ^N × ℙ^M, O_{V(I_bihom)}(p, q))` via the finite-dimensional
quasi-isomorphic Čech subcomplex `projSubschemeComplex` of `bihomSliceModule I_bihom hI k_seg p q`. -/
def bihomEulerChar {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (p q : ℤ) : ℤ :=
  letI := bihomSliceModule_finite hk_seg I_bihom hI p q
  eulerChar (projSubschemeComplex (bihomSliceModule I_bihom hI k_seg p q))

/-- Helper: two finitely generated `GradedSModule ℂ N'` with isomorphic `CechH i` for all `i`
have equal `eulerChar (projSubschemeComplex _)`. -/
lemma eulerChar_projSubschemeComplex_eq_of_cechHEquiv {N' : ℕ}
    (M₁ M₂ : GradedSModule ℂ N')
    [Module.Finite (PolyRing ℂ N') M₁.carrier]
    [Module.Finite (PolyRing ℂ N') M₂.carrier]
    (h : ∀ i : Fin (N' + 1), Nonempty (CechH i M₁ ≃ₗ[ℂ] CechH i M₂)) :
    eulerChar (projSubschemeComplex M₁) = eulerChar (projSubschemeComplex M₂) := by
  rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with ⟨e⟩
  have h1 := (projSubschemeComplex_cohom_equiv M₁ i).finrank_eq
  have h2 := (projSubschemeComplex_cohom_equiv M₂ i).finrank_eq
  have h3 := e.finrank_eq
  rw [h1, h2, h3]

/-- Ring homomorphism `PolyRing ℂ N' ⧸ comap φ I_bihom →+* BihomRing N M ⧸ I_bihom`. -/
def segreQuotLiftRingHom (k_seg : ℕ) (I_bihom : Ideal (BihomRing N M)) :
    (PolyRing ℂ (weightedSegreDim N M k_seg) ⧸
      Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom) →+*
    (BihomRing N M ⧸ I_bihom) :=
  Ideal.Quotient.lift (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom)
    ((Ideal.Quotient.mk I_bihom).comp (weightedSegreEmb N M k_seg).toRingHom)
    (fun _ hP => (Ideal.Quotient.eq_zero_iff_mem).mpr hP)

/-- Graded isomorphism between `gradedQuotient (polyModule ℂ N') I_proj _` and
`bihomSliceModule I_bihom hI k_seg 0 0` when `1 ≤ k_seg`. -/
def segreQuotToBihomSlice (k_seg : ℕ)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom) :
    GradedSHom
      (gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg))
        (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom)
        (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg))
      (bihomSliceModule I_bihom hI k_seg 0 0) where
  toLinearMap := {
    toFun := fun x =>
      ⟨segreQuotLiftRingHom k_seg I_bihom x, by
        rcases Submodule.Quotient.mk_surjective _ x with ⟨P, rfl⟩
        let P' : PolyRing ℂ (weightedSegreDim N M k_seg) := P
        intro d₁ d₂ hne
        change bihomQuotProj I_bihom hI d₁ d₂
          (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P')) ≠ 0 at hne
        rw [← MvPolynomial.sum_homogeneousComponent P', map_sum, map_sum, map_sum] at hne
        obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous
          (weightedSegreEmb_isBihomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n P'))] at hn
        split_ifs at hn with heq
        · exact ⟨(n : ℤ), by push_cast [heq.1]; ring, by push_cast [heq.2]; ring⟩
        · exact absurd (map_zero _) hn⟩
    map_add' := fun x y => Subtype.ext (map_add (segreQuotLiftRingHom k_seg I_bihom) x y)
    map_smul' := fun P x => by
      apply Subtype.ext
      rcases Submodule.Quotient.mk_surjective _ x with ⟨Q, rfl⟩
      let Q' : PolyRing ℂ (weightedSegreDim N M k_seg) := Q
      change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg (P * Q')) =
        Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P) *
          Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg Q')
      rw [map_mul, map_mul]
  }
  map_piece := fun n {x} hx => by
    rcases hx with ⟨P, hP, rfl⟩
    let P' : PolyRing ℂ (weightedSegreDim N M k_seg) := P
    change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P') ∈
      bihomQuotPiece I_bihom hI (0 + n * (k_seg : ℤ)) (0 + n)
    by_cases hn : 0 ≤ n
    · have hPhom : P'.IsHomogeneous n.toNat := by
        change P' ∈ (if 0 ≤ n then MvPolynomial.homogeneousSubmodule _ ℂ n.toNat else ⊥) at hP
        simp only [hn, ↓reduceIte] at hP
        exact hP
      have h1 := mk_mem_bihomQuotPiece (I := I_bihom) (hI := hI)
        (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M) (k_seg := k_seg) hPhom)
      have heq1 : ((n.toNat * k_seg : ℕ) : ℤ) = 0 + n * (k_seg : ℤ) := by
        have hn' : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
        push_cast; rw [hn']; ring
      have heq2 : (n.toNat : ℤ) = 0 + n := by omega
      rwa [heq1, heq2] at h1
    · have hP0 : P' = 0 := by
        change P' ∈ (if 0 ≤ n then MvPolynomial.homogeneousSubmodule _ ℂ n.toNat else ⊥) at hP
        simp only [hn, ↓reduceIte, Submodule.mem_bot] at hP
        exact hP
      rw [hP0, map_zero, map_zero]
      exact (bihomQuotPiece I_bihom hI _ _).zero_mem

lemma segreQuotToBihomSlice_bijective {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom) :
    Function.Bijective (segreQuotToBihomSlice k_seg I_bihom hI) := by
  constructor
  · intro x y hxy
    have hval := congrArg Subtype.val hxy
    rcases Submodule.Quotient.mk_surjective _ x with ⟨P, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨Q, rfl⟩
    let P' : PolyRing ℂ (weightedSegreDim N M k_seg) := P
    let Q' : PolyRing ℂ (weightedSegreDim N M k_seg) := Q
    change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P') =
      Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg Q') at hval
    change (Ideal.Quotient.mk (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom) P') =
      Ideal.Quotient.mk (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom) Q'
    rw [Ideal.Quotient.eq]
    change weightedSegreEmb N M k_seg (P' - Q') ∈ I_bihom
    rw [map_sub]
    exact (Ideal.Quotient.eq).mp hval
  · intro y
    let M_mod := bihomSliceModule I_bihom hI k_seg 0 0
    have hpiece : ∀ n : ℤ, ∃ x, segreQuotToBihomSlice k_seg I_bihom hI x = M_mod.proj n y := by
      intro n
      by_cases hn : 0 ≤ n
      · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
        have hcomp_bihom : IsBihomogeneous
            (bihomComponent (n.toNat * k_seg) n.toNat G) (n.toNat * k_seg) n.toNat :=
          bihomComponent_isBihomogeneous _ _ G
        rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hcomp_bihom with ⟨Q₀, _, hQ₀⟩
        let P : PolyRing ℂ (weightedSegreDim N M k_seg) :=
          MvPolynomial.rename (weightedSegreEquiv N M k_seg).symm Q₀
        refine ⟨Submodule.Quotient.mk P, Subtype.ext ?_⟩
        have hφP : weightedSegreEmb N M k_seg P = bihomComponent (n.toNat * k_seg) n.toNat G := by
          dsimp only [weightedSegreEmb, P]
          rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
          have hid : (weightedSegreEquiv N M k_seg) ∘ (weightedSegreEquiv N M k_seg).symm = id := by
            funext z; simp
          rw [hid, MvPolynomial.rename_id]
          exact hQ₀
        have hcond : 0 ≤ (0 : ℤ) + n * (k_seg : ℤ) ∧ 0 ≤ (0 : ℤ) + n := ⟨by nlinarith, by omega⟩
        let y' : bihomSliceSubmodule I_bihom hI k_seg 0 0 := y
        change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P) =
          (bihomSliceProjFun I_bihom hI k_seg 0 0 n y').1
        rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun h => absurd hcond h), ← hG,
          bihomQuotProj_mk, hφP]
        have h1 : ((0 : ℤ) + n * (k_seg : ℤ)).toNat = n.toNat * k_seg := by
          have hnn : 0 ≤ n * (k_seg : ℤ) := by nlinarith
          have h2 : ((n * (k_seg : ℤ)).toNat : ℤ) = (n.toNat * k_seg : ℕ) := by
            rw [Int.toNat_of_nonneg hnn]; push_cast; rw [Int.toNat_of_nonneg hn]
          have h3 : (0 : ℤ) + n * (k_seg : ℤ) = n * (k_seg : ℤ) := zero_add _
          rw [h3]; exact_mod_cast h2
        have h2 : ((0 : ℤ) + n).toNat = n.toNat := by omega
        rw [h1, h2]
      · refine ⟨0, Subtype.ext ?_⟩
        have hcond : ¬ (0 ≤ (0 : ℤ) + n * (k_seg : ℤ) ∧ 0 ≤ (0 : ℤ) + n) := by omega
        let y' : bihomSliceSubmodule I_bihom hI k_seg 0 0 := y
        change (0 : BihomRing N M ⧸ I_bihom) =
          (bihomSliceProjFun I_bihom hI k_seg 0 0 n y').1
        rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h => absurd h hcond)]
    choose f hf using hpiece
    refine ⟨∑ n ∈ (M_mod.proj_support y).toFinset, f n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M_mod.sum_proj y (M_mod.proj_support y).toFinset
      (fun _ hn => (M_mod.proj_support y).mem_toFinset.mpr hn)]
    refine Finset.sum_congr rfl fun n _ => hf n

/-- **Exact Segre Identification (`bihomEulerChar_segre_eq`):**
Along the line `(m' * k_seg, m')`, `bihomEulerChar` agrees with `eulerChar` of
`projSubschemeVariety (Ideal.comap (weightedSegreEmb N M k_seg) I_bihom)`. -/
theorem bihomEulerChar_segre_eq {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (m' : ℤ) :
    bihomEulerChar hk_seg I_bihom hI (m' * (k_seg : ℤ)) m' =
      eulerChar ((projSubschemeVariety
        (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom)
        (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) d).complex m') := by
  let I_proj := Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom
  let hI_proj := isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg
  have hfin1 : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg))
      (bihomSliceModule I_bihom hI k_seg (m' * (k_seg : ℤ)) m').carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI (m' * (k_seg : ℤ)) m'
  have hfin2 : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg))
      ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj).twist m').carrier :=
    Module.Finite.quotient (PolyRing ℂ (weightedSegreDim N M k_seg)) I_proj
  change eulerChar (projSubschemeComplex (bihomSliceModule I_bihom hI k_seg (m' * (k_seg : ℤ)) m')) =
    eulerChar (projSubschemeComplex
      ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj).twist m'))
  apply eulerChar_projSubschemeComplex_eq_of_cechHEquiv
  intro i
  let f1 : GradedSHom (bihomSliceModule I_bihom hI k_seg (m' * (k_seg : ℤ)) m')
      ((bihomSliceModule I_bihom hI k_seg 0 0).twist m') :=
    { toLinearMap := {
        toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
          rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
          exact ⟨m' + n, by rw [h1]; ring, by rw [h2]; ring⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      map_piece := fun n {x} hx => by
        change x.1 ∈ bihomQuotPiece I_bihom hI (0 + (n + m') * (k_seg : ℤ)) (0 + (n + m'))
        have h1 : m' * (k_seg : ℤ) + n * (k_seg : ℤ) = 0 + (n + m') * (k_seg : ℤ) := by ring
        have h2 : m' + n = 0 + (n + m') := by ring
        rw [← h1, ← h2]
        exact hx }
  let g1 : GradedSHom ((bihomSliceModule I_bihom hI k_seg 0 0).twist m')
      (bihomSliceModule I_bihom hI k_seg (m' * (k_seg : ℤ)) m') :=
    { toLinearMap := {
        toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
          rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
          exact ⟨n - m', by rw [h1]; ring, by rw [h2]; ring⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      map_piece := fun n {x} hx => by
        change x.1 ∈ bihomQuotPiece I_bihom hI (m' * (k_seg : ℤ) + n * (k_seg : ℤ)) (m' + n)
        have h1 : 0 + (n + m') * (k_seg : ℤ) = m' * (k_seg : ℤ) + n * (k_seg : ℤ) := by ring
        have h2 : 0 + (n + m') = m' + n := by ring
        rw [← h1, ← h2]
        exact hx }
  let e1 : CechH i (bihomSliceModule I_bihom hI k_seg (m' * (k_seg : ℤ)) m') ≃ₗ[ℂ]
      CechH i ((bihomSliceModule I_bihom hI k_seg 0 0).twist m') :=
    cechHEquivOfIso f1 g1 (fun _ => rfl) (fun _ => rfl) i
  let hbij := segreQuotToBihomSlice_bijective hk_seg I_bihom hI
  let e_lin := LinearEquiv.ofBijective
    (segreQuotToBihomSlice k_seg I_bihom hI).toLinearMap hbij
  let f2 : GradedSHom
      ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj).twist m')
      ((bihomSliceModule I_bihom hI k_seg 0 0).twist m') :=
    { toLinearMap := (segreQuotToBihomSlice k_seg I_bihom hI).toLinearMap
      map_piece := fun n {x} hx =>
        (segreQuotToBihomSlice k_seg I_bihom hI).map_piece (n + m') hx }
  let g2 : GradedSHom
      ((bihomSliceModule I_bihom hI k_seg 0 0).twist m')
      ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj).twist m') :=
    { toLinearMap := e_lin.symm.toLinearMap
      map_piece := fun n {y} hy => by
        let M₁ := gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj
        let x : M₁.carrier := e_lin.symm y
        have hfx : segreQuotToBihomSlice k_seg I_bihom hI x = y := e_lin.apply_symm_apply y
        have hproj_eq : M₁.proj (n + m') x = x := by
          apply hbij.1
          have h2 : (bihomSliceModule I_bihom hI k_seg 0 0).proj (n + m')
              (segreQuotToBihomSlice k_seg I_bihom hI x) =
              segreQuotToBihomSlice k_seg I_bihom hI (M₁.proj (n + m') x) := by
            conv_lhs => rw [← M₁.sum_proj x (M₁.proj_support x).toFinset
              (fun _ hn => (M₁.proj_support x).mem_toFinset.mpr hn)]
            rw [map_sum (segreQuotToBihomSlice k_seg I_bihom hI).toLinearMap, map_sum]
            by_cases hmem : n + m' ∈ (M₁.proj_support x).toFinset
            · rw [Finset.sum_eq_single (n + m')]
              · exact (bihomSliceModule I_bihom hI k_seg 0 0).proj_of_mem
                  ((segreQuotToBihomSlice k_seg I_bihom hI).map_piece (n + m') (M₁.proj_mem _ _))
                |>.trans (by simp)
              · intro d _ hd
                rw [(bihomSliceModule I_bihom hI k_seg 0 0).proj_of_mem
                  ((segreQuotToBihomSlice k_seg I_bihom hI).map_piece d (M₁.proj_mem _ _))]
                simp [Ne.symm hd]
              · intro hnot; exact absurd hmem hnot
            · have hzero : M₁.proj (n + m') x = 0 := by
                by_contra hne
                exact hmem ((M₁.proj_support x).mem_toFinset.mpr hne)
              rw [hzero, map_zero]
              apply Finset.sum_eq_zero
              intro d hd
              have hdne : d ≠ n + m' := fun heq => hmem (heq ▸ hd)
              rw [(bihomSliceModule I_bihom hI k_seg 0 0).proj_of_mem
                ((segreQuotToBihomSlice k_seg I_bihom hI).map_piece d (M₁.proj_mem _ _))]
              simp [Ne.symm hdne]
          rw [← h2, hfx]
          have hp := (bihomSliceModule I_bihom hI k_seg 0 0).proj_of_mem hy (d' := n + m')
          simpa using hp
        change x ∈ M₁.piece (n + m')
        rw [← hproj_eq]
        exact M₁.proj_mem (n + m') x }
  let e2 : CechH i ((gradedQuotient (GradedSModule.polyModule ℂ (weightedSegreDim N M k_seg)) I_proj hI_proj).twist m') ≃ₗ[ℂ]
      CechH i ((bihomSliceModule I_bihom hI k_seg 0 0).twist m') :=
    cechHEquivOfIso f2 g2 (fun y => e_lin.apply_symm_apply y) (fun x => e_lin.symm_apply_apply x) i
  exact ⟨e1.trans e2.symm⟩

/-- **Exact Diagonal Segre Identification (`bihomEulerChar_diag_eq`):**
For the standard Segre embedding `k_seg = 1` (`O_{ℙ^{N₁}}(1) = O(1, 1) = A - E`), along the
diagonal `(m', -m')` (bidegree `(m', m')`), `bihomEulerChar` agrees with `eulerChar` of
`projSubschemeVariety (Ideal.comap (weightedSegreEmb N M 1) I_bihom)`. -/
theorem bihomEulerChar_diag_eq (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (m' : ℤ) :
    bihomEulerChar (le_refl 1) I_bihom hI m' m' =
      eulerChar ((projSubschemeVariety
        (Ideal.comap (weightedSegreEmb N M 1).toRingHom I_bihom)
        (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI 1) d).complex m') := by
  simpa using bihomEulerChar_segre_eq (le_refl 1) I_bihom hI d m'

end BihomSliceModule

/-! ### Section 2: Bihomogeneous Hyperplane Section SES & Saturation Invariance -/

section BihomSectionSES

variable {N M : ℕ}

/-- Multiplication by a bihomogeneous polynomial `F` of bidegree `(α, β)` as a degree-0
`GradedSHom : bihomSliceModule I hI k_seg (p - α) (q - β) → bihomSliceModule I hI k_seg p q`. -/
def bihomMulF (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg α β : ℕ) (F : BihomRing N M) (hF : IsBihomogeneous F α β) (p q : ℤ) :
    GradedSHom (bihomSliceModule I hI k_seg (p - (α : ℤ)) (q - (β : ℤ)))
      (bihomSliceModule I hI k_seg p q) where
  toLinearMap := {
    toFun := fun x => ⟨Ideal.Quotient.mk I F * x.1, fun d₁ d₂ hne => by
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      rw [← hG, ← map_mul, bihomQuotProj_mk, bihomComponent_mul_of_isBihomogeneous hF] at hne
      split_ifs at hne with hle
      · have hne' : bihomQuotProj I hI (d₁ - α) (d₂ - β) x.1 ≠ 0 := by
          intro h0
          rw [← hG, bihomQuotProj_mk] at h0
          rw [map_mul, h0, mul_zero] at hne
          exact hne rfl
        rcases x.2 (d₁ - α) (d₂ - β) hne' with ⟨n, hn1, hn2⟩
        refine ⟨n, ?_, ?_⟩
        · have : ((d₁ - α : ℕ) : ℤ) = (d₁ : ℤ) - (α : ℤ) := Int.ofNat_sub hle.1
          omega
        · have : ((d₂ - β : ℕ) : ℤ) = (d₂ : ℤ) - (β : ℤ) := Int.ofNat_sub hle.2
          omega
      · exact absurd (map_zero _) hne⟩
    map_add' := fun x y => Subtype.ext (mul_add _ x.1 y.1)
    map_smul' := fun P x => by
      apply Subtype.ext
      change Ideal.Quotient.mk I F * (Ideal.Quotient.mk I (weightedSegreEmb N M k_seg P) * x.1) =
        Ideal.Quotient.mk I (weightedSegreEmb N M k_seg P) * (Ideal.Quotient.mk I F * x.1)
      ring
  }
  map_piece := fun n {x} hx => by
    change Ideal.Quotient.mk I F * x.1 ∈ bihomQuotPiece I hI (p + n * (k_seg : ℤ)) (q + n)
    have h1 := mul_mem_bihomQuotPiece hF hx
    have heq1 : p - (α : ℤ) + n * (k_seg : ℤ) + (α : ℤ) = p + n * (k_seg : ℤ) := by ring
    have heq2 : q - (β : ℤ) + n + (β : ℤ) = q + n := by ring
    rwa [heq1, heq2] at h1

lemma bihomMulF_injective (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg α β : ℕ) (F : BihomRing N M) (hF : IsBihomogeneous F α β)
    (hnzd : ∀ x : BihomRing N M ⧸ I, Ideal.Quotient.mk I F * x = 0 → x = 0) (p q : ℤ) :
    Function.Injective (bihomMulF I hI k_seg α β F hF p q) := by
  intro x y hxy
  have hval : Ideal.Quotient.mk I F * (x.1 - y.1) = 0 := by
    rw [mul_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
  exact Subtype.ext (sub_eq_zero.mp (hnzd (x.1 - y.1) hval))

/-- Canonical quotient map `bihomSliceModule I hI k_seg p q ↠ bihomSliceModule (I ⊔ ⟨F⟩) hJ k_seg p q`. -/
def bihomQuotMap (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg α β : ℕ) (F : BihomRing N M) (hF : IsBihomogeneous F α β) (p q : ℤ) :
    GradedSHom (bihomSliceModule I hI k_seg p q)
      (bihomSliceModule (I ⊔ Ideal.span {F})
        (isBihomogeneousIdeal_sup_span_singleton I hI hF) k_seg p q) where
  toLinearMap := {
    toFun := fun x =>
      ⟨Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F}) x.1, fun d₁ d₂ hne => by
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        have hne' : bihomQuotProj I hI d₁ d₂ x.1 ≠ 0 := by
          intro h0
          rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
          rw [← hG] at hne
          change bihomQuotProj (I ⊔ Ideal.span {F}) _ d₁ d₂ (Ideal.Quotient.mk (I ⊔ Ideal.span {F}) G) ≠ 0 at hne
          rw [bihomQuotProj_mk] at hne
          exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_sup_left h0))
        exact x.2 d₁ d₂ hne'⟩
    map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.factor _) x.1 y.1)
    map_smul' := fun P x => by
      apply Subtype.ext
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      change Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F})
          (Ideal.Quotient.mk I (weightedSegreEmb N M k_seg P) * x.1) =
        Ideal.Quotient.mk (I ⊔ Ideal.span {F}) (weightedSegreEmb N M k_seg P) *
          Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F}) x.1
      rw [← hG, ← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul]
  }
  map_piece := fun n {x} hx => by
    change Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F}) x.1 ∈
      bihomQuotPiece (I ⊔ Ideal.span {F}) (isBihomogeneousIdeal_sup_span_singleton I hI hF)
        (p + n * (k_seg : ℤ)) (q + n)
    refine ⟨fun h => ?_, fun h => by rw [hx.2 h, map_zero]⟩
    rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
    have hproj := hx.1 h
    rw [← hG, bihomQuotProj_mk] at hproj
    have hdiff : bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G ∈ I :=
      (Ideal.Quotient.eq).mp hproj
    rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
    exact (Ideal.Quotient.eq).mpr (Ideal.mem_sup_left hdiff)

lemma bihomQuotMap_surjective (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg α β : ℕ) (F : BihomRing N M) (hF : IsBihomogeneous F α β) (p q : ℤ) :
    Function.Surjective (bihomQuotMap I hI k_seg α β F hF p q) := by
  let hJ := isBihomogeneousIdeal_sup_span_singleton I hI hF
  intro y
  let M_J := bihomSliceModule (I ⊔ Ideal.span {F}) hJ k_seg p q
  have hpiece : ∀ n : ℤ, ∃ x, bihomQuotMap I hI k_seg α β F hF p q x = M_J.proj n y := by
    intro n
    by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
    · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
      let Gc := bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
      refine ⟨⟨Ideal.Quotient.mk I Gc, fun d₁ d₂ hne => by
        rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
        split_ifs at hne with heq
        · exact ⟨n, by omega, by omega⟩
        · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
      let y' : bihomSliceSubmodule (I ⊔ Ideal.span {F}) hJ k_seg p q := y
      change Ideal.Quotient.mk (I ⊔ Ideal.span {F}) Gc =
        (bihomSliceProjFun (I ⊔ Ideal.span {F}) hJ k_seg p q n y').1
      rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG, bihomQuotProj_mk]
    · refine ⟨0, Subtype.ext ?_⟩
      let y' : bihomSliceSubmodule (I ⊔ Ideal.span {F}) hJ k_seg p q := y
      change (0 : BihomRing N M ⧸ (I ⊔ Ideal.span {F})) =
        (bihomSliceProjFun (I ⊔ Ideal.span {F}) hJ k_seg p q n y').1
      rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
  choose f hf using hpiece
  refine ⟨∑ n ∈ (M_J.proj_support y).toFinset, f n, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← M_J.sum_proj y (M_J.proj_support y).toFinset
    (fun _ hn => (M_J.proj_support y).mem_toFinset.mpr hn)]
  refine Finset.sum_congr rfl fun n _ => hf n

lemma bihom_section_graded_exact (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I)
    (k_seg α β : ℕ) (F : BihomRing N M) (hF : IsBihomogeneous F α β) (p q : ℤ)
    (x : (bihomSliceModule I hI k_seg p q).carrier) :
    bihomQuotMap I hI k_seg α β F hF p q x = 0 ↔
      ∃ y, bihomMulF I hI k_seg α β F hF p q y = x := by
  let hJ := isBihomogeneousIdeal_sup_span_singleton I hI hF
  constructor
  · intro hx
    let M_I := bihomSliceModule I hI k_seg p q
    have hpiece : ∀ n : ℤ, ∃ y, bihomMulF I hI k_seg α β F hF p q y = M_I.proj n x := by
      intro n
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
      · rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        have hG_mem : G ∈ I ⊔ Ideal.span {F} := by
          have hv : Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F}) x.1 = 0 :=
            congrArg Subtype.val hx
          rw [← hG, Ideal.Quotient.factor_mk] at hv
          exact (Ideal.Quotient.eq_zero_iff_mem).mp hv
        let r := (p + n * (k_seg : ℤ)).toNat
        let s := (q + n).toNat
        have hGc_mem : bihomComponent r s G ∈ I ⊔ Ideal.span {F} := hJ G hG_mem r s
        rcases Submodule.mem_sup.mp hGc_mem with ⟨G₁, hG₁, G₂, hG₂, hsum⟩
        rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
        have hcomp := congrArg (bihomComponent r s) hsum.symm
        rw [bihomComponent_bihomComponent, ite_eq_left_iff.mpr (fun h' => absurd ⟨rfl, rfl⟩ h'),
          bihomComponent_add, bihomComponent_mul_of_isBihomogeneous hF] at hcomp
        by_cases hle : α ≤ r ∧ β ≤ s
        · rw [ite_eq_left_iff.mpr (fun h' => absurd hle h')] at hcomp
          let Hc := bihomComponent (r - α) (s - β) H
          refine ⟨⟨Ideal.Quotient.mk I Hc, fun d₁ d₂ hne => by
            rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
            split_ifs at hne with heq
            · exact ⟨n, by omega, by omega⟩
            · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
          let x' : bihomSliceSubmodule I hI k_seg p q := x
          change Ideal.Quotient.mk I F * Ideal.Quotient.mk I Hc =
            (bihomSliceProjFun I hI k_seg p q n x').1
          rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG,
            bihomQuotProj_mk, ← map_mul]
          apply (Ideal.Quotient.eq).mpr
          have hdiff : F * Hc - bihomComponent r s G = -bihomComponent r s G₁ := by
            rw [hcomp]; ring
          rw [hdiff]
          exact I.neg_mem (hI G₁ hG₁ r s)
        · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hle), add_zero] at hcomp
          refine ⟨0, Subtype.ext ?_⟩
          let x' : bihomSliceSubmodule I hI k_seg p q := x
          change Ideal.Quotient.mk I F * 0 = (bihomSliceProjFun I hI k_seg p q n x').1
          rw [mul_zero, bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG,
            bihomQuotProj_mk]
          symm
          rw [Ideal.Quotient.eq_zero_iff_mem, hcomp]
          exact hI G₁ hG₁ r s
      · refine ⟨0, Subtype.ext ?_⟩
        let x' : bihomSliceSubmodule I hI k_seg p q := x
        change Ideal.Quotient.mk I F * 0 = (bihomSliceProjFun I hI k_seg p q n x').1
        rw [mul_zero, bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    choose f hf using hpiece
    refine ⟨∑ n ∈ (M_I.proj_support x).toFinset, f n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M_I.sum_proj x (M_I.proj_support x).toFinset
      (fun _ hn => (M_I.proj_support x).mem_toFinset.mpr hn)]
    refine Finset.sum_congr rfl fun n _ => hf n
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    rcases Ideal.Quotient.mk_surjective y.1 with ⟨H, hH⟩
    change Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ Ideal.span {F})
      (Ideal.Quotient.mk I F * y.1) = 0
    rw [← hH]
    rw [← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨H, rfl⟩)

/-- **Bihomogeneous Section Euler Characteristic Difference Identity (`bihomEulerChar_sub_of_nzd`):**
For ANY bihomogeneous non-zerodivisor `F` of bidegree `(α, β)` on `BihomRing N M ⧸ I_bihom`:
`bihomEulerChar (I_bihom ⊔ ⟨F⟩) p q = bihomEulerChar I_bihom p q - bihomEulerChar I_bihom (p - α) (q - β)`. -/
theorem bihomEulerChar_sub_of_nzd {k_seg α β : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (F : BihomRing N M) (hF : IsBihomogeneous F α β)
    (hnzd : ∀ x : BihomRing N M ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0)
    (p q : ℤ) :
    bihomEulerChar hk_seg (I_bihom ⊔ Ideal.span {F})
      (isBihomogeneousIdeal_sup_span_singleton I_bihom hI hF) p q =
    bihomEulerChar hk_seg I_bihom hI p q -
      bihomEulerChar hk_seg I_bihom hI (p - (α : ℤ)) (q - (β : ℤ)) := by
  let hJ := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hF
  let M_A := bihomSliceModule I_bihom hI k_seg (p - (α : ℤ)) (q - (β : ℤ))
  let M_B := bihomSliceModule I_bihom hI k_seg p q
  let M_C := bihomSliceModule (I_bihom ⊔ Ideal.span {F}) hJ k_seg p q
  have hfinA : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M_A.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI (p - (α : ℤ)) (q - (β : ℤ))
  have hfinB : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M_B.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI p q
  have hfinC : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M_C.carrier :=
    bihomSliceModule_finite hk_seg (I_bihom ⊔ Ideal.span {F}) hJ p q
  have hbcA : ∀ i : Fin (weightedSegreDim N M k_seg + 1),
      Module.Finite ℂ (bcCohom (cechBoundedComplex M_A) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_A i).symm
  have hbcB : ∀ i : Fin (weightedSegreDim N M k_seg + 1),
      Module.Finite ℂ (bcCohom (cechBoundedComplex M_B) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_B i).symm
  let cses := cechBoundedComplexSES
    (bihomMulF I_bihom hI k_seg α β F hF p q)
    (bihomQuotMap I_bihom hI k_seg α β F hF p q)
    (bihomMulF_injective I_bihom hI k_seg α β F hF hnzd p q)
    (bihomQuotMap_surjective I_bihom hI k_seg α β F hF p q)
    (bihom_section_graded_exact I_bihom hI k_seg α β F hF p q)
  rcases exists_fd_quasiIso_subcomplex_ses cses with
    ⟨UB, hUB_fin, hUB_closed, hUA_fin, hUC_fin, hUA_closed, hUC_closed,
      ⟨ses₀⟩, hA_bij, hB_bij, hC_bij⟩
  let A := subcomplexToFD (cechBoundedComplex M_A) (fun t => (UB t).comap (cses.f t)) hUA_closed
  let B := subcomplexToFD (cechBoundedComplex M_B) UB hUB_closed
  let C := subcomplexToFD (cechBoundedComplex M_C) (fun t => (UB t).map (cses.g t)) hUC_closed
  have hses : eulerChar B = eulerChar A + eulerChar C := eulerChar_ses_add ses₀
  have hχA : eulerChar A = bihomEulerChar hk_seg I_bihom hI (p - (α : ℤ)) (q - (β : ℤ)) := by
    change eulerChar A = eulerChar (projSubschemeComplex M_A)
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eA := (LinearEquiv.ofBijective _ (hA_bij i)).trans (cechBoundedComplex_cohom_equiv M_A i)
    rw [eA.finrank_eq, (projSubschemeComplex_cohom_equiv M_A i).finrank_eq]
  have hχB : eulerChar B = bihomEulerChar hk_seg I_bihom hI p q := by
    change eulerChar B = eulerChar (projSubschemeComplex M_B)
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eB := (LinearEquiv.ofBijective _ (hB_bij i)).trans (cechBoundedComplex_cohom_equiv M_B i)
    rw [eB.finrank_eq, (projSubschemeComplex_cohom_equiv M_B i).finrank_eq]
  have hχC : eulerChar C = bihomEulerChar hk_seg (I_bihom ⊔ Ideal.span {F}) hJ p q := by
    change eulerChar C = eulerChar (projSubschemeComplex M_C)
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eC := (LinearEquiv.ofBijective _ (hC_bij i)).trans (cechBoundedComplex_cohom_equiv M_C i)
    rw [eC.finrank_eq, (projSubschemeComplex_cohom_equiv M_C i).finrank_eq]
  omega

/-! #### Bihomogeneous Saturation & Prime Avoidance for `(1, 0)` and `(0, 1)` Sections -/

/-- Weighted-Segre saturation of a bihomogeneous ideal `I_bihom ⊆ BihomRing N M`:
`F ∈ bihomSatIdeal k_seg I_bihom ↔ ∃ r, ∀ ν, (weightedSegreEmb (X ν)) ^ r * F ∈ I_bihom`. -/
def bihomSatIdeal (k_seg : ℕ) (I : Ideal (BihomRing N M)) : Ideal (BihomRing N M) where
  carrier := { F | ∃ r : ℕ, ∀ ν : Fin (weightedSegreDim N M k_seg + 1),
    (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ r * F ∈ I }
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := fun {F₁ F₂} ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => by
    refine ⟨r₁ + r₂, fun ν => ?_⟩
    rw [mul_add, pow_add]
    exact I.add_mem
      (by rw [mul_comm (_ ^ r₁), mul_assoc]; exact I.mul_mem_left _ (hr₁ ν))
      (by rw [mul_assoc]; exact I.mul_mem_left _ (hr₂ ν))
  smul_mem' := fun G {F} ⟨r, hr⟩ => by
    refine ⟨r, fun ν => ?_⟩
    change (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ r * (G * F) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left G (hr ν)

lemma le_bihomSatIdeal (k_seg : ℕ) (I : Ideal (BihomRing N M)) : I ≤ bihomSatIdeal k_seg I :=
  fun F hF => ⟨0, fun _ => by simpa using hF⟩

theorem bihomSatIdeal_isBihomogeneousIdeal (k_seg : ℕ)
    (I : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I) :
    IsBihomogeneousIdeal (bihomSatIdeal k_seg I) := by
  intro F ⟨r, hr⟩ d₁ d₂
  refine ⟨r, fun ν => ?_⟩
  have hXν : IsBihomogeneous ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ r) (r * k_seg) r := by
    have h1 := (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M) (k_seg := k_seg)
      (MvPolynomial.isHomogeneous_X ℂ ν)).pow r
    simpa [Nat.mul_comm] using h1
  have hcomp := bihomComponent_mul_of_isBihomogeneous hXν F (r * k_seg + d₁) (r + d₂)
  have hle : r * k_seg ≤ r * k_seg + d₁ ∧ r ≤ r + d₂ := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  rw [ite_eq_left_iff.mpr (fun h => absurd hle h), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hcomp
  rw [← hcomp]
  exact hI _ (hr ν) (r * k_seg + d₁) (r + d₂)

/-- Pullback of `bihomSatIdeal k_seg I` along `weightedSegreEmb N M k_seg` is `satIdeal (comap φ I)`. -/
theorem comap_bihomSatIdeal_eq_satIdeal (k_seg : ℕ) (I : Ideal (BihomRing N M)) :
    Ideal.comap (weightedSegreEmb N M k_seg).toRingHom (bihomSatIdeal k_seg I) =
      satIdeal (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I) := by
  ext P
  constructor
  · rintro ⟨r, hr⟩ ν
    refine ⟨r, ?_⟩
    change weightedSegreEmb N M k_seg ((MvPolynomial.X ν) ^ r * P) ∈ I
    rw [map_mul, map_pow]
    exact hr ν
  · intro h
    choose r hr using h
    refine ⟨Finset.univ.sup r, fun ν => ?_⟩
    have hle : r ν ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ ν)
    have hν := hr ν
    change weightedSegreEmb N M k_seg ((MvPolynomial.X ν) ^ (r ν) * P) ∈ I at hν
    rw [map_mul, map_pow] at hν
    have hpow : (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (Finset.univ.sup r) *
        weightedSegreEmb N M k_seg P =
        (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (Finset.univ.sup r - r ν) *
          ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (r ν) *
            weightedSegreEmb N M k_seg P) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    change (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (Finset.univ.sup r) * weightedSegreEmb N M k_seg P ∈ I
    rw [hpow]
    exact I.mul_mem_left _ hν

/-- Saturation invariance of `bihomEulerChar`: replacing `I_bihom` by `bihomSatIdeal k_seg I_bihom`
preserves all Čech cohomology groups and `bihomEulerChar`. -/
theorem bihomEulerChar_bihomSatIdeal_eq {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom) (p q : ℤ) :
    bihomEulerChar hk_seg (bihomSatIdeal k_seg I_bihom)
      (bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI) p q =
    bihomEulerChar hk_seg I_bihom hI p q := by
  let I_sat := bihomSatIdeal k_seg I_bihom
  let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
  let M₁ := bihomSliceModule I_bihom hI k_seg p q
  let M₂ := bihomSliceModule I_sat hI_sat k_seg p q
  have hfin1 : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M₁.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI p q
  have hfin2 : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M₂.carrier :=
    bihomSliceModule_finite hk_seg I_sat hI_sat p q
  let π : GradedSHom M₁ M₂ := {
    toLinearMap := {
      toFun := fun x =>
        ⟨Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1, fun d₁ d₂ hne => by
          rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
          have hne' : bihomQuotProj I_bihom hI d₁ d₂ x.1 ≠ 0 := by
            intro h0
            rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
            rw [← hG] at hne
            change bihomQuotProj I_sat hI_sat d₁ d₂ (Ideal.Quotient.mk I_sat G) ≠ 0 at hne
            rw [bihomQuotProj_mk] at hne
            exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (le_bihomSatIdeal k_seg I_bihom h0))
          exact x.2 d₁ d₂ hne'⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun P x => by
        apply Subtype.ext
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
            (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P) * x.1) =
          Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg P) *
            Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1
        rw [← hG, ← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul]
    }
    map_piece := fun n {x} hx => by
      change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1 ∈
        bihomQuotPiece I_sat hI_sat (p + n * (k_seg : ℤ)) (q + n)
      refine ⟨fun h => ?_, fun h => by rw [hx.2 h, map_zero]⟩
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      have hproj := hx.1 h
      rw [← hG, bihomQuotProj_mk] at hproj
      have hdiff : bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G ∈ I_bihom :=
        (Ideal.Quotient.eq).mp hproj
      rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
      exact (Ideal.Quotient.eq).mpr (le_bihomSatIdeal k_seg I_bihom hdiff)
  }
  have hπ_surj : Function.Surjective π := by
    intro y
    have hpiece : ∀ n : ℤ, ∃ x, π x = M₂.proj n y := by
      intro n
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
      · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
        let Gc := bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
        refine ⟨⟨Ideal.Quotient.mk I_bihom Gc, fun d₁ d₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · exact ⟨n, by omega, by omega⟩
          · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q := y
        change Ideal.Quotient.mk I_sat Gc = (bihomSliceProjFun I_sat hI_sat k_seg p q n y').1
        rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG, bihomQuotProj_mk]
      · refine ⟨0, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q := y
        change (0 : BihomRing N M ⧸ I_sat) = (bihomSliceProjFun I_sat hI_sat k_seg p q n y').1
        rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    choose f hf using hpiece
    refine ⟨∑ n ∈ (M₂.proj_support y).toFinset, f n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M₂.sum_proj y (M₂.proj_support y).toFinset
      (fun _ hn => (M₂.proj_support y).mem_toFinset.mpr hn)]
    refine Finset.sum_congr rfl fun n _ => hf n
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim N M k_seg) s),
      Function.Bijective (LocDegZero.map π σ) := by
    intro s σ
    refine ⟨?_, locDegZero_map_surjective π hπ_surj σ⟩
    intro x y hxy
    have hzero : LocDegZero.map π σ (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    rcases (x - y).prop with ⟨k, m, hm_piece, hval⟩
    have hmap_val : LocDegZero.mapLoc π σ (x - y).val = 0 := congrArg LocDegZero.val hzero
    rw [hval, LocDegZero.mapLoc_mk] at hmap_val
    have hmk0 : LocalizedModule.mk (π m) (simplexPow ℂ σ k) =
        (LocalizedModule.mk 0 1 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M₂.carrier) := by
      simpa using hmap_val
    rw [LocalizedModule.mk_eq] at hmk0
    rcases hmk0 with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    simp only [smul_zero, one_smul] at ht
    have hpow_mem : Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
        ((simplexProd ℂ σ) ^ t • m).1 = 0 := by
      have h1 : (π ((simplexProd ℂ σ) ^ t • m)).1 = 0 := by
        rw [map_smul]
        exact congrArg Subtype.val ht
      exact h1
    rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
    have hG_sat : (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G ∈ I_sat := by
      have h1 : Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
          (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg ((simplexProd ℂ σ) ^ t)) *
            Ideal.Quotient.mk I_bihom G) = 0 := by
        rw [hG]; exact hpow_mem
      rw [← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, map_pow] at h1
      exact h1
    rcases hG_sat with ⟨r, hr⟩
    have hprod_div : ∃ Q : PolyRing ℂ (weightedSegreDim N M k_seg),
        simplexProd ℂ σ = MvPolynomial.X (σ 0) * Q := by
      refine ⟨∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ j), ?_⟩
      unfold simplexProd
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (s + 1) => (MvPolynomial.X (σ j) : PolyRing ℂ _))
        (Finset.mem_univ 0)]
    rcases hprod_div with ⟨Q, hQ⟩
    have hkill : (simplexProd ℂ σ) ^ (r + t) • m = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg ((simplexProd ℂ σ) ^ (r + t))) * m.1 = 0
      rw [← hG, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_add, map_mul, map_pow, map_pow]
      have heq : (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ r *
          (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G =
          (weightedSegreEmb N M k_seg Q) ^ r *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X (σ 0))) ^ r *
              ((weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G)) := by
        rw [hQ, map_mul, mul_pow]; ring
      rw [heq]
      exact I_bihom.mul_mem_left _ (hr (σ 0))
    apply LocDegZero.ext
    rw [hval]
    change LocalizedModule.mk m (simplexPow ℂ σ k) = (0 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M₁.carrier)
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd ℂ σ))]
    rw [LocalizedModule.mk_eq]
    exact ⟨simplexPow ℂ σ (r + t), by simp [simplexPow]; exact hkill⟩
  symm
  change eulerChar (projSubschemeComplex M₁) = eulerChar (projSubschemeComplex M₂)
  apply eulerChar_projSubschemeComplex_eq_of_cechHEquiv
  intro i
  -- `cechMap π s` is bijective for every `s`, hence `cechHMap π i` is bijective!
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap π s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map π σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  have hH_bij : Function.Bijective (cechHMap π i) := by
    cases hi : (i : ℕ) with
    | zero =>
      constructor
      · intro x y hxy
        exact Subtype.ext ((hcm_bij 0).1 (congrArg Subtype.val hxy))
      · intro y
        rcases (hcm_bij 0).2 y.1 with ⟨c, hc⟩
        have hcoc : cechDiff M₁ 0 c = 0 := by
          apply (hcm_bij 1).1
          rw [cechMap_cechDiff, hc, y.2, map_zero]
        exact ⟨⟨c, hcoc⟩, Subtype.ext hc⟩
    | succ q' =>
      constructor
      · intro x y hxy
        induction x using cechH_succ_ind with
        | h cx =>
        induction y using cechH_succ_ind with
        | h cy =>
        rw [cechHMap_succ_mk, cechHMap_succ_mk, cechHMk_eq_mk] at hxy
        rw [cechHMk_eq_mk]
        rcases hxy with ⟨b, hb⟩
        rcases (hcm_bij q').2 b with ⟨a, ha⟩
        refine ⟨a, (hcm_bij (q' + 1)).1 ?_⟩
        rw [cechMap_cechDiff, ha, hb, map_sub]
        rfl
      · intro y
        induction y using cechH_succ_ind with
        | h cy =>
        rcases (hcm_bij (q' + 1)).2 cy.1 with ⟨c, hc⟩
        have hcoc : cechDiff M₁ (q' + 1) c = 0 := by
          apply (hcm_bij (q' + 2)).1
          rw [cechMap_cechDiff, hc, cy.2, map_zero]
        exact ⟨cechHMk ⟨c, hcoc⟩, by rw [cechHMap_succ_mk]; congr 1; exact Subtype.ext hc⟩
  exact ⟨LinearEquiv.ofBijective (cechHMap π i) hH_bij⟩

/-- If `I_bihom = ⊤`, then `bihomEulerChar` vanishes identically. -/
lemma bihomEulerChar_eq_zero_of_eq_top {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (htop : I_bihom = ⊤) (p q : ℤ) :
    bihomEulerChar hk_seg I_bihom hI p q = 0 := by
  let M_mod := bihomSliceModule I_bihom hI k_seg p q
  have hfin : Module.Finite (PolyRing ℂ (weightedSegreDim N M k_seg)) M_mod.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI p q
  have hsub_quot : Subsingleton (BihomRing N M ⧸ I_bihom) := by
    subst htop; infer_instance
  have hsub_M : Subsingleton M_mod.carrier :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  change eulerChar (projSubschemeComplex M_mod) = 0
  rw [eulerChar_eq_cohom_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hloc_sub : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim N M k_seg) s),
      Subsingleton (LocDegZero M_mod σ) := fun s σ =>
    ⟨fun a b => LocDegZero.ext (by
      rcases a.prop with ⟨k₁, m₁, _, ha⟩
      rcases b.prop with ⟨k₂, m₂, _, hb⟩
      rw [ha, hb, Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0,
        LocalizedModule.zero_mk, LocalizedModule.zero_mk])⟩
  have hcc_sub : ∀ s : ℕ, Subsingleton (CechCochain M_mod s) := fun s =>
    ⟨fun c₁ c₂ => funext fun σ => Subsingleton.elim (c₁ σ) (c₂ σ)⟩
  have hH_sub : Subsingleton (CechH i M_mod) := by
    cases hi : (i : ℕ) with
    | zero =>
      have := hcc_sub 0
      exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    | succ q' =>
      have := hcc_sub (q' + 1)
      exact ⟨fun a b => by
        induction a using cechH_succ_ind with
        | h ca =>
        induction b using cechH_succ_ind with
        | h cb =>
        congr 1; exact Subtype.ext (Subsingleton.elim ca.1 cb.1)⟩
  have hcohom_sub : Subsingleton (cohom (projSubschemeComplex M_mod) i) :=
    (projSubschemeComplex_cohom_equiv M_mod i).toEquiv.subsingleton
  have h0 : Module.finrank ℂ (cohom (projSubschemeComplex M_mod) i) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [h0]

/-- No associated prime of `BihomRing N M ⧸ bihomSatIdeal k_seg I` contains all `X_i` or all `Y_j`. -/
lemma bihomSatIdeal_no_X_or_Y_associatedPrime {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M)) (P : Ideal (BihomRing N M ⧸ bihomSatIdeal k_seg I))
    (hP : P ∈ associatedPrimes (BihomRing N M ⧸ bihomSatIdeal k_seg I)
      (BihomRing N M ⧸ bihomSatIdeal k_seg I)) :
    (∃ i : Fin (N + 1), Ideal.Quotient.mk (bihomSatIdeal k_seg I) (MvPolynomial.X (Sum.inl i)) ∉ P) ∧
    (∃ j : Fin (M + 1), Ideal.Quotient.mk (bihomSatIdeal k_seg I) (MvPolynomial.X (Sum.inr j)) ∉ P) := by
  let I_sat := bihomSatIdeal k_seg I
  rcases hP.2 with ⟨x, hx⟩
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0] at hx
    have htop : P = ⊤ := by
      rw [hx, eq_top_iff]
      intro a _
      exact ⟨1, by simp [Submodule.mem_colon_singleton]⟩
    exact hP.1.ne_top htop
  rcases Ideal.Quotient.mk_surjective x with ⟨F, rfl⟩
  have hF_not : F ∉ I_sat := fun h => hx_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
  have hnot_all_seg : ¬ ∀ ν : Fin (weightedSegreDim N M k_seg + 1),
      Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ∈ P := by
    intro hall
    have hmul_sat : ∀ ν : Fin (weightedSegreDim N M k_seg + 1),
        ∃ (k : ℕ) (r : ℕ), ∀ μ : Fin (weightedSegreDim N M k_seg + 1),
          (weightedSegreEmb N M k_seg (MvPolynomial.X μ)) ^ r *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ k * F) ∈ I := by
      intro ν
      have hmemP := hall ν
      rw [hx] at hmemP
      rcases hmemP with ⟨k, hk⟩
      have h0 : (Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg (MvPolynomial.X ν))) ^ k *
          Ideal.Quotient.mk I_sat F = 0 := by
        simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hk
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h0
      rcases h0 with ⟨r, hr⟩
      exact ⟨k, r, hr⟩
    choose k r hr using hmul_sat
    let R : ℕ := Finset.univ.sup (fun ν => r ν + k ν)
    apply hF_not
    refine ⟨R, fun ν => ?_⟩
    have hle : r ν + k ν ≤ R := Finset.le_sup (f := fun ν => r ν + k ν) (Finset.mem_univ ν)
    have hpow : (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ R * F =
        (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (R - (r ν + k ν)) *
          ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (r ν) *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (k ν) * F)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2; omega
    rw [hpow]
    exact I.mul_mem_left _ (hr ν ν)
  push Not at hnot_all_seg
  rcases hnot_all_seg with ⟨ν, hν⟩
  let pν := weightedSegreEquiv N M k_seg ν
  have hφν : weightedSegreEmb N M k_seg (MvPolynomial.X ν) =
      xMonomial ℂ (M := M) pν.1.1 * MvPolynomial.X (Sum.inr pν.2) := by
    dsimp only [weightedSegreEmb, pν]
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, weightedSegreHom_X]
  rw [hφν, map_mul] at hν
  have hX_not : Ideal.Quotient.mk I_sat (xMonomial ℂ (M := M) pν.1.1) ∉ P :=
    fun h => hν (P.mul_mem_right _ h)
  have hY_not : Ideal.Quotient.mk I_sat (MvPolynomial.X (Sum.inr pν.2)) ∉ P :=
    fun h => hν (P.mul_mem_left _ h)
  refine ⟨?_, ⟨pν.2, hY_not⟩⟩
  by_contra hall_X
  push Not at hall_X
  apply hX_not
  have hex_i : ∃ i : Fin (N + 1), 1 ≤ pν.1.1 i := by
    by_contra h0
    push Not at h0
    have hdeg0 : pν.1.1.degree = 0 := by
      rw [Finsupp.degree_eq_sum]
      apply Finset.sum_eq_zero
      intro i _
      have := h0 i; omega
    have hdegk := pν.1.2
    omega
  rcases hex_i with ⟨i, hi⟩
  let α' : Fin (N + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i' => if i' = i then pν.1.1 i' - 1 else pν.1.1 i')
  have hfac : xMonomial ℂ (M := M) pν.1.1 =
      MvPolynomial.X (Sum.inl i) * xMonomial ℂ (M := M) α' := by
    dsimp only [xMonomial]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : ℂ)) ?_
    ext v
    cases v with
    | inl i' =>
      simp only [Finsupp.add_apply, Finsupp.single_apply, mapDomain_inl_apply_inl, Sum.inl.injEq]
      change pν.1.1 i' = (if i = i' then 1 else 0) + (if i' = i then pν.1.1 i' - 1 else pν.1.1 i')
      by_cases hii : i' = i
      · subst hii; simp; omega
      · have hii' : i ≠ i' := Ne.symm hii
        simp [hii, hii']
    | inr j' =>
      simp [Finsupp.add_apply, mapDomain_inl_apply_inr]
  rw [hfac, map_mul]
  exact P.mul_mem_right _ (hall_X i)

/-- Existence of a bidegree-`(1, 0)` non-zerodivisor `L_X` on `BihomRing N M ⧸ bihomSatIdeal k_seg I`. -/
theorem exists_bihom_nzd_10 {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M)) :
    ∃ L_X : BihomRing N M, IsBihomogeneous L_X 1 0 ∧
      (∀ x : BihomRing N M ⧸ bihomSatIdeal k_seg I,
        Ideal.Quotient.mk (bihomSatIdeal k_seg I) L_X * x = 0 → x = 0) := by
  let I_sat := bihomSatIdeal k_seg I
  let R := BihomRing N M ⧸ I_sat
  have hfin : (associatedPrimes R R).Finite := associatedPrimes.finite R R
  let V : Submodule ℂ (BihomRing N M) :=
    Submodule.span ℂ (Set.range fun i : Fin (N + 1) => (MvPolynomial.X (Sum.inl i) : BihomRing N M))
  let subOf : Ideal R → Submodule ℂ V := fun P =>
    ((Ideal.comap (Ideal.Quotient.mk I_sat) P).restrictScalars ℂ).comap V.subtype
  let finSubs : Finset (Submodule ℂ V) := hfin.toFinset.image subOf
  have hproper_sub : ∀ W ∈ finSubs, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨P, hP_mem, rfl⟩
    have hP_ass : P ∈ associatedPrimes R R := hfin.mem_toFinset.mp hP_mem
    rcases (bihomSatIdeal_no_X_or_Y_associatedPrime hk_seg I P hP_ass).1 with ⟨i, hi⟩
    intro htop
    have hXi_mem : (MvPolynomial.X (Sum.inl i) : BihomRing N M) ∈ V :=
      Submodule.subset_span ⟨i, rfl⟩
    have hmem_top : (⟨MvPolynomial.X (Sum.inl i), hXi_mem⟩ : V) ∈ subOf P := by
      rw [htop]; trivial
    exact hi hmem_top
  rcases exists_notMem_iUnion_of_infinite finSubs hproper_sub with ⟨sV, hsV⟩
  have hbihom : IsBihomogeneous sV.1 1 0 := by
    suffices h : ∀ F ∈ V, IsBihomogeneous F 1 0 from h sV.1 sV.2
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact IsBihomogeneous.X_inl i
    | zero => exact IsBihomogeneous.zero 1 0
    | add x y _ _ ihx ihy => exact ihx.add ihy
    | smul c x _ ihx => rw [MvPolynomial.smul_eq_C_mul]; exact ihx.C_mul c
  have hnzd_R : Ideal.Quotient.mk I_sat sV.1 ∈ nonZeroDivisors R := by
    by_contra hnot
    have hmem_compl : Ideal.Quotient.mk I_sat sV.1 ∈ (nonZeroDivisors R : Set R)ᶜ := hnot
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors R, Set.mem_iUnion₂] at hmem_compl
    rcases hmem_compl with ⟨P, hP_ass, hsP⟩
    have hW_mem : subOf P ∈ finSubs :=
      Finset.mem_image.mpr ⟨P, hfin.mem_toFinset.mpr hP_ass, rfl⟩
    exact hsV (subOf P) hW_mem hsP
  exact ⟨sV.1, hbihom, fun x hx => (mem_nonZeroDivisors_iff.mp hnzd_R).1 x hx⟩

/-- Existence of a bidegree-`(0, 1)` non-zerodivisor `L_Y` on `BihomRing N M ⧸ bihomSatIdeal k_seg I`. -/
theorem exists_bihom_nzd_01 {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M)) :
    ∃ L_Y : BihomRing N M, IsBihomogeneous L_Y 0 1 ∧
      (∀ x : BihomRing N M ⧸ bihomSatIdeal k_seg I,
        Ideal.Quotient.mk (bihomSatIdeal k_seg I) L_Y * x = 0 → x = 0) := by
  let I_sat := bihomSatIdeal k_seg I
  let R := BihomRing N M ⧸ I_sat
  have hfin : (associatedPrimes R R).Finite := associatedPrimes.finite R R
  let V : Submodule ℂ (BihomRing N M) :=
    Submodule.span ℂ (Set.range fun j : Fin (M + 1) => (MvPolynomial.X (Sum.inr j) : BihomRing N M))
  let subOf : Ideal R → Submodule ℂ V := fun P =>
    ((Ideal.comap (Ideal.Quotient.mk I_sat) P).restrictScalars ℂ).comap V.subtype
  let finSubs : Finset (Submodule ℂ V) := hfin.toFinset.image subOf
  have hproper_sub : ∀ W ∈ finSubs, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨P, hP_mem, rfl⟩
    have hP_ass : P ∈ associatedPrimes R R := hfin.mem_toFinset.mp hP_mem
    rcases (bihomSatIdeal_no_X_or_Y_associatedPrime hk_seg I P hP_ass).2 with ⟨j, hj⟩
    intro htop
    have hYj_mem : (MvPolynomial.X (Sum.inr j) : BihomRing N M) ∈ V :=
      Submodule.subset_span ⟨j, rfl⟩
    have hmem_top : (⟨MvPolynomial.X (Sum.inr j), hYj_mem⟩ : V) ∈ subOf P := by
      rw [htop]; trivial
    exact hj hmem_top
  rcases exists_notMem_iUnion_of_infinite finSubs hproper_sub with ⟨sV, hsV⟩
  have hbihom : IsBihomogeneous sV.1 0 1 := by
    suffices h : ∀ F ∈ V, IsBihomogeneous F 0 1 from h sV.1 sV.2
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact IsBihomogeneous.X_inr j
    | zero => exact IsBihomogeneous.zero 0 1
    | add x y _ _ ihx ihy => exact ihx.add ihy
    | smul c x _ ihx => rw [MvPolynomial.smul_eq_C_mul]; exact ihx.C_mul c
  have hnzd_R : Ideal.Quotient.mk I_sat sV.1 ∈ nonZeroDivisors R := by
    by_contra hnot
    have hmem_compl : Ideal.Quotient.mk I_sat sV.1 ∈ (nonZeroDivisors R : Set R)ᶜ := hnot
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors R, Set.mem_iUnion₂] at hmem_compl
    rcases hmem_compl with ⟨P, hP_ass, hsP⟩
    have hW_mem : subOf P ∈ finSubs :=
      Finset.mem_image.mpr ⟨P, hfin.mem_toFinset.mpr hP_ass, rfl⟩
    exact hsV (subOf P) hW_mem hsP
  exact ⟨sV.1, hbihom, fun x hx => (mem_nonZeroDivisors_iff.mp hnzd_R).1 x hx⟩

end BihomSectionSES

/-! ### Section 3: Bivariate Polynomiality (`bihomEulerChar_diff_vanish`) -/

section BivariatePolynomiality

variable {N M : ℕ}

/-- Monotonicity of `height (irrelQuotIdeal _)`: if `A ≤ irrelIdeal N'`, `B ≤ irrelIdeal N'`, and
every prime ideal of `PolyRing ℂ N'` containing `B` also contains `A` (in particular if `A ≤ B`
or `A.radical ≤ B.radical`), then `(irrelQuotIdeal B).height ≤ (irrelQuotIdeal A).height`. -/
lemma height_irrelQuotIdeal_le_of_prime_le {N' : ℕ} {A B : Ideal (PolyRing ℂ N')}
    (hA_le : A ≤ irrelIdeal N') (hB_le : B ≤ irrelIdeal N')
    (hprime : ∀ Q : Ideal (PolyRing ℂ N'), Q.IsPrime → B ≤ Q → A ≤ Q) :
    (irrelQuotIdeal B).height ≤ (irrelQuotIdeal A).height := by
  have hA_prime : (irrelQuotIdeal A).IsPrime := (irrelQuotIdeal_isMaximal hA_le).isPrime
  have hB_prime : (irrelQuotIdeal B).IsPrime := (irrelQuotIdeal_isMaximal hB_le).isPrime
  let liftPrime : Ideal (PolyRing ℂ N' ⧸ B) → Ideal (PolyRing ℂ N' ⧸ A) := fun q =>
    Ideal.map (Ideal.Quotient.mk A) (Ideal.comap (Ideal.Quotient.mk B) q)
  have hlift_prime : ∀ q : Ideal (PolyRing ℂ N' ⧸ B), q.IsPrime → (liftPrime q).IsPrime := by
    intro q hq
    have hcomap_prime : (Ideal.comap (Ideal.Quotient.mk B) q).IsPrime :=
      Ideal.comap_isPrime (Ideal.Quotient.mk B) q
    have hA_le_comap : A ≤ Ideal.comap (Ideal.Quotient.mk B) q :=
      hprime _ hcomap_prime (fun a ha => by
        rw [Ideal.mem_comap, (Ideal.Quotient.eq_zero_iff_mem).mpr ha]
        exact q.zero_mem)
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hlift_strict : ∀ {q₁ q₂ : Ideal (PolyRing ℂ N' ⧸ B)},
      q₁.IsPrime → q₂.IsPrime → q₁ < q₂ → liftPrime q₁ < liftPrime q₂ := by
    intro q₁ q₂ hq₁ hq₂ hlt
    have hcomap₁ : (Ideal.comap (Ideal.Quotient.mk B) q₁).IsPrime :=
      Ideal.comap_isPrime (Ideal.Quotient.mk B) q₁
    have hA₁ : A ≤ Ideal.comap (Ideal.Quotient.mk B) q₁ :=
      hprime _ hcomap₁ (fun a ha => by
        rw [Ideal.mem_comap, (Ideal.Quotient.eq_zero_iff_mem).mpr ha]; exact q₁.zero_mem)
    have hle : liftPrime q₁ ≤ liftPrime q₂ := Ideal.map_mono (Ideal.comap_mono hlt.le)
    refine lt_of_le_of_ne hle fun heq => hlt.ne (le_antisymm hlt.le ?_)
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have hp2 : Ideal.Quotient.mk A p ∈ liftPrime q₂ := Ideal.mem_map_of_mem _ hx
    rw [← heq] at hp2
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hp2
    rcases hp2 with ⟨p', hp', hpp'⟩
    have hdiff : p' - p ∈ A := (Ideal.Quotient.eq).mp hpp'
    have hdiff_q1 : p' - p ∈ Ideal.comap (Ideal.Quotient.mk B) q₁ := hA₁ hdiff
    have hp_mem : p ∈ Ideal.comap (Ideal.Quotient.mk B) q₁ := by
      have : p = p' - (p' - p) := by ring
      rw [this]
      exact (Ideal.comap (Ideal.Quotient.mk B) q₁).sub_mem hp' hdiff_q1
    exact hp_mem
  have hlift_le_irrel : ∀ q : Ideal (PolyRing ℂ N' ⧸ B),
      q ≤ irrelQuotIdeal B → liftPrime q ≤ irrelQuotIdeal A := by
    intro q hq
    refine Ideal.map_mono ?_
    intro p hp
    have h1 : Ideal.Quotient.mk B p ∈ irrelQuotIdeal B := hq hp
    rw [irrelQuotIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    rcases h1 with ⟨p', hp', hpp'⟩
    have hdiff : p' - p ∈ B := (Ideal.Quotient.eq).mp hpp'
    have : p = p' - (p' - p) := by ring
    rw [this]
    exact (irrelIdeal N').sub_mem hp' (hB_le hdiff)
  let isoB := IsLocalization.AtPrime.orderIsoOfPrime
    (Localization.AtPrime (irrelQuotIdeal B)) (irrelQuotIdeal B)
  let isoA := IsLocalization.AtPrime.orderIsoOfPrime
    (Localization.AtPrime (irrelQuotIdeal A)) (irrelQuotIdeal A)
  let f : PrimeSpectrum (Localization.AtPrime (irrelQuotIdeal B)) →
      PrimeSpectrum (Localization.AtPrime (irrelQuotIdeal A)) := fun P =>
    let imgB := isoB ⟨P.asIdeal, P.isPrime⟩
    let imgA := isoA.symm ⟨liftPrime imgB.1, hlift_prime imgB.1 imgB.2.1, hlift_le_irrel imgB.1 imgB.2.2⟩
    ⟨imgA.1, imgA.2⟩
  have hf_strict : StrictMono f := by
    intro P₁ P₂ hlt
    have h1 : isoB ⟨P₁.asIdeal, P₁.isPrime⟩ < isoB ⟨P₂.asIdeal, P₂.isPrime⟩ :=
      isoB.strictMono hlt
    have h2 : liftPrime (isoB ⟨P₁.asIdeal, P₁.isPrime⟩).1 <
        liftPrime (isoB ⟨P₂.asIdeal, P₂.isPrime⟩).1 :=
      hlift_strict (isoB ⟨P₁.asIdeal, P₁.isPrime⟩).2.1 (isoB ⟨P₂.asIdeal, P₂.isPrime⟩).2.1 h1
    exact isoA.symm.strictMono h2
  have hdim_le :
      ringKrullDim (Localization.AtPrime (irrelQuotIdeal B)) ≤
      ringKrullDim (Localization.AtPrime (irrelQuotIdeal A)) :=
    Order.krullDim_le_of_strictMono f hf_strict
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (irrelQuotIdeal B)
      (Localization.AtPrime (irrelQuotIdeal B)),
    IsLocalization.AtPrime.ringKrullDim_eq_height (irrelQuotIdeal A)
      (Localization.AtPrime (irrelQuotIdeal A))] at hdim_le
  exact WithBot.coe_le_coe.mp hdim_le

lemma bivFwdDiffIter_succ_right (i j : ℕ) (f : ℤ → ℤ → ℤ) :
    bivFwdDiffIter i (j + 1) f = bivFwdDiffIter i j (bivFwdDiff2 f) := by
  induction i generalizing f with
  | zero =>
    funext a b
    exact congrFun (fwdDiffIter_succ' j (f a)) b
  | succ i' ih =>
    rw [bivFwdDiffIter_succ_left, bivFwdDiffIter_succ_left, ih (bivFwdDiff1 f),
      bivFwdDiff1_bivFwdDiff2_comm]

lemma bivFwdDiffIter_shift_left (i j : ℕ) (f : ℤ → ℤ → ℤ) (a b : ℤ) :
    bivFwdDiffIter i j (fun p q => f (p + 1) q) a b = bivFwdDiffIter i j f (a + 1) b := by
  induction i generalizing f a b with
  | zero => rfl
  | succ i' ihi =>
    rw [bivFwdDiffIter_succ_left, bivFwdDiffIter_succ_left]
    exact ihi (bivFwdDiff1 f) a b

lemma bivFwdDiffIter_shift_right (i j : ℕ) (f : ℤ → ℤ → ℤ) (a b : ℤ) :
    bivFwdDiffIter i j (fun p q => f p (q + 1)) a b = bivFwdDiffIter i j f a (b + 1) := by
  induction i generalizing f a b with
  | zero =>
    induction j generalizing f a b with
    | zero => rfl
    | succ j' ihj =>
      rw [bivFwdDiffIter_succ_right, bivFwdDiffIter_succ_right]
      exact ihj (bivFwdDiff2 f) a b
  | succ i' ihi =>
    rw [bivFwdDiffIter_succ_left, bivFwdDiffIter_succ_left]
    exact ihi (bivFwdDiff1 f) a b

lemma bivFwdDiffIter_zero_fn (i j : ℕ) (a b : ℤ) :
    bivFwdDiffIter i j (fun _ _ => 0) a b = 0 := by
  induction i generalizing a b with
  | zero =>
    induction j generalizing a b with
    | zero => rfl
    | succ j' ihj =>
      rw [bivFwdDiffIter_succ_right]
      have h0 : bivFwdDiff2 (fun _ _ => 0) = (fun _ _ => 0) := by ext; simp [bivFwdDiff2]
      rw [h0]; exact ihj a b
  | succ i' ihi =>
    rw [bivFwdDiffIter_succ_left]
    have h0 : bivFwdDiff1 (fun _ _ => 0) = (fun _ _ => 0) := by ext; simp [bivFwdDiff1]
    rw [h0]; exact ihi a b

/-- Core induction for bivariate polynomiality: if `I_proj = comap φ I_bihom` is either `⊤` or has
`height (irrelQuotIdeal I_proj) ≤ d + 1`, then all `(d + 1)`-st bivariate forward differences of
`bihomEulerChar` vanish identically. -/
theorem bihomEulerChar_diff_vanish_of_height_le {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (d : ℕ) :
    ∀ (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom),
      let I_proj := Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom
      (I_proj = ⊤ ∨ (irrelQuotIdeal I_proj).height ≤ (d + 1 : ℕ)) →
      ∀ i j : ℕ, i + j = d + 1 → ∀ p q : ℤ,
        bivFwdDiffIter i j (bihomEulerChar hk_seg I_bihom hI) p q = 0 := by
  induction d with
  | zero =>
    intro I_bihom hI I_proj hht i j hij p q
    let I_sat := bihomSatIdeal k_seg I_bihom
    let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
    have hchi_eq : bihomEulerChar hk_seg I_bihom hI = bihomEulerChar hk_seg I_sat hI_sat := by
      ext a b; exact (bihomEulerChar_bihomSatIdeal_eq hk_seg I_bihom hI a b).symm
    rw [hchi_eq]
    by_cases hsat_top : I_sat = ⊤
    · have h0 : bihomEulerChar hk_seg I_sat hI_sat = fun _ _ => 0 := by
        ext a b; exact bihomEulerChar_eq_zero_of_eq_top hk_seg I_sat hI_sat hsat_top a b
      rw [h0]; exact bivFwdDiffIter_zero_fn i j p q
    · let I_proj_sat := Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_sat
      have hproj_sat_eq : I_proj_sat = satIdeal I_proj := comap_bihomSatIdeal_eq_satIdeal k_seg I_bihom
      have hI_proj_ne : I_proj ≠ ⊤ := by
        intro htop
        apply hsat_top
        rw [Ideal.eq_top_iff_one]
        have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈ I_proj := by rw [htop]; trivial
        exact le_bihomSatIdeal k_seg I_bihom (by simpa [I_proj] using h1)
      have hht_le : (irrelQuotIdeal I_proj).height ≤ 1 := by
        rcases hht with htop | hle
        · exact absurd htop hI_proj_ne
        · simpa using hle
      have hht_sat_pos : 1 ≤ (irrelQuotIdeal I_proj_sat).height := by
        have hsat_ne : I_proj_sat ≠ ⊤ := by
          intro htop
          apply hsat_top
          rw [Ideal.eq_top_iff_one]
          have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈ I_proj_sat := by rw [htop]; trivial
          simpa [I_proj_sat] using h1
        rw [hproj_sat_eq]
        exact height_pos_of_no_irrel
          (satIdeal_isGradedSubmodule I_proj (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg))
          (hproj_sat_eq ▸ hsat_ne) (satIdeal_no_irrel_associatedPrimes I_proj)
      have hI_proj_sat_ne : I_proj_sat ≠ ⊤ := by
        intro htop; apply hsat_top; rw [Ideal.eq_top_iff_one]
        have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈ I_proj_sat := by rw [htop]; trivial
        simpa [I_proj_sat] using h1
      have hht_sat_le : (irrelQuotIdeal I_proj_sat).height ≤ 1 := by
        have h1 : (irrelQuotIdeal I_proj_sat).height ≤ (irrelQuotIdeal I_proj).height :=
          height_irrelQuotIdeal_le_of_prime_le
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hI_proj_ne)
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
            (fun Q _ hQ => le_trans (hproj_sat_eq ▸ le_satIdeal I_proj) hQ)
        exact le_trans h1 hht_le
      have hht_sat_eq1 : (irrelQuotIdeal I_proj_sat).height = 1 := le_antisymm hht_sat_le hht_sat_pos
      rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
      rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
      have hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) k_seg 1 := by
        have h1 := hLX_bihom.pow k_seg
        simpa [Nat.mul_one, Nat.mul_zero] using h1.mul hLY_bihom
      rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg
        (by simpa [one_mul] using hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) (1 * k_seg) 1) with
        ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
      let P_s : PolyRing ℂ (weightedSegreDim N M k_seg) :=
        MvPolynomial.rename (weightedSegreEquiv N M k_seg).symm Q₀
      have hPs_hom : P_s.IsHomogeneous 1 := by
        dsimp only [P_s]
        rw [Q₀.as_sum, map_sum]
        apply MvPolynomial.IsHomogeneous.sum
        intro γ hγ
        rw [MvPolynomial.rename_monomial]
        apply MvPolynomial.isHomogeneous_monomial
        have hγ1 : (γ.sum fun _ k => k) = 1 := by
          have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ)
          simpa [Finsupp.weight_apply] using h1
        change ((Finsupp.mapDomain (weightedSegreEquiv N M k_seg).symm γ).sum fun _ k => k) = 1
        rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        exact hγ1
      have hφPs : weightedSegreEmb N M k_seg P_s = L_X ^ k_seg * L_Y := by
        dsimp only [weightedSegreEmb, P_s]
        rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
        have hid : (weightedSegreEquiv N M k_seg) ∘ (weightedSegreEquiv N M k_seg).symm = id := by
          funext z; simp
        rw [hid, MvPolynomial.rename_id]
        exact hQ₀_eq
      have hPs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M k_seg) ⧸ I_proj_sat, P_s • x = 0 → x = 0 := by
        intro x hx
        rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
        change Ideal.Quotient.mk I_proj_sat (P_s * A) = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
        change weightedSegreEmb N M k_seg (P_s * A) ∈ I_sat at hx
        rw [map_mul, hφPs] at hx
        have hmul0 : Ideal.Quotient.mk I_sat (L_X ^ k_seg * L_Y) *
            Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg A) = 0 := by
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
        have hLY0 : Ideal.Quotient.mk I_sat L_Y *
            Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg A) = 0 := by
          have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_sat),
              Ideal.Quotient.mk I_sat (L_X ^ r) * z = 0 → z = 0 := by
            intro r
            induction r with
            | zero => intro z hz; simpa using hz
            | succ r' ihr =>
              intro z hz
              rw [pow_succ', map_mul, mul_assoc] at hz
              exact ihr z (hLX_nzd _ hz)
          rw [map_mul, mul_assoc] at hmul0
          exact hpow_nzd k_seg _ hmul0
        change weightedSegreEmb N M k_seg A ∈ I_sat
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (hLY_nzd _ hLY0)
      have hdrop : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat + 1 =
          (irrelQuotIdeal I_proj_sat).height.toNat :=
        height_irrelQuotIdeal_sup_span_singleton
          (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg)
          hI_proj_sat_ne le_rfl hPs_hom hPs_nzd
      have hht_Ps_zero : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height = 0 := by
        have hto1 : (irrelQuotIdeal I_proj_sat).height.toNat = 1 := by rw [hht_sat_eq1]; rfl
        have hto0 : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat = 0 := by omega
        have hfin : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≠ ⊤ := by
          have hle1 : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≤ (irrelQuotIdeal I_proj_sat).height := by
            have hPs_le : I_proj_sat ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M k_seg) :=
              sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
                ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
            exact height_irrelQuotIdeal_le_of_prime_le
              (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
              hPs_le (fun _ _ hQ => le_trans le_sup_left hQ)
          rw [hht_sat_eq1] at hle1
          exact ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1
        rw [← ENat.natCast_toNat hfin, hto0]; rfl
      have hsat_Ps_top : satIdeal (I_proj_sat ⊔ Ideal.span {P_s}) = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have hPs_ne : I_proj_sat ⊔ Ideal.span {P_s} ≠ ⊤ := by
          intro htop
          have hle : I_proj_sat ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M k_seg) :=
            sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
              ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
          exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
        intro ν
        rcases exists_X_pow_mem_of_height_zero
          (isGradedSubmodule_sup_span_singleton _
            (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hPs_hom)
          hPs_ne hht_Ps_zero ν with ⟨r, hr⟩
        exact ⟨r, by rw [mul_one]; exact hr⟩
      -- Helper: any bihomogeneous ideal `J` containing `I_sat` and `L_X^k_seg * L_Y` has `bihomEulerChar J = 0`.
      have hJ_zero : ∀ (J : Ideal (BihomRing N M)) (hJ : IsBihomogeneousIdeal J),
          I_sat ≤ J → L_X ^ k_seg * L_Y ∈ J → ∀ a b : ℤ, bihomEulerChar hk_seg J hJ a b = 0 := by
        intro J hJ hIJ hmem a b
        rw [← bihomEulerChar_bihomSatIdeal_eq hk_seg J hJ a b]
        apply bihomEulerChar_eq_zero_of_eq_top hk_seg
        rw [Ideal.eq_top_iff_one]
        have h1_mem : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈
            satIdeal (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J) := by
          have hle : I_proj_sat ⊔ Ideal.span {P_s} ≤
              Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J := by
            refine sup_le (Ideal.comap_mono hIJ) ?_
            rw [Ideal.span_singleton_le_iff_mem]
            change weightedSegreEmb N M k_seg P_s ∈ J
            rwa [hφPs]
          have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈
              satIdeal (I_proj_sat ⊔ Ideal.span {P_s}) := by rw [hsat_Ps_top]; trivial
          intro ν
          rcases h1 ν with ⟨r, hr⟩
          exact ⟨r, hle hr⟩
        rw [← comap_bihomSatIdeal_eq_satIdeal] at h1_mem
        simpa using h1_mem
      have hcases : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change bihomEulerChar hk_seg I_sat hI_sat (p + 1) q - bihomEulerChar hk_seg I_sat hI_sat p q = 0
        have hsub := bihomEulerChar_sub_of_nzd hk_seg I_sat hI_sat L_X hLX_bihom hLX_nzd (p + 1) q
        have hLX_mem : L_X ^ k_seg * L_Y ∈ I_sat ⊔ Ideal.span {L_X} := by
          apply Ideal.mem_sup_right
          rw [Ideal.mem_span_singleton]
          have hk1 : k_seg = 1 + (k_seg - 1) := by omega
          refine ⟨L_X ^ (k_seg - 1) * L_Y, ?_⟩
          conv_lhs => rw [hk1, pow_add, pow_one]
          ring
        have h0 := hJ_zero (I_sat ⊔ Ideal.span {L_X})
          (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLX_bihom) le_sup_left hLX_mem (p + 1) q
        rw [h0] at hsub
        have hp1 : p + 1 - ((1 : ℕ) : ℤ) = p := by omega
        have hq0 : q - ((0 : ℕ) : ℤ) = q := by omega
        rw [hp1, hq0] at hsub
        omega
      · change bihomEulerChar hk_seg I_sat hI_sat p (q + 1) - bihomEulerChar hk_seg I_sat hI_sat p q = 0
        have hsub := bihomEulerChar_sub_of_nzd hk_seg I_sat hI_sat L_Y hLY_bihom hLY_nzd p (q + 1)
        have hLY_mem : L_X ^ k_seg * L_Y ∈ I_sat ⊔ Ideal.span {L_Y} := by
          apply Ideal.mem_sup_right
          exact Ideal.mem_span_singleton.mpr ⟨L_X ^ k_seg, by ring⟩
        have h0 := hJ_zero (I_sat ⊔ Ideal.span {L_Y})
          (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLY_bihom) le_sup_left hLY_mem p (q + 1)
        rw [h0] at hsub
        have hp0 : p - ((0 : ℕ) : ℤ) = p := by omega
        have hq1 : q + 1 - ((1 : ℕ) : ℤ) = q := by omega
        rw [hp0, hq1] at hsub
        omega
  | succ d' ih =>
    intro I_bihom hI I_proj hht i j hij p q
    let I_sat := bihomSatIdeal k_seg I_bihom
    let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
    have hchi_eq : bihomEulerChar hk_seg I_bihom hI = bihomEulerChar hk_seg I_sat hI_sat := by
      ext a b; exact (bihomEulerChar_bihomSatIdeal_eq hk_seg I_bihom hI a b).symm
    rw [hchi_eq]
    by_cases hsat_top : I_sat = ⊤
    · have h0 : bihomEulerChar hk_seg I_sat hI_sat = fun _ _ => 0 := by
        ext a b; exact bihomEulerChar_eq_zero_of_eq_top hk_seg I_sat hI_sat hsat_top a b
      rw [h0]; exact bivFwdDiffIter_zero_fn i j p q
    · let I_proj_sat := Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_sat
      have hproj_sat_eq : I_proj_sat = satIdeal I_proj := comap_bihomSatIdeal_eq_satIdeal k_seg I_bihom
      have hI_proj_ne : I_proj ≠ ⊤ := by
        intro htop; apply hsat_top; rw [Ideal.eq_top_iff_one]
        have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈ I_proj := by rw [htop]; trivial
        exact le_bihomSatIdeal k_seg I_bihom (by simpa [I_proj] using h1)
      have hI_proj_sat_ne : I_proj_sat ≠ ⊤ := by
        intro htop; apply hsat_top; rw [Ideal.eq_top_iff_one]
        have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k_seg)) ∈ I_proj_sat := by rw [htop]; trivial
        simpa [I_proj_sat] using h1
      have hht_le : (irrelQuotIdeal I_proj).height ≤ (d' + 2 : ℕ) := by
        rcases hht with htop | hle
        · exact absurd htop hI_proj_ne
        · exact hle
      have hht_sat_le : (irrelQuotIdeal I_proj_sat).height ≤ (d' + 2 : ℕ) := by
        have h1 : (irrelQuotIdeal I_proj_sat).height ≤ (irrelQuotIdeal I_proj).height :=
          height_irrelQuotIdeal_le_of_prime_le
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hI_proj_ne)
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
            (fun Q _ hQ => le_trans (hproj_sat_eq ▸ le_satIdeal I_proj) hQ)
        exact le_trans h1 hht_le
      have hht_sat_fin : (irrelQuotIdeal I_proj_sat).height ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (d' + 2)) hht_sat_le
      rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
      rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
      have hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) k_seg 1 := by
        have h1 := hLX_bihom.pow k_seg
        simpa [Nat.mul_one, Nat.mul_zero] using h1.mul hLY_bihom
      rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg
        (by simpa [one_mul] using hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) (1 * k_seg) 1) with
        ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
      let P_s : PolyRing ℂ (weightedSegreDim N M k_seg) :=
        MvPolynomial.rename (weightedSegreEquiv N M k_seg).symm Q₀
      have hPs_hom : P_s.IsHomogeneous 1 := by
        dsimp only [P_s]
        rw [Q₀.as_sum, map_sum]
        apply MvPolynomial.IsHomogeneous.sum
        intro γ hγ
        rw [MvPolynomial.rename_monomial]
        apply MvPolynomial.isHomogeneous_monomial
        have hγ1 : (γ.sum fun _ k => k) = 1 := by
          have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ)
          simpa [Finsupp.weight_apply] using h1
        change ((Finsupp.mapDomain (weightedSegreEquiv N M k_seg).symm γ).sum fun _ k => k) = 1
        rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        exact hγ1
      have hφPs : weightedSegreEmb N M k_seg P_s = L_X ^ k_seg * L_Y := by
        dsimp only [weightedSegreEmb, P_s]
        rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
        have hid : (weightedSegreEquiv N M k_seg) ∘ (weightedSegreEquiv N M k_seg).symm = id := by
          funext z; simp
        rw [hid, MvPolynomial.rename_id]
        exact hQ₀_eq
      have hPs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M k_seg) ⧸ I_proj_sat, P_s • x = 0 → x = 0 := by
        intro x hx
        rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
        change Ideal.Quotient.mk I_proj_sat (P_s * A) = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
        change weightedSegreEmb N M k_seg (P_s * A) ∈ I_sat at hx
        rw [map_mul, hφPs] at hx
        have hmul0 : Ideal.Quotient.mk I_sat (L_X ^ k_seg * L_Y) *
            Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg A) = 0 := by
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
        have hLY0 : Ideal.Quotient.mk I_sat L_Y *
            Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg A) = 0 := by
          have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_sat),
              Ideal.Quotient.mk I_sat (L_X ^ r) * z = 0 → z = 0 := by
            intro r
            induction r with
            | zero => intro z hz; simpa using hz
            | succ r' ihr =>
              intro z hz
              rw [pow_succ', map_mul, mul_assoc] at hz
              exact ihr z (hLX_nzd _ hz)
          rw [map_mul, mul_assoc] at hmul0
          exact hpow_nzd k_seg _ hmul0
        change weightedSegreEmb N M k_seg A ∈ I_sat
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (hLY_nzd _ hLY0)
      have hdrop : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat + 1 =
          (irrelQuotIdeal I_proj_sat).height.toNat :=
        height_irrelQuotIdeal_sup_span_singleton
          (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg)
          hI_proj_sat_ne le_rfl hPs_hom hPs_nzd
      have hPs_le_irrel : I_proj_sat ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M k_seg) :=
        sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
          ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
      have hht_Ps_le : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≤ (d' + 1 : ℕ) := by
        have hle_sat : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≤
            (irrelQuotIdeal I_proj_sat).height :=
          height_irrelQuotIdeal_le_of_prime_le
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k_seg) hI_proj_sat_ne)
            hPs_le_irrel (fun _ _ hQ => le_trans le_sup_left hQ)
        have hfin_Ps : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≠ ⊤ :=
          ne_top_of_le_ne_top hht_sat_fin hle_sat
        have hsat_toNat : (irrelQuotIdeal I_proj_sat).height.toNat ≤ d' + 2 := by
          rw [← ENat.natCast_toNat hht_sat_fin] at hht_sat_le
          exact_mod_cast hht_sat_le
        have hPs_toNat : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat ≤ d' + 1 := by
          omega
        rw [← ENat.natCast_toNat hfin_Ps]
        exact_mod_cast hPs_toNat
      -- Helper: any bihomogeneous ideal `J` containing `I_sat` and `L_X^k_seg * L_Y` satisfies the height bound for `d'`.
      have hJ_ht : ∀ (J : Ideal (BihomRing N M)) (hJ : IsBihomogeneousIdeal J),
          I_sat ≤ J → L_X ^ k_seg * L_Y ∈ J →
          Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J = ⊤ ∨
            (irrelQuotIdeal (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J)).height ≤ (d' + 1 : ℕ) := by
        intro J hJ hIJ hmem
        by_cases htop : Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J = ⊤
        · exact Or.inl htop
        · right
          have hle : I_proj_sat ⊔ Ideal.span {P_s} ≤
              Ideal.comap (weightedSegreEmb N M k_seg).toRingHom J := by
            refine sup_le (Ideal.comap_mono hIJ) ?_
            rw [Ideal.span_singleton_le_iff_mem]
            change weightedSegreEmb N M k_seg P_s ∈ J
            rwa [hφPs]
          have h1 := height_irrelQuotIdeal_le_of_prime_le hPs_le_irrel
            (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb J hJ k_seg) htop)
            (fun _ _ hQ => le_trans hle hQ)
          exact le_trans h1 hht_Ps_le
      cases i with
      | succ i' =>
        rw [bivFwdDiffIter_succ_left]
        have hdiff1 : bivFwdDiff1 (bihomEulerChar hk_seg I_sat hI_sat) =
            fun a b => bihomEulerChar hk_seg (I_sat ⊔ Ideal.span {L_X})
              (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLX_bihom) (a + 1) b := by
          ext a b
          have hsub := bihomEulerChar_sub_of_nzd hk_seg I_sat hI_sat L_X hLX_bihom hLX_nzd (a + 1) b
          have ha1 : a + 1 - ((1 : ℕ) : ℤ) = a := by omega
          have hb0 : b - ((0 : ℕ) : ℤ) = b := by omega
          rw [ha1, hb0] at hsub
          exact hsub.symm
        rw [hdiff1, bivFwdDiffIter_shift_left]
        have hLX_mem : L_X ^ k_seg * L_Y ∈ I_sat ⊔ Ideal.span {L_X} := by
          apply Ideal.mem_sup_right
          rw [Ideal.mem_span_singleton]
          have hk1 : k_seg = 1 + (k_seg - 1) := by omega
          refine ⟨L_X ^ (k_seg - 1) * L_Y, ?_⟩
          conv_lhs => rw [hk1, pow_add, pow_one]
          ring
        exact ih (I_sat ⊔ Ideal.span {L_X})
          (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLX_bihom)
          (hJ_ht _ (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLX_bihom) le_sup_left hLX_mem) i' j (by omega) (p + 1) q
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rw [bivFwdDiffIter_succ_right]
          have hdiff2 : bivFwdDiff2 (bihomEulerChar hk_seg I_sat hI_sat) =
              fun a b => bihomEulerChar hk_seg (I_sat ⊔ Ideal.span {L_Y})
                (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLY_bihom) a (b + 1) := by
            ext a b
            have hsub := bihomEulerChar_sub_of_nzd hk_seg I_sat hI_sat L_Y hLY_bihom hLY_nzd a (b + 1)
            have ha0 : a - ((0 : ℕ) : ℤ) = a := by omega
            have hb1 : b + 1 - ((1 : ℕ) : ℤ) = b := by omega
            rw [ha0, hb1] at hsub
            exact hsub.symm
          rw [hdiff2, bivFwdDiffIter_shift_right]
          have hLY_mem : L_X ^ k_seg * L_Y ∈ I_sat ⊔ Ideal.span {L_Y} := by
            apply Ideal.mem_sup_right
            exact Ideal.mem_span_singleton.mpr ⟨L_X ^ k_seg, by ring⟩
          exact ih (I_sat ⊔ Ideal.span {L_Y})
            (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLY_bihom)
            (hJ_ht _ (isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hLY_bihom) le_sup_left hLY_mem) 0 j' (by omega) p (q + 1)

/-- **Bivariate Polynomiality (`bihomEulerChar_diff_vanish`):**
For any bihomogeneous ideal `I_bihom ⊆ BihomRing N M` with `I_proj = comap (weightedSegreEmb N M k_seg) I_bihom`
and `d = projDim I_proj`, all `(d + 1)`-st bivariate forward differences of `bihomEulerChar` vanish. -/
theorem bihomEulerChar_diff_vanish {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (i j : ℕ) (hij : i + j = projDim (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom) + 1)
    (p q : ℤ) :
    bivFwdDiffIter i j (bihomEulerChar hk_seg I_bihom hI) p q = 0 := by
  let I_proj := Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom
  apply bihomEulerChar_diff_vanish_of_height_le hk_seg (projDim I_proj) I_bihom hI _ i j hij p q
  by_cases htop : I_proj = ⊤
  · exact Or.inl htop
  · right
    have hI_le : I_proj ≤ irrelIdeal (weightedSegreDim N M k_seg) :=
      homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) htop
    have : (irrelQuotIdeal I_proj).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
    have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M k_seg)) =
        ((weightedSegreDim N M k_seg + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M k_seg) ⧸ I_proj) ≤
        ((weightedSegreDim N M k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le I_proj).trans (le_of_eq hpoly_dim)
    have hq_le : ((irrelQuotIdeal I_proj).height : WithBot ℕ∞) ≤
        ((weightedSegreDim N M k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I_proj)).trans hR_le
    have hfin : (irrelQuotIdeal I_proj).height ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
    rw [← ENat.natCast_toNat hfin]
    have hle : (irrelQuotIdeal I_proj).height.toNat ≤ projDim I_proj + 1 := by
      unfold projDim; omega
    exact_mod_cast hle

/-- Negating the second coordinate multiplies `bivFwdDiffIter i j` by `(-1)^j` and shifts `b`. -/
lemma bivFwdDiffIter_neg_second (i j : ℕ) (f : ℤ → ℤ → ℤ) (a b : ℤ) :
    bivFwdDiffIter i j (fun x y => f x (-y)) a b =
      (-1 : ℤ) ^ j * bivFwdDiffIter i j f a (-b - (j : ℤ)) := by
  induction j generalizing i f a b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
    induction i generalizing f a b with
    | zero => rfl
    | succ i' ihi =>
      rw [bivFwdDiffIter_succ_left, bivFwdDiffIter_succ_left]
      exact ihi (bivFwdDiff1 f) a b
  | succ j' ihj =>
    rw [bivFwdDiffIter_succ_right, bivFwdDiffIter_succ_right]
    have h2 : bivFwdDiff2 (fun x y => f x (-y)) =
        fun x y => -(bivFwdDiff2 f x (-(y + 1))) := by
      ext x y
      simp only [bivFwdDiff2]
      have h1 : -(y + 1) + 1 = -y := by ring
      rw [h1]; ring
    have hneg_iter : ∀ (i₀ j₀ : ℕ) (g : ℤ → ℤ → ℤ) (x y : ℤ),
        bivFwdDiffIter i₀ j₀ (fun u v => -g u v) x y = -(bivFwdDiffIter i₀ j₀ g x y) := by
      intro i₀ j₀ g
      induction i₀ generalizing j₀ g with
      | zero =>
        induction j₀ generalizing g with
        | zero => intro x y; rfl
        | succ k ihk =>
          intro x y
          rw [bivFwdDiffIter_succ_right, bivFwdDiffIter_succ_right]
          have hsub : bivFwdDiff2 (fun u v => -g u v) = fun u v => -(bivFwdDiff2 g u v) := by
            ext u v; simp [bivFwdDiff2]; ring
          rw [hsub]; exact ihk (bivFwdDiff2 g) x y
      | succ k ihk =>
        intro x y
        rw [bivFwdDiffIter_succ_left, bivFwdDiffIter_succ_left]
        have hsub : bivFwdDiff1 (fun u v => -g u v) = fun u v => -(bivFwdDiff1 g u v) := by
          ext u v; simp [bivFwdDiff1]; ring
        rw [hsub]; exact ihk j₀ (bivFwdDiff1 g) x y
    rw [h2, hneg_iter]
    have hsh := bivFwdDiffIter_shift_right i j' (fun u v => bivFwdDiff2 f u (-v)) a b
    rw [hsh, ihj i (bivFwdDiff2 f) a (b + 1)]
    have harg : -(b + 1) - (j' : ℤ) = -b - ((j' + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [harg, pow_succ]
    ring

/-- **Bivariate Polynomiality in `(a, b)` coordinates (`bihomChi_diff_vanish`):**
For `χ_biv(a, b) = bihomEulerChar hk_seg I_bihom hI a (-b)`, all `(d + 1)`-st forward differences
vanish where `d = projDim (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom)`. -/
theorem bihomChi_diff_vanish {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (i j : ℕ) (hij : i + j = projDim (Ideal.comap (weightedSegreEmb N M k_seg).toRingHom I_bihom) + 1)
    (a b : ℤ) :
    bivFwdDiffIter i j (fun x y => bihomEulerChar hk_seg I_bihom hI x (-y)) a b = 0 := by
  rw [bivFwdDiffIter_neg_second, bihomEulerChar_diff_vanish hk_seg I_bihom hI i j hij a (-b - j),
    mul_zero]

end BivariatePolynomiality

/-! ### Section 4: Ample Hyperplane Sections, Ray Sections, and Snapper–Kleiman Discharge -/

section HyperplaneAndRaySections

variable {N M : ℕ}

/-- Saturation is idempotent: `bihomSatIdeal k_seg (bihomSatIdeal k_seg I) = bihomSatIdeal k_seg I`. -/
lemma bihomSatIdeal_idem (k_seg : ℕ) (I : Ideal (BihomRing N M)) :
    bihomSatIdeal k_seg (bihomSatIdeal k_seg I) = bihomSatIdeal k_seg I := by
  apply le_antisymm
  · intro F ⟨r₁, hr₁⟩
    have h2 : ∀ ν : Fin (weightedSegreDim N M k_seg + 1),
        ∃ r₂ : ℕ, ∀ μ : Fin (weightedSegreDim N M k_seg + 1),
          (weightedSegreEmb N M k_seg (MvPolynomial.X μ)) ^ r₂ *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ r₁ * F) ∈ I :=
      fun ν => hr₁ ν
    choose r₂ hr₂ using h2
    let R := Finset.univ.sup r₂
    refine ⟨R + r₁, fun ν => ?_⟩
    have hle : r₂ ν ≤ R := Finset.le_sup (f := r₂) (Finset.mem_univ ν)
    have hpow : (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (R + r₁) * F =
        (weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (R - r₂ ν) *
          ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ (r₂ ν) *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X ν)) ^ r₁ * F)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2; omega
    rw [hpow]
    exact I.mul_mem_left _ (hr₂ ν ν)
  · exact le_bihomSatIdeal k_seg (bihomSatIdeal k_seg I)

/-- **Ample Hyperplane Section (`bihom_hyperplane_ample`):**
For any saturated bihomogeneous ideal `I_bihom ⊆ BihomRing N M` (`bihomSatIdeal k₀ I_bihom = I_bihom`)
whose weighted-Segre pullback `I_proj = comap (weightedSegreEmb N M k₀) I_bihom` is proper of
dimension `projDim I_proj = d' + 1` (`1 ≤ d'`), there exists a homogeneous linear form
`s : PolyRing ℂ (weightedSegreDim N M k₀)` (`s.IsHomogeneous 1`) such that:
1. `J_bihom = I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}` is bihomogeneous,
2. `Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom = I_proj ⊔ Ideal.span {s}`,
3. `projDim (I_proj ⊔ Ideal.span {s}) = d'`, and
4. for all `a b : ℤ`:
   `bihomEulerChar hk₀ J_bihom _ a (-b) = bihomEulerChar hk₀ I_bihom hI a (-b) - bihomEulerChar hk₀ I_bihom hI (a - k₀) (-(b + 1))`. -/
theorem bihom_hyperplane_ample {k₀ d' : ℕ} (hk₀ : 1 ≤ k₀) (_hd' : 1 ≤ d')
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (hsat : bihomSatIdeal k₀ I_bihom = I_bihom)
    (hproper : Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom ≠ ⊤)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) = d' + 1) :
    ∃ (m' : ℕ) (s : PolyRing ℂ (weightedSegreDim N M k₀)) (hs : s.IsHomogeneous m'),
      1 ≤ m' ∧
      IsBihomogeneousIdeal (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}) ∧
      Ideal.comap (weightedSegreEmb N M k₀).toRingHom
        (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}) =
        Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom ⊔ Ideal.span {s} ∧
      projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom ⊔ Ideal.span {s}) = d' ∧
      ∀ a b : ℤ,
        bihomEulerChar hk₀ (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s})
          (isBihomogeneousIdeal_sup_span_singleton I_bihom hI
            (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M) (k_seg := k₀) hs)) a (-b) =
          bihomEulerChar hk₀ I_bihom hI a (-b) -
            bihomEulerChar hk₀ I_bihom hI (a - (m' : ℤ) * (k₀ : ℤ)) (-(b + (m' : ℤ))) := by
  let I_proj := Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom
  rcases exists_bihom_nzd_10 hk₀ I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk₀ I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hsat] at hLX_nzd hLY_nzd
  have hs_bihom : IsBihomogeneous (L_X ^ k₀ * L_Y) (1 * k₀) 1 := by
    have h1 := hLX_bihom.pow k₀
    simpa [Nat.mul_one, Nat.mul_zero, one_mul] using h1.mul hLY_bihom
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk₀ hs_bihom with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let s : PolyRing ℂ (weightedSegreDim N M k₀) :=
    MvPolynomial.rename (weightedSegreEquiv N M k₀).symm Q₀
  have hs_hom : s.IsHomogeneous 1 := by
    dsimp only [s]
    rw [Q₀.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro γ hγ
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hγ1 : (γ.sum fun _ k => k) = 1 := by
      have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ)
      simpa [Finsupp.weight_apply] using h1
    change ((Finsupp.mapDomain (weightedSegreEquiv N M k₀).symm γ).sum fun _ k => k) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hγ1
  have hφs : weightedSegreEmb N M k₀ s = L_X ^ k₀ * L_Y := by
    dsimp only [weightedSegreEmb, s]
    rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
    have hid : (weightedSegreEquiv N M k₀) ∘ (weightedSegreEquiv N M k₀).symm = id := by
      funext z; simp
    rw [hid, MvPolynomial.rename_id]
    exact hQ₀_eq
  have hφs_nzd : ∀ x : BihomRing N M ⧸ I_bihom,
      Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k₀ s) * x = 0 → x = 0 := by
    intro x hx
    rw [hφs, map_mul, mul_assoc] at hx
    have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_bihom),
        Ideal.Quotient.mk I_bihom (L_X ^ r) * z = 0 → z = 0 := by
      intro r
      induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz
        rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLX_nzd _ hz)
    exact hLY_nzd x (hpow_nzd k₀ _ hx)
  have hs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M k₀) ⧸ I_proj, s • x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
    change Ideal.Quotient.mk I_proj (s * A) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    change weightedSegreEmb N M k₀ (s * A) ∈ I_bihom at hx
    rw [map_mul] at hx
    have hmul0 : Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k₀ s) *
        Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k₀ A) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    change weightedSegreEmb N M k₀ A ∈ I_bihom
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (hφs_nzd _ hmul0)
  have hdrop : (irrelQuotIdeal (I_proj ⊔ Ideal.span {s})).height.toNat + 1 =
      (irrelQuotIdeal I_proj).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k₀)
      hproper le_rfl hs_hom hs_nzd
  have hdim_drop : projDim (I_proj ⊔ Ideal.span {s}) = d' := by
    change (irrelQuotIdeal (I_proj ⊔ Ideal.span {s})).height.toNat - 1 = d'
    change (irrelQuotIdeal I_proj).height.toNat - 1 = d' + 1 at hdim
    omega
  refine ⟨1, s, hs_hom, le_rfl,
    isBihomogeneousIdeal_sup_span_singleton I_bihom hI (weightedSegreEmb_isBihomogeneous hs_hom),
    comap_weightedSegreEmb_sup_span hk₀ I_bihom hI s hs_hom,
    hdim_drop, ?_⟩
  intro a b
  have hsub := bihomEulerChar_sub_of_nzd hk₀ I_bihom hI
    (weightedSegreEmb N M k₀ s) (weightedSegreEmb_isBihomogeneous hs_hom) hφs_nzd a (-b)
  have ha_eq : a - ((1 * k₀ : ℕ) : ℤ) = a - ((1 : ℕ) : ℤ) * (k₀ : ℤ) := by push_cast; ring
  have hb_eq : -b - ((1 : ℕ) : ℤ) = -(b + ((1 : ℕ) : ℤ)) := by push_cast; ring
  rw [ha_eq, hb_eq] at hsub
  exact hsub

/-- Clearing denominators of a positive rational ray `D₁ + t D₂ = (1 + t k₀) A - (1 + σ + t) E`:
yields `D_den ≥ 1` and positive integers `p₀, q₀ ≥ 1` with
`(p₀ : ℚ) = D_den * (1 + t * k₀)` and `(q₀ : ℚ) = D_den * (1 + σ + t)`. -/
lemma clear_ray_denominators {k₀ : ℕ} {σ t : ℚ} (hσ : 0 < σ) (ht : 0 < t) :
    ∃ (D_den p₀ q₀ : ℕ), 1 ≤ D_den ∧ 1 ≤ p₀ ∧ 1 ≤ q₀ ∧
      (p₀ : ℚ) = (D_den : ℚ) * (1 + t * (k₀ : ℚ)) ∧
      (q₀ : ℚ) = (D_den : ℚ) * (1 + σ + t) := by
  let D_den : ℕ := t.den * σ.den
  have hD_pos : 1 ≤ D_den := Nat.mul_pos t.pos σ.pos
  have ht_eq : (t.den : ℚ) * t = (t.num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have hσ_eq : (σ.den : ℚ) * σ = (σ.num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have hp_int : ∃ pZ : ℤ, (pZ : ℚ) = (D_den : ℚ) * (1 + t * (k₀ : ℚ)) := by
    refine ⟨(D_den : ℤ) + (σ.den : ℤ) * t.num * (k₀ : ℤ), ?_⟩
    push_cast [D_den]
    linear_combination -(σ.den : ℚ) * (k₀ : ℚ) * ht_eq
  have hq_int : ∃ qZ : ℤ, (qZ : ℚ) = (D_den : ℚ) * (1 + σ + t) := by
    refine ⟨(D_den : ℤ) + (t.den : ℤ) * σ.num + (σ.den : ℤ) * t.num, ?_⟩
    push_cast [D_den]
    linear_combination -(t.den : ℚ) * hσ_eq - (σ.den : ℚ) * ht_eq
  rcases hp_int with ⟨pZ, hpZ⟩
  rcases hq_int with ⟨qZ, hqZ⟩
  have hp_pos : (0 : ℚ) < (pZ : ℚ) := by
    rw [hpZ]
    apply mul_pos (by exact_mod_cast hD_pos)
    have hk0 : (0 : ℚ) ≤ (k₀ : ℚ) := Nat.cast_nonneg k₀
    nlinarith
  have hq_pos : (0 : ℚ) < (qZ : ℚ) := by
    rw [hqZ]
    apply mul_pos (by exact_mod_cast hD_pos)
    linarith
  have hpZ_pos : 1 ≤ pZ := by
    have : (0 : ℤ) < pZ := by exact_mod_cast hp_pos
    omega
  have hqZ_pos : 1 ≤ qZ := by
    have : (0 : ℤ) < qZ := by exact_mod_cast hq_pos
    omega
  refine ⟨D_den, pZ.toNat, qZ.toNat, hD_pos, by omega, by omega, ?_, ?_⟩
  · have hcast : ((pZ.toNat : ℕ) : ℚ) = (pZ : ℚ) := by
      have : (pZ.toNat : ℤ) = pZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, hpZ]
  · have hcast : ((qZ.toNat : ℕ) : ℚ) = (qZ : ℚ) := by
      have : (qZ.toNat : ℤ) = qZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, hqZ]

/-- **Ray Euler Characteristic Difference Positivity (`bihom_ray_eulerChar_diff_pos`):**
Along any positive rational ray `D_ray = (A - (1 + σ) E) + t (k₀ A - E)` (`t > 0`, `σ > 0`)
where the top self-intersection is positive, the cleared-denominator integer ray
`m ↦ χ_biv (m * p₀) (-m * q₀)` has vanishing `(d' + 2)`-nd forward difference and strictly
positive `(d' + 1)`-st forward difference! -/
theorem bihom_ray_eulerChar_diff_pos {k₀ d' : ℕ} {σ t : ℚ}
    (hσ : 0 < σ) (ht : 0 < t)
    (χ_fn : ℤ → ℤ → ℤ) (Q_I : MvPolynomial (Fin 2) ℚ)
    (hQ_deg : Q_I.totalDegree ≤ d' + 1)
    (hQ_eval : ∀ a b : ℤ, (χ_fn a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I)
    (hpos : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
      (constArg (d' + 1)
        ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2)))) :
    ∃ (D_den p₀ q₀ : ℕ), 1 ≤ D_den ∧ 1 ≤ p₀ ∧ 1 ≤ q₀ ∧
      (p₀ : ℚ) = (D_den : ℚ) * (1 + t * (k₀ : ℚ)) ∧
      (q₀ : ℚ) = (D_den : ℚ) * (1 + σ + t) ∧
      (∀ n : ℤ, fwdDiffIter (d' + 2) (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) n = 0) ∧
      0 < fwdDiffIter (d' + 1) (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) 0 := by
  rcases clear_ray_denominators (k₀ := k₀) hσ ht with
    ⟨D_den, p₀, q₀, hD_pos, hp₀_pos, hq₀_pos, hp₀_eq, hq₀_eq⟩
  let P_ray : Polynomial ℚ := linePoly (p₀ : ℚ) (-(q₀ : ℚ)) Q_I
  have hP_deg : P_ray.natDegree ≤ d' + 1 := linePoly_natDegree_le (d' + 1) _ _ Q_I hQ_deg
  have hP_eval : ∀ m : ℤ, (χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ))) : ℚ) = P_ray.eval (m : ℚ) := by
    intro m
    rw [hQ_eval, linePoly_eval]
    refine congrArg (fun v => MvPolynomial.eval v Q_I) ?_
    ext idx; fin_cases idx <;> simp <;> ring
  have hD_vec : ((p₀ : ℝ), (-(q₀ : ℝ))) =
      (D_den : ℝ) • ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2)) := by
    have hpR : (p₀ : ℝ) = (D_den : ℝ) * (1 + (t : ℝ) * (k₀ : ℝ)) := by exact_mod_cast hp₀_eq
    have hqR : (q₀ : ℝ) = (D_den : ℝ) * (1 + (σ : ℝ) + (t : ℝ)) := by exact_mod_cast hq₀_eq
    ext
    · simp only [A_div2, E_div2, Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, hpR]
      ring
    · simp only [A_div2, E_div2, Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul, hqR]
      ring
  have htop_coeff : 0 < P_ray.coeff (d' + 1) := by
    have hcoeffR : ((P_ray.coeff (d' + 1) : ℚ) : ℝ) =
        (((d' + 1).factorial : ℝ))⁻¹ *
          snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
            (constArg (d' + 1) ((p₀ : ℝ), (-(q₀ : ℝ)))) := by
      have h1 := linePoly_top_coeff_eq_snapperKleiman (d' + 1) (p₀ : ℚ) (-(q₀ : ℚ)) Q_I
      have hfac_ne : (((d' + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1' : (((d' + 1).factorial : ℕ) : ℝ) * ((P_ray.coeff (d' + 1) : ℚ) : ℝ) =
          snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
            (constArg (d' + 1) ((p₀ : ℝ), (-(q₀ : ℝ)))) := by
        simpa [P_ray] using h1
      rw [← h1', inv_mul_cancel_left₀ hfac_ne]
    have hscale :
        snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
          (constArg (d' + 1) ((p₀ : ℝ), (-(q₀ : ℝ)))) =
        (D_den : ℝ) ^ (d' + 1) *
          snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
            (constArg (d' + 1)
              ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2))) := by
      rw [hD_vec]
      have hconst_smul : constArg (d' + 1) ((D_den : ℝ) •
            ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2))) =
          fun i : Fin (d' + 1) => (D_den : ℝ) •
            constArg (d' + 1) ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2)) i := rfl
      rw [hconst_smul, MultilinearMap.map_smul_univ]
      simp [Finset.prod_const]
    have hposR : (0 : ℝ) < ((P_ray.coeff (d' + 1) : ℚ) : ℝ) := by
      rw [hcoeffR, hscale]
      apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      apply mul_pos (pow_pos (by exact_mod_cast hD_pos) _) hpos
    exact_mod_cast hposR
  have hdiff := fwdDiffIter_of_poly (d' + 1)
    (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) P_ray hP_deg hP_eval
  refine ⟨D_den, p₀, q₀, hD_pos, hp₀_pos, hq₀_pos, hp₀_eq, hq₀_eq, hdiff.1, ?_⟩
  have hq_pos : (0 : ℚ) < (fwdDiffIter (d' + 1) (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) 0 : ℚ) := by
    rw [hdiff.2]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) htop_coeff
  exact_mod_cast hq_pos

/-- **Ray Global Section Growth (`bihom_ray_eventually_h0_pos`):**
Combines `bihom_ray_eulerChar_diff_pos` with
`BlowupAmplenessBridge.eventually_h0_pos_of_eulerChar_diff_and_bounded_higher` (and
`NefAmpleCore.eventually_h0_pos_of_eulerChar_diff_and_vanishing`): any complex family `C m`
computing `χ_biv (m * p₀) (-m * q₀)` with uniformly bounded higher cohomology (`i ≥ 2`) has
`0 < finrank ℂ (cohom (C m) 0)` for all sufficiently large `m`. -/
theorem bihom_ray_eventually_h0_pos {N' k₀ d' : ℕ} {σ t : ℚ}
    (hσ : 0 < σ) (ht : 0 < t)
    (χ_fn : ℤ → ℤ → ℤ) (Q_I : MvPolynomial (Fin 2) ℚ)
    (hQ_deg : Q_I.totalDegree ≤ d' + 1)
    (hQ_eval : ∀ a b : ℤ, (χ_fn a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I)
    (hpos : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
      (constArg (d' + 1)
        ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2))))
    (C_ray : ℕ → ℕ → ℤ → BoundedFDComplex ℂ N')
    (hC_euler : ∀ p₀ q₀ : ℕ, ∀ m : ℤ,
      eulerChar (C_ray p₀ q₀ m) = χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ))))
    (hC_bound : ∀ p₀ q₀ : ℕ, 1 ≤ p₀ → 1 ≤ q₀ →
      ∃ (n₁ : ℤ) (B : ℕ), ∀ m ≥ n₁, ∀ i : Fin (N' + 1), 2 ≤ (i : ℕ) →
        Module.finrank ℂ (cohom (C_ray p₀ q₀ m) i) ≤ B) :
    ∃ (D_den p₀ q₀ : ℕ) (n₀ : ℤ), 1 ≤ D_den ∧ 1 ≤ p₀ ∧ 1 ≤ q₀ ∧
      (p₀ : ℚ) = (D_den : ℚ) * (1 + t * (k₀ : ℚ)) ∧
      (q₀ : ℚ) = (D_den : ℚ) * (1 + σ + t) ∧
      ∀ m ≥ n₀, 0 < Module.finrank ℂ (cohom (C_ray p₀ q₀ m) 0) := by
  rcases bihom_ray_eulerChar_diff_pos (k₀ := k₀) (d' := d') hσ ht χ_fn Q_I hQ_deg hQ_eval hpos with
    ⟨D_den, p₀, q₀, hD_pos, hp₀_pos, hq₀_pos, hp₀_eq, hq₀_eq, hvan, hdiff_pos⟩
  rcases hC_bound p₀ q₀ hp₀_pos hq₀_pos with ⟨n₁, B, hB⟩
  have hvan' : ∀ n : ℤ, fwdDiffIter (d' + 1 + 1) (fun m => eulerChar (C_ray p₀ q₀ m)) n = 0 := by
    intro n
    have hfun : (fun m => eulerChar (C_ray p₀ q₀ m)) =
        (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) := funext (hC_euler p₀ q₀)
    rw [hfun]; exact hvan n
  have hdiff_pos' : 0 < fwdDiffIter (d' + 1) (fun m => eulerChar (C_ray p₀ q₀ m)) 0 := by
    have hfun : (fun m => eulerChar (C_ray p₀ q₀ m)) =
        (fun m => χ_fn (m * (p₀ : ℤ)) (-(m * (q₀ : ℤ)))) := funext (hC_euler p₀ q₀)
    rw [hfun]; exact hdiff_pos
  rcases eventually_h0_pos_of_eulerChar_diff_and_bounded_higher (C_ray p₀ q₀) (d' + 1)
    (by omega) hvan' hdiff_pos' n₁ B hB with ⟨n₀, hn₀⟩
  exact ⟨D_den, p₀, q₀, n₀, hD_pos, hp₀_pos, hq₀_pos, hp₀_eq, hq₀_eq, hn₀⟩

/-- **Unconditional Ray Section Theorem (`bihom_ray_section`):**
For any bihomogeneous ideal `I_bihom ⊆ BihomRing N M` with proper weighted-Segre pullback
`I_proj = comap (weightedSegreEmb N M k₀) I_bihom` of dimension `projDim I_proj = d' + 1` (`1 ≤ d'`),
and any positive rational ray `D₁ + t D₂` (`t > 0`, `σ > 0`) with strictly positive top
self-intersection, clearing denominators yields `m' ≥ 1` and a saturated bihomogeneous ideal
`J_bihom` of exact projective dimension `projDim J_proj = d'` satisfying the exact ray-section
difference identity on `ℤ × ℤ`. -/
theorem bihom_ray_section {k₀ d' : ℕ} {σ : ℚ} (hk₀ : 1 ≤ k₀) (hσ : 0 < σ) (_hd' : 1 ≤ d')
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (hproper : Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom ≠ ⊤)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) = d' + 1)
    (Q_I : MvPolynomial (Fin 2) ℚ)
    (hQ_deg : Q_I.totalDegree ≤ d' + 1)
    (hQ_eval : ∀ a b : ℤ,
      (bihomEulerChar hk₀ I_bihom hI a (-b) : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I)
    (t : ℚ) (ht : 0 < t)
    (hpos : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
      (constArg (d' + 1)
        ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2)))) :
    ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing N M)) (hJ : IsBihomogeneousIdeal J_bihom),
      1 ≤ m' ∧
      bihomSatIdeal k₀ J_bihom = J_bihom ∧
      Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom ≠ ⊤ ∧
      irrelQuotIdeal (Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom) ∉
        associatedPrimes
          (PolyRing ℂ (weightedSegreDim N M k₀) ⧸
            Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom)
          (PolyRing ℂ (weightedSegreDim N M k₀) ⧸
            Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom) ∧
      projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom) = d' ∧
      ∀ a b : ℤ,
        (bihomEulerChar hk₀ J_bihom hJ a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I -
            MvPolynomial.eval
              ![(a : ℚ) - (m' : ℚ) * (1 + t * (k₀ : ℚ)),
                (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q_I := by
  rcases clear_ray_denominators (k₀ := k₀) hσ ht with
    ⟨m', p₀, q₀, hm'_pos, hp₀_pos, hq₀_pos, hp₀_eq, hq₀_eq⟩
  let I_sat := bihomSatIdeal k₀ I_bihom
  let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k₀ I_bihom hI
  let I_proj := Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom
  let I_proj_sat := Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_sat
  have hproj_sat_eq : I_proj_sat = satIdeal I_proj := comap_bihomSatIdeal_eq_satIdeal k₀ I_bihom
  rcases exists_bihom_nzd_10 hk₀ I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk₀ I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  let F : BihomRing N M := L_X ^ p₀ * L_Y ^ q₀
  have hF_bihom : IsBihomogeneous F p₀ q₀ := by
    have h1 := hLX_bihom.pow p₀
    have h2 := hLY_bihom.pow q₀
    simpa [Nat.mul_one, Nat.mul_zero] using h1.mul h2
  have hF_nzd : ∀ x : BihomRing N M ⧸ I_sat, Ideal.Quotient.mk I_sat F * x = 0 → x = 0 := by
    intro x hx
    dsimp only [F] at hx
    rw [map_mul, mul_assoc] at hx
    have hpowX : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_sat),
        Ideal.Quotient.mk I_sat (L_X ^ r) * z = 0 → z = 0 := by
      intro r; induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLX_nzd _ hz)
    have hpowY : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_sat),
        Ideal.Quotient.mk I_sat (L_Y ^ r) * z = 0 → z = 0 := by
      intro r; induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLY_nzd _ hz)
    exact hpowY q₀ x (hpowX p₀ _ hx)
  let J₀ := I_sat ⊔ Ideal.span {F}
  let hJ₀ := isBihomogeneousIdeal_sup_span_singleton I_sat hI_sat hF_bihom
  let J_bihom := bihomSatIdeal k₀ J₀
  let hJ := bihomSatIdeal_isBihomogeneousIdeal k₀ J₀ hJ₀
  let J_proj := Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom
  have hJ_sat_idem : bihomSatIdeal k₀ J_bihom = J_bihom := bihomSatIdeal_idem k₀ J₀
  have hJ_proj_sat : J_proj = satIdeal (Ideal.comap (weightedSegreEmb N M k₀).toRingHom J₀) :=
    comap_bihomSatIdeal_eq_satIdeal k₀ J₀
  have hJ_no_irrel : irrelQuotIdeal J_proj ∉
      associatedPrimes (PolyRing ℂ (weightedSegreDim N M k₀) ⧸ J_proj)
        (PolyRing ℂ (weightedSegreDim N M k₀) ⧸ J_proj) := by
    rw [hJ_proj_sat]
    exact satIdeal_no_irrel_associatedPrimes _
  -- Step 1: Exact shift identity for `J_bihom`.
  have hshift : ∀ a b : ℤ,
      (bihomEulerChar hk₀ J_bihom hJ a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I -
          MvPolynomial.eval
            ![(a : ℚ) - (m' : ℚ) * (1 + t * (k₀ : ℚ)),
              (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q_I := by
    intro a b
    rw [bihomEulerChar_bihomSatIdeal_eq hk₀ J₀ hJ₀ a (-b),
      bihomEulerChar_sub_of_nzd hk₀ I_sat hI_sat F hF_bihom hF_nzd a (-b),
      bihomEulerChar_bihomSatIdeal_eq hk₀ I_bihom hI a (-b),
      bihomEulerChar_bihomSatIdeal_eq hk₀ I_bihom hI (a - (p₀ : ℤ)) (-b - (q₀ : ℤ))]
    push_cast
    rw [hQ_eval a b]
    have hq_arg : -b - (q₀ : ℤ) = -(b + (q₀ : ℤ)) := by ring
    rw [hq_arg, hQ_eval (a - (p₀ : ℤ)) (b + (q₀ : ℤ))]
    congr 1
    refine congrArg (fun v => MvPolynomial.eval v Q_I) ?_
    ext idx; fin_cases idx
    · simp [hp₀_eq]
    · simp [hq₀_eq]; ring
  -- Step 2: Lower bound `d' ≤ projDim J_proj` and `J_proj ≠ ⊤` from positivity of `snapperKleimanForm`.
  have hQ_J_exists : ∃ Q_J : MvPolynomial (Fin 2) ℚ, Q_J.totalDegree ≤ projDim J_proj ∧
      ∀ a b : ℤ, (bihomEulerChar hk₀ J_bihom hJ a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J :=
    exists_bivariate_poly_of_diff_vanish (projDim J_proj)
      (fun a b => bihomEulerChar hk₀ J_bihom hJ a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk₀ J_bihom hJ i j hij a b)
  rcases hQ_J_exists with ⟨Q_J, hQJ_deg, hQJ_eval⟩
  let D_ray : Div2 :=
    (A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2)
  have hQJ_pos : 0 < snapperKleimanForm d' (snapperKleimanCoeffs d' Q_J) (constArg d' D_ray) := by
    have hsk := snapperKleimanForm_hyperplane_section d'
      ((m' : ℚ) * (1 + t * (k₀ : ℚ))) ((m' : ℚ) * (-(1 + σ) - t)) Q_I Q_J hQ_deg
      (fun a b => by rw [← hQJ_eval a b, hshift a b]) (constArg d' D_ray)
    rw [hsk]
    have hsnoc : Fin.snoc (constArg d' D_ray)
        ((((m' : ℚ) * (1 + t * (k₀ : ℚ)) : ℚ) : ℝ), (((m' : ℚ) * (-(1 + σ) - t) : ℚ) : ℝ)) =
        Function.update (constArg (d' + 1) D_ray) (Fin.last d') ((m' : ℝ) • D_ray) := by
      ext idx
      · by_cases hlast : idx = Fin.last d'
        · subst hlast
          simp only [Fin.snoc_last, Function.update_self, D_ray, A_div2, E_div2, Prod.smul_fst,
            Prod.fst_add, Prod.fst_sub, smul_eq_mul]
          push_cast; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          simp [Fin.snoc_castSucc, constArg]
      · by_cases hlast : idx = Fin.last d'
        · subst hlast
          simp only [Fin.snoc_last, Function.update_self, D_ray, A_div2, E_div2, Prod.smul_snd,
            Prod.snd_add, Prod.snd_sub, smul_eq_mul]
          push_cast; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          simp [Fin.snoc_castSucc, constArg]
    rw [hsnoc, MultilinearMap.map_update_smul]
    have hupd : Function.update (constArg (d' + 1) D_ray) (Fin.last d') D_ray =
        constArg (d' + 1) D_ray := by
      ext idx <;> by_cases h : idx = Fin.last d' <;> simp [h, constArg]
    rw [hupd]
    exact mul_pos (by exact_mod_cast hm'_pos) hpos
  have hJ_proper : J_proj ≠ ⊤ := by
    intro htop
    have hJ_bihom_top : J_bihom = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : PolyRing ℂ (weightedSegreDim N M k₀)) ∈ J_proj := by rw [htop]; trivial
      simpa [J_proj] using h1
    have hQJ_zero : Q_J = 0 := by
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [← hQJ_eval a b, bihomEulerChar_eq_zero_of_eq_top hk₀ J_bihom hJ hJ_bihom_top a (-b)]
      simp
    have hcoeffs0 : snapperKleimanCoeffs d' Q_J = 0 := by
      funext j; simp [snapperKleimanCoeffs, hQJ_zero]
    have h0 : snapperKleimanForm d' (snapperKleimanCoeffs d' Q_J) (constArg d' D_ray) = 0 := by
      rw [hcoeffs0]; simp [snapperKleimanForm]
    linarith
  have hd'_le : d' ≤ projDim J_proj := by
    by_contra hlt
    push Not at hlt
    have hcoeffs0 : snapperKleimanCoeffs d' Q_J = 0 := by
      funext j
      unfold snapperKleimanCoeffs
      have hdeg_gt : Q_J.totalDegree <
          (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)).degree := by
        have hsum : (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)).degree = d' := by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          have := Nat.le_of_lt_succ j.isLt
          omega
        omega
      have hc0 : Q_J.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)) = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg_le : (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)).degree ≤
            Q_J.totalDegree := by
          simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hle
        omega
      rw [hc0]; simp
    have h0 : snapperKleimanForm d' (snapperKleimanCoeffs d' Q_J) (constArg d' D_ray) = 0 := by
      rw [hcoeffs0]; simp [snapperKleimanForm]
    linarith
  -- Step 3: Upper bound `projDim J_proj ≤ d'` via `P_s ^ r ∈ J_proj`.
  have hs_bihom : IsBihomogeneous (L_X ^ k₀ * L_Y) (1 * k₀) 1 := by
    have h1 := hLX_bihom.pow k₀
    simpa [Nat.mul_one, Nat.mul_zero, one_mul] using h1.mul hLY_bihom
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk₀ hs_bihom with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let P_s : PolyRing ℂ (weightedSegreDim N M k₀) :=
    MvPolynomial.rename (weightedSegreEquiv N M k₀).symm Q₀
  have hPs_hom : P_s.IsHomogeneous 1 := by
    dsimp only [P_s]
    rw [Q₀.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro γ hγ
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hγ1 : (γ.sum fun _ k => k) = 1 := by
      have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ)
      simpa [Finsupp.weight_apply] using h1
    change ((Finsupp.mapDomain (weightedSegreEquiv N M k₀).symm γ).sum fun _ k => k) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hγ1
  have hφPs : weightedSegreEmb N M k₀ P_s = L_X ^ k₀ * L_Y := by
    dsimp only [weightedSegreEmb, P_s]
    rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
    have hid : (weightedSegreEquiv N M k₀) ∘ (weightedSegreEquiv N M k₀).symm = id := by
      funext z; simp
    rw [hid, MvPolynomial.rename_id]
    exact hQ₀_eq
  have hI_proj_sat_ne : I_proj_sat ≠ ⊤ := by
    intro htop
    have hle_J : I_proj_sat ≤ J_proj :=
      Ideal.comap_mono (le_trans le_sup_left (le_bihomSatIdeal k₀ J₀))
    exact hJ_proper (top_le_iff.mp (htop ▸ hle_J))
  have hPs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M k₀) ⧸ I_proj_sat, P_s • x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
    change Ideal.Quotient.mk I_proj_sat (P_s * A) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    change weightedSegreEmb N M k₀ (P_s * A) ∈ I_sat at hx
    rw [map_mul, hφPs] at hx
    have hmul0 : Ideal.Quotient.mk I_sat (L_X ^ k₀ * L_Y) *
        Ideal.Quotient.mk I_sat (weightedSegreEmb N M k₀ A) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    have hLY0 : Ideal.Quotient.mk I_sat L_Y *
        Ideal.Quotient.mk I_sat (weightedSegreEmb N M k₀ A) = 0 := by
      have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M ⧸ I_sat),
          Ideal.Quotient.mk I_sat (L_X ^ r) * z = 0 → z = 0 := by
        intro r; induction r with
        | zero => intro z hz; simpa using hz
        | succ r' ihr =>
          intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
          exact ihr z (hLX_nzd _ hz)
      rw [map_mul, mul_assoc] at hmul0
      exact hpow_nzd k₀ _ hmul0
    change weightedSegreEmb N M k₀ A ∈ I_sat
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (hLY_nzd _ hLY0)
  have hdrop : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat + 1 =
      (irrelQuotIdeal I_proj_sat).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k₀)
      hI_proj_sat_ne le_rfl hPs_hom hPs_nzd
  have hsat_dim : projDim I_proj_sat = d' + 1 := by
    rw [hproj_sat_eq]
    have hht_pos : 1 ≤ (irrelQuotIdeal I_proj).height := by
      have h1 : (irrelQuotIdeal I_proj).height ≠ 0 := by
        intro h0
        unfold projDim at hdim
        rw [h0] at hdim; simp at hdim
      exact Order.one_le_iff_ne_zero.mpr h1
    rw [projDim_satIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k₀) hproper hht_pos]
    exact hdim
  have hPs_pow_mem : P_s ^ (max p₀ q₀) ∈ J_proj := by
    change weightedSegreEmb N M k₀ (P_s ^ (max p₀ q₀)) ∈ J_bihom
    apply le_bihomSatIdeal k₀ J₀
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton]
    have h1 : p₀ ≤ max p₀ q₀ * k₀ := by
      have hm : max p₀ q₀ * 1 ≤ max p₀ q₀ * k₀ := Nat.mul_le_mul_left _ hk₀
      have hp : p₀ ≤ max p₀ q₀ := le_max_left p₀ q₀
      omega
    have h2 : q₀ ≤ max p₀ q₀ := le_max_right p₀ q₀
    refine ⟨L_X ^ (max p₀ q₀ * k₀ - p₀) * L_Y ^ (max p₀ q₀ - q₀), ?_⟩
    rw [map_pow, hφPs, mul_pow, ← pow_mul]
    dsimp only [F]
    have hmulX : L_X ^ (k₀ * max p₀ q₀) = L_X ^ p₀ * L_X ^ (max p₀ q₀ * k₀ - p₀) := by
      rw [← pow_add, mul_comm k₀ (max p₀ q₀), Nat.add_sub_cancel' h1]
    have hmulY : L_Y ^ (max p₀ q₀) = L_Y ^ q₀ * L_Y ^ (max p₀ q₀ - q₀) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hmulX, hmulY]; ring
  have hht_J_le : (irrelQuotIdeal J_proj).height ≤
      (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height := by
    have hPs_le : I_proj_sat ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M k₀) :=
      sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k₀) hI_proj_sat_ne)
        ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
    have hJ_le : J_proj ≤ irrelIdeal (weightedSegreDim N M k₀) :=
      homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb J_bihom hJ k₀) hJ_proper
    apply height_irrelQuotIdeal_le_of_prime_le hPs_le hJ_le
    intro Q hQ hJQ
    refine sup_le (le_trans (Ideal.comap_mono (le_trans le_sup_left (le_bihomSatIdeal k₀ J₀))) hJQ) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hQ.mem_of_pow_mem (max p₀ q₀) (hJQ hPs_pow_mem)
  have hJ_dim_le : projDim J_proj ≤ d' := by
    have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M k₀)) =
        ((weightedSegreDim N M k₀ + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hPs_le : I_proj_sat ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M k₀) :=
      sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_sat hI_sat k₀) hI_proj_sat_ne)
        ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
    have : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).IsPrime :=
      (irrelQuotIdeal_isMaximal hPs_le).isPrime
    have hPs_fin : (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height ≠ ⊤ := by
      have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M k₀) ⧸ (I_proj_sat ⊔ Ideal.span {P_s})) ≤
          ((weightedSegreDim N M k₀ + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
      have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime
        (I := irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s}))).trans hR_le
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
    have hJ_fin : (irrelQuotIdeal J_proj).height ≠ ⊤ :=
      ne_top_of_le_ne_top hPs_fin hht_J_le
    have htoNat_le : (irrelQuotIdeal J_proj).height.toNat ≤
        (irrelQuotIdeal (I_proj_sat ⊔ Ideal.span {P_s})).height.toNat := by
      rw [← ENat.natCast_toNat hJ_fin, ← ENat.natCast_toNat hPs_fin] at hht_J_le
      exact_mod_cast hht_J_le
    unfold projDim at hsat_dim ⊢
    omega
  exact ⟨m', J_bihom, hJ, hm'_pos, hJ_sat_idem, hJ_proper, hJ_no_irrel,
    le_antisymm hJ_dim_le hd'_le, hshift⟩

/-- **Complete Discharge of `hSK` from `bihomEulerChar` (`discharge_hSK_from_bihomEulerChar`):**
Given a family `MemBihom` of saturated bihomogeneous ideals in `BihomRing N M` (closed under
hyperplane sections `I_bihom ⊔ ⟨weightedSegreEmb s⟩` and ray sections `bihomSatIdeal (I_bihom ⊔ ⟨F⟩)`),
with `MemIdeal I_proj := ∃ I_bihom, MemBihom I_bihom ∧ comap (weightedSegreEmb N M k₀) I_bihom = I_proj`,
discharges `hvanish`, `hseg_ideal`, `hhyperplane_ample`, and `hray_section` of
`SnapperKleimanBlowup.discharge_hSK_from_snapper_kleiman`! -/
theorem discharge_hSK_from_bihomEulerChar {k₀ : ℕ} {σ : ℚ} (hk₀ : 1 ≤ k₀) (hσ : 0 < σ)
    (MemBihom : Ideal (BihomRing N M) → Prop)
    (hBihom : ∀ I, MemBihom I → IsBihomogeneousIdeal I)
    (hSat : ∀ I, MemBihom I → bihomSatIdeal k₀ I = I)
    (hProper : ∀ I, MemBihom I → Ideal.comap (weightedSegreEmb N M k₀).toRingHom I ≠ ⊤)
    -- Closure of `MemBihom` under ample hyperplane sections and saturated ray sections:
    (hClosed_hyp : ∀ I, MemBihom I →
      ∀ (m' : ℕ) (s : PolyRing ℂ (weightedSegreDim N M k₀)), 1 ≤ m' → s.IsHomogeneous m' →
      Ideal.comap (weightedSegreEmb N M k₀).toRingHom (I ⊔ Ideal.span {weightedSegreEmb N M k₀ s}) ≠ ⊤ →
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom
        (I ⊔ Ideal.span {weightedSegreEmb N M k₀ s})) →
      MemBihom (I ⊔ Ideal.span {weightedSegreEmb N M k₀ s}))
    (hClosed_ray : ∀ J_bihom : Ideal (BihomRing N M),
      IsBihomogeneousIdeal J_bihom → bihomSatIdeal k₀ J_bihom = J_bihom →
      Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom ≠ ⊤ →
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom) →
      MemBihom J_bihom)
    -- Uniqueness of `bihomEulerChar` on ideals with the same weighted-Segre pullback:
    (hWellDef : ∀ I₁ I₂ (h₁ : MemBihom I₁) (h₂ : MemBihom I₂),
      Ideal.comap (weightedSegreEmb N M k₀).toRingHom I₁ =
        Ideal.comap (weightedSegreEmb N M k₀).toRingHom I₂ →
      ∀ p q : ℤ, bihomEulerChar hk₀ I₁ (hBihom I₁ h₁) p q =
        bihomEulerChar hk₀ I₂ (hBihom I₂ h₂) p q)
    -- Diagonal identification `χ_biv(m', -m') = χ(projSubschemeVariety I, m')`:
    (hdiag : ∀ (I_bihom : Ideal (BihomRing N M)) (hMem : MemBihom I_bihom),
      let I_proj := Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom
      1 ≤ projDim I_proj →
      ∀ m' : ℤ, bihomEulerChar hk₀ I_bihom (hBihom I_bihom hMem) m' m' =
        eulerChar ((projSubschemeVariety I_proj
          (isGradedSubmodule_comap_weightedSegreEmb I_bihom (hBihom I_bihom hMem) k₀)
          (projDim I_proj)).complex m'))
    -- Base case `d = 1` (from `ConcreteCurveChain.unconditional_concrete_curve_inequality`):
    (hcurve_base : ∀ (I_bihom : Ideal (BihomRing N M)) (hMem : MemBihom I_bihom),
      projDim (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk₀ I_bihom (hBihom I_bihom hMem) a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
          (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2))) :
    let MemIdeal : Ideal (PolyRing ℂ (weightedSegreDim N M k₀)) → Prop := fun I_proj =>
      ∃ I_bihom, MemBihom I_bihom ∧ Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom = I_proj
    have hHom : ∀ I, MemIdeal I →
        IsGradedSubmodule (GradedSModule.polyModule ℂ (weightedSegreDim N M k₀)) I := by
      rintro I ⟨I_bihom, hMem, rfl⟩
      exact isGradedSubmodule_comap_weightedSegreEmb I_bihom (hBihom I_bihom hMem) k₀
    ∀ (I : Ideal (PolyRing ℂ (weightedSegreDim N M k₀))) (hMem : MemIdeal I), 1 ≤ projDim I →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ projDim I ∧
        (∀ m' : ℤ,
          (eulerChar ((projSubschemeVariety I (hHom I hMem) (projDim I)).complex m') : ℚ) =
            MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q) ∧
        (∀ r ≤ projDim I,
          0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
            (mixedArg (projDim I) r (A_div2 - (1 + (σ : ℝ)) • E_div2)
              ((k₀ : ℝ) • A_div2 - E_div2))) ∧
        0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
          (constArg (projDim I) ((k₀ : ℝ) • A_div2 - E_div2)) := by
  intro MemIdeal hHom
  have hproper : ∀ I, MemIdeal I → I ≠ ⊤ := by
    rintro I ⟨I_bihom, hMem, rfl⟩
    exact hProper I_bihom hMem
  have hno_irrel : ∀ I, MemIdeal I →
      irrelQuotIdeal I ∉ associatedPrimes
        (PolyRing ℂ (weightedSegreDim N M k₀) ⧸ I) (PolyRing ℂ (weightedSegreDim N M k₀) ⧸ I) := by
    rintro I ⟨I_bihom, hMem, rfl⟩
    have hsat_eq : Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom =
        satIdeal (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) := by
      rw [← comap_bihomSatIdeal_eq_satIdeal, hSat I_bihom hMem]
    rw [hsat_eq]
    exact satIdeal_no_irrel_associatedPrimes _
  let χ_biv : Ideal (PolyRing ℂ (weightedSegreDim N M k₀)) → ℤ → ℤ → ℤ := fun I a b =>
    if h : MemIdeal I then
      bihomEulerChar hk₀ (Classical.choose h) (hBihom _ (Classical.choose_spec h).1) a (-b)
    else 0
  have hχ_eq : ∀ (I_bihom : Ideal (BihomRing N M)) (hMem : MemBihom I_bihom) (a b : ℤ),
      χ_biv (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) a b =
        bihomEulerChar hk₀ I_bihom (hBihom I_bihom hMem) a (-b) := by
    intro I_bihom hMem a b
    have hM : MemIdeal (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) := ⟨I_bihom, hMem, rfl⟩
    dsimp only [χ_biv]
    split_ifs
    exact hWellDef _ I_bihom (Classical.choose_spec hM).1 hMem (Classical.choose_spec hM).2 a (-b)
  refine discharge_hSK_from_snapper_kleiman (k₀ := k₀) (σ := σ)
    MemIdeal hHom hproper hno_irrel χ_biv ?_ ?_ ?_ ?_ ?_ ?_
  · -- `hvanish`
    rintro I ⟨I_bihom, hMem, rfl⟩ _ i j hij a b
    have hfun : χ_biv (Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom) =
        fun x y => bihomEulerChar hk₀ I_bihom (hBihom I_bihom hMem) x (-y) := by
      ext x y; exact hχ_eq I_bihom hMem x y
    rw [hfun]
    exact bihomChi_diff_vanish hk₀ I_bihom (hBihom I_bihom hMem) i j hij a b
  · -- `hdiag`
    rintro I ⟨I_bihom, hMem, rfl⟩ hdim m'
    rw [hχ_eq I_bihom hMem m' (-m'), neg_neg]
    exact hdiag I_bihom hMem hdim m'
  · -- `hseg_ideal`
    rintro I ⟨I_bihom, hMem, rfl⟩ hdim
    refine ⟨Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom,
      isGradedSubmodule_comap_weightedSegreEmb I_bihom (hBihom I_bihom hMem) k₀,
      hProper I_bihom hMem, hno_irrel _ ⟨I_bihom, hMem, rfl⟩, rfl, fun m' => ?_⟩
    rw [hχ_eq I_bihom hMem ((k₀ : ℤ) * m') (-m'), neg_neg, mul_comm (k₀ : ℤ) m']
    exact bihomEulerChar_segre_eq hk₀ I_bihom (hBihom I_bihom hMem) _ m'
  · -- `hcurve_base`
    rintro I ⟨I_bihom, hMem, rfl⟩ hdim1 Q hQ
    apply hcurve_base I_bihom hMem hdim1 Q
    intro a b
    rw [← hχ_eq I_bihom hMem a b]
    exact hQ a b
  · -- `hhyperplane_ample`
    rintro I ⟨I_bihom, hMem, rfl⟩ d' hd' hdim
    rcases bihom_hyperplane_ample hk₀ hd' I_bihom (hBihom I_bihom hMem) (hSat I_bihom hMem)
      (hProper I_bihom hMem) hdim with
      ⟨m', s, hs_hom, hm', hJ_bihom, hcomap_eq, hJ_dim, hJ_shift⟩
    have hJ_proper : Ideal.comap (weightedSegreEmb N M k₀).toRingHom
        (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}) ≠ ⊤ := by
      rw [hcomap_eq]
      intro htop
      have hle : Ideal.comap (weightedSegreEmb N M k₀).toRingHom I_bihom ⊔ Ideal.span {s} ≤
          irrelIdeal (weightedSegreDim N M k₀) :=
        sup_le (homogeneous_le_irrelIdeal
            (isGradedSubmodule_comap_weightedSegreEmb I_bihom (hBihom I_bihom hMem) k₀)
            (hProper I_bihom hMem))
          ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal hm' hs_hom))
      exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
    have hJ_mem : MemBihom (I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}) :=
      hClosed_hyp I_bihom hMem m' s hm' hs_hom hJ_proper (by rw [hcomap_eq, hJ_dim]; exact hd')
    refine ⟨m', s, hm', ⟨I_bihom ⊔ Ideal.span {weightedSegreEmb N M k₀ s}, hJ_mem, hcomap_eq⟩,
      hJ_dim, fun a b => ?_⟩
    rw [← hcomap_eq, hχ_eq _ hJ_mem a b, hχ_eq I_bihom hMem a b,
      hχ_eq I_bihom hMem (a - (m' : ℤ) * (k₀ : ℤ)) (b + (m' : ℤ))]
    exact hJ_shift a b
  · -- `hray_section`
    rintro I ⟨I_bihom, hMem, rfl⟩ d' hd' hdim Q_I hQ_eval t ht hpos
    have hQ_deg : Q_I.totalDegree ≤ d' + 1 := by
      rcases exists_bivariate_poly_of_diff_vanish (d' + 1)
        (fun a b => bihomEulerChar hk₀ I_bihom (hBihom I_bihom hMem) a (-b))
        (fun i j hij a b => bihomChi_diff_vanish hk₀ I_bihom (hBihom I_bihom hMem) i j
          (by rw [hdim]; exact hij) a b) with ⟨Q', hQ'_deg, hQ'_eval⟩
      have hQ_eq : Q_I = Q' := by
        apply sub_eq_zero.mp
        apply mvPoly2_eq_zero_of_eval_int
        intro a b
        rw [map_sub, ← hQ_eval a b, hχ_eq I_bihom hMem a b, hQ'_eval a b, sub_self]
      rwa [hQ_eq]
    rcases bihom_ray_section hk₀ hσ hd' I_bihom (hBihom I_bihom hMem)
      (hProper I_bihom hMem) hdim Q_I hQ_deg
      (fun a b => by rw [← hχ_eq I_bihom hMem a b]; exact hQ_eval a b) t ht hpos with
      ⟨m', J_bihom, hJ_bihom, hm'_pos, hJ_sat, hJ_proper, _, hJ_dim, hJ_shift⟩
    have hJ_mem : MemBihom J_bihom := hClosed_ray J_bihom hJ_bihom hJ_sat hJ_proper (by omega)
    refine ⟨m', Ideal.comap (weightedSegreEmb N M k₀).toRingHom J_bihom, hm'_pos,
      ⟨J_bihom, hJ_mem, rfl⟩, hJ_dim, fun a b => ?_⟩
    rw [hχ_eq J_bihom hJ_mem a b]
    exact hJ_shift a b

end HyperplaneAndRaySections

end EllipticLog.BivariateBlowupEuler
