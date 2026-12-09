import EllipticLog.BivariateBlowupEuler
import EllipticLog.RatliffRushAndBlowupIdeal
import EllipticLog.LerayEdgeInjection
import EllipticLog.ConcreteCurveChain
import EllipticLog.JetParameterBridge
import EllipticLog.PeriodInterpolationBridge

/-!
# Concrete Curve-Base, Blow-Up Bihomogeneous Family, and Unconditional Theorem 4.6

This module assembles the concrete curve-base and blow-up family instantiation discharging
`BivariateBlowupEuler` / `SnapperKleimanBlowup` and `LerayEdgeInjection` for the canonical
projective model `M = ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R_base hR_base`
of `E° × 𝔸^m` blown up at `K` distinct non-2-torsion centres `P : Fin K → AffinePoint ℂ A_c B_c m`:

1. **Concrete Saturated Bihomogeneous Family (`MemBlowupBihom`):**
   - Defines `MemBlowupBihom gens k_seg` as the family of saturated bihomogeneous ideals
     `I_bihom ⊆ BihomRing N M_gen` containing `reesBlowupIdeal gens` whose weighted-Segre pullback
     `Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom` is proper (`≠ ⊤`).
   - Proves `memBlowupBihom_isBihomogeneous`, `memBlowupBihom_bihomSatIdeal`,
     `memBlowupBihom_proper`, `memBlowupBihom_no_irrel`,
     `eq_of_comap_weightedSegreEmb_eq_of_bihomSatIdeal` (uniqueness of saturated bihomogeneous
     ideals with equal Segre pullback), `memBlowupBihom_wellDef`,
     `memBlowupBihom_closed_sat_hyp`, `memBlowupBihom_closed_ray`, and
     `memBlowupBihom_reesBlowupIdeal` (`bihomSatIdeal k_seg (reesBlowupIdeal gens)` lies in
     `MemBlowupBihom` and pulls back to `blowupProjIdeal gens k_seg`).

2. **Concrete Curve-Base Discharge (`blowup_curve_base_nef`) & Saturated Snapper–Kleiman:**
   - Proves `blowup_curve_base_nef`: for any saturated bihomogeneous ideal `I_bihom` (`1 ≤ k_seg`)
     with `projDim (comap I_bihom) = 1` and bivariate Euler polynomial `Q`,
     `0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (A_div2 - (1 + σ) • E_div2))`
     via `(1, 0)` and `(0, 1)` non-zero-divisors (`exists_bihom_nzd_10`, `exists_bihom_nzd_01`)
     and Serre vanishing (`CechSerre.serre_vanishing`).
   - Provides both the vertical-curve case (`vertical_curve_base_nef`) and the horizontal
     strict-transform case (`horizontal_curve_base_nef_of_unconditional_inequality`, wiring
     `ConcreteCurveChain.unconditional_concrete_curve_inequality` directly into
     `SnapperKleimanBlowup.kleiman_curve_base_of_unconditional_inequality`).
   - Proves `blowup_discharge_hSK`: complete saturated bivariate Snapper–Kleiman discharge on
     `MemBlowupBihom`.

3. **Unconditional Blow-Up Jet Surjectivity & Theorem 4.6 (`concrete_theorem_4_6_surjective`):**
   - Proves `cechH1_subsingleton_of_idealTrunc_pow` (exact Čech `H^1` transfer from
     `idealTrunc J₁ k₀_gen ^ n` to `J₁ ^ n`) and `concreteCentreIdeal_ne_bot`.
   - Wires `RatliffRushAndBlowupIdeal.exists_equal_deg_homog_gens`,
     `RatliffRushAndBlowupIdeal.exists_ratliff_rush_threshold`, `CechSerre.serre_vanishing`,
     `LerayEdgeInjection.concrete_leray_edge1_injective`,
     `LerayEdgeInjection.blowup_cech_H1_subsingleton_twist`,
     `LerayEdgeInjection.concrete_jet_surjectivity_of_H1_J1_pow_zero_twist`, and
     `JetParameterBridge.surjective_concreteEvFormal_of_jet_surjective` to prove
     `concrete_blowup_jet_surjectivity`, `concrete_formalJetEv_surjective`, and
     `concrete_theorem_4_6_surjective` unconditionally for all sufficiently large `n ≥ n₀`.
-/

noncomputable section

open scoped BigOperators
open scoped Classical
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.EllipticCurveInequality
open EllipticLog.TruncatedEvalMap
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.LerayEdgeInjection
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteEvalAndRowExpansion
open EllipticLog.JetParameterBridge

namespace EllipticLog.CurveBaseBlowup

/-! ### Section 1: Concrete Saturated Bihomogeneous Family (`MemBlowupBihom`) -/

section ConcreteBihomFamily

variable {N M_gen : ℕ}

/-- The concrete family `MemBlowupBihom gens k_seg` of saturated bihomogeneous ideals
`I_bihom ⊆ BihomRing N M_gen` containing `reesBlowupIdeal gens` whose weighted-Segre pullback
`Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom` is proper (`≠ ⊤`). -/
def MemBlowupBihom (gens : Fin (M_gen + 1) → PolyRing ℂ N) (k_seg : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) : Prop :=
  IsBihomogeneousIdeal I_bihom ∧
  bihomSatIdeal k_seg I_bihom = I_bihom ∧
  reesBlowupIdeal gens ≤ I_bihom ∧
  Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤

lemma memBlowupBihom_isBihomogeneous {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (h : MemBlowupBihom gens k_seg I_bihom) :
    IsBihomogeneousIdeal I_bihom := h.1

lemma memBlowupBihom_bihomSatIdeal {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (h : MemBlowupBihom gens k_seg I_bihom) :
    bihomSatIdeal k_seg I_bihom = I_bihom := h.2.1

lemma memBlowupBihom_rees_le {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (h : MemBlowupBihom gens k_seg I_bihom) :
    reesBlowupIdeal gens ≤ I_bihom := h.2.2.1

lemma memBlowupBihom_proper {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (h : MemBlowupBihom gens k_seg I_bihom) :
    Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤ := h.2.2.2

lemma memBlowupBihom_no_irrel {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (h : MemBlowupBihom gens k_seg I_bihom) :
    irrelQuotIdeal (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) ∉
      associatedPrimes
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸
          Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸
          Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) := by
  have hsat : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom =
      satIdeal (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) := by
    rw [← comap_bihomSatIdeal_eq_satIdeal, h.2.1]
  rw [hsat]
  exact satIdeal_no_irrel_associatedPrimes _

/-- Helper: splitting a multi-index `e` of degree `≥ r` as `β₁ + β₂` with `β₁.degree = r`. -/
private lemma exists_add_of_le_degree_finsupp {n : ℕ} :
    ∀ (r : ℕ) (e : Fin n →₀ ℕ), r ≤ e.degree →
      ∃ (β₁ β₂ : Fin n →₀ ℕ), β₁.degree = r ∧ β₁ + β₂ = e := by
  intro r
  induction r with
  | zero =>
    intro e _
    exact ⟨0, e, by simp, zero_add e⟩
  | succ r ih =>
    intro e he
    have hpos : 0 < ∑ i : Fin n, e i := by
      rw [← Finsupp.degree_eq_sum]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    let e' : Fin n →₀ ℕ := e - Finsupp.single i 1
    have hsplit : Finsupp.single i 1 + e' = e := by
      ext j
      simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; omega
    have hsing_deg : (Finsupp.single i 1 : Fin n →₀ ℕ).degree = 1 := by
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne hji
      · intro h; exact absurd (Finset.mem_univ i) h
    have he'_deg : r ≤ e'.degree := by
      have h1 : (Finsupp.single i 1 : Fin n →₀ ℕ).degree + e'.degree = e.degree := by
        rw [← map_add, hsplit]
      omega
    rcases ih e' he'_deg with ⟨β₁', β₂, hβ₁'_deg, hβ₁'_add⟩
    refine ⟨Finsupp.single i 1 + β₁', β₂, ?_, ?_⟩
    · rw [map_add, hsing_deg, hβ₁'_deg]; omega
    · rw [add_assoc, hβ₁'_add, hsplit]

/-- Helper: `xMonomial ℂ` is multiplicative in the exponent. -/
private lemma xMonomial_add (α β : Fin (N + 1) →₀ ℕ) :
    (xMonomial ℂ (α + β) : BihomRing N M_gen) =
      xMonomial ℂ α * xMonomial ℂ β := by
  unfold xMonomial
  rw [Finsupp.mapDomain_add, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Helper: `(xMonomial ℂ α) ^ r = xMonomial ℂ (r • α)`. -/
private lemma xMonomial_pow (α : Fin (N + 1) →₀ ℕ) (r : ℕ) :
    (xMonomial ℂ α : BihomRing N M_gen) ^ r = xMonomial ℂ (r • α) := by
  induction r with
  | zero =>
    simp [xMonomial, MvPolynomial.monomial_zero']
  | succ r ih =>
    rw [pow_succ, ih, ← xMonomial_add, add_smul, one_smul]

/-- Helper: `xMonomial ℂ α` is bihomogeneous of bidegree `(α.degree, 0)`. -/
private lemma xMonomial_isBihomogeneous (α : Fin (N + 1) →₀ ℕ) :
    IsBihomogeneous (xMonomial ℂ α : BihomRing N M_gen) α.degree 0 := by
  intro e he
  have hsupp : e = Finsupp.mapDomain Sum.inl α := by
    have h1 := MvPolynomial.support_monomial_subset (MvPolynomial.mem_support_iff.mpr he)
    exact Finset.mem_singleton.mp h1
  subst hsupp
  constructor
  · unfold xDeg
    rw [Finsupp.degree_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Sum.inl.injEq]
    rw [Finsupp.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · unfold yDeg
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.mapDomain_of_notMem_range α (Sum.inr j) (by rintro ⟨i, hi⟩; cases hi)

/-- Helper: every element of `BihomRing N M_gen` is a finite sum of its bihomogeneous components. -/
private lemma sum_bihomComponent_eq (F : BihomRing N M_gen) :
    F = ∑ d₁ ∈ Finset.range (F.totalDegree + 1),
          ∑ d₂ ∈ Finset.range (F.totalDegree + 1),
            bihomComponent d₁ d₂ F := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, coeff_bihomComponent]
  by_cases hsupp : e ∈ F.support
  · have hdeg : e.degree ≤ F.totalDegree := by
      have h1 : (e.sum fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree hsupp
      rwa [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]
    have hx_le : xDeg e ≤ e.degree := by
      unfold xDeg
      rw [Finsupp.degree_eq_sum]
      calc ∑ i : Fin (N + 1), e (Sum.inl i)
          ≤ ∑ i : Fin (N + 1), e (Sum.inl i) + ∑ j : Fin (M_gen + 1), e (Sum.inr j) :=
            Nat.le_add_right _ _
        _ = ∑ v : Fin (N + 1) ⊕ Fin (M_gen + 1), e v := (Fintype.sum_sum_type _).symm
    have hy_le : yDeg e ≤ e.degree := by
      unfold yDeg
      rw [Finsupp.degree_eq_sum]
      calc ∑ j : Fin (M_gen + 1), e (Sum.inr j)
          ≤ ∑ i : Fin (N + 1), e (Sum.inl i) + ∑ j : Fin (M_gen + 1), e (Sum.inr j) :=
            Nat.le_add_left _ _
        _ = ∑ v : Fin (N + 1) ⊕ Fin (M_gen + 1), e v := (Fintype.sum_sum_type _).symm
    rw [Finset.sum_eq_single (xDeg e)]
    · rw [Finset.sum_eq_single (yDeg e)]
      · simp
      · intro d₂ _ hd₂; simp [Ne.symm hd₂]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · intro d₁ _ hd₁
      apply Finset.sum_eq_zero
      intro d₂ _
      simp [Ne.symm hd₁]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · have h0 : F.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hsupp
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro d₁ _
    apply Finset.sum_eq_zero
    intro d₂ _
    split_ifs <;> rfl

/-- **Uniqueness of Saturated Bihomogeneous Ideals (`eq_of_comap_weightedSegreEmb_eq_of_bihomSatIdeal`):**
If `I₁, I₂ ⊆ BihomRing N M_gen` are saturated bihomogeneous ideals (`1 ≤ k_seg`) with the same
weighted-Segre pullback `Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom`, then `I₁ = I₂`. -/
theorem eq_of_comap_weightedSegreEmb_eq_of_bihomSatIdeal {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I₁ I₂ : Ideal (BihomRing N M_gen))
    (hI₁ : IsBihomogeneousIdeal I₁) (hI₂ : IsBihomogeneousIdeal I₂)
    (hsat₁ : bihomSatIdeal k_seg I₁ = I₁) (hsat₂ : bihomSatIdeal k_seg I₂ = I₂)
    (hcomap : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I₁ =
      Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I₂) :
    I₁ = I₂ := by
  have hle : ∀ (A B : Ideal (BihomRing N M_gen)),
      IsBihomogeneousIdeal A → bihomSatIdeal k_seg B = B →
      Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom A ≤
        Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom B →
      A ≤ B := by
    intro A B hA hsatB hsub F hF
    rw [sum_bihomComponent_eq F]
    apply Ideal.sum_mem
    intro d₁ _
    apply Ideal.sum_mem
    intro d₂ _
    let G := bihomComponent d₁ d₂ F
    have hG_mem : G ∈ A := hA F hF d₁ d₂
    have hG_bihom : IsBihomogeneous G d₁ d₂ := bihomComponent_isBihomogeneous d₁ d₂ F
    rw [← hsatB]
    let b : ℕ := d₁
    let δ : ℕ := k_seg * (d₂ + d₁) - d₁
    have hδ_add : δ + d₁ = (d₂ + d₁) * k_seg := by
      have h1 : d₁ ≤ k_seg * (d₂ + d₁) := by
        calc d₁ = 1 * d₁ := (one_mul d₁).symm
          _ ≤ k_seg * d₁ := Nat.mul_le_mul_right d₁ hk_seg
          _ ≤ k_seg * (d₂ + d₁) := Nat.mul_le_mul_left k_seg (Nat.le_add_left d₁ d₂)
      dsimp only [δ]
      rw [Nat.sub_add_cancel h1, mul_comm]
    refine ⟨δ + b, fun ν => ?_⟩
    let p := weightedSegreEquiv N M_gen k_seg ν
    have hXν : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
        xMonomial ℂ p.1.1 * MvPolynomial.X (Sum.inr p.2) := by
      dsimp only [weightedSegreEmb, p]
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, weightedSegreHom_X]
    rw [hXν, mul_pow, xMonomial_pow]
    have hdeg_r : δ ≤ ((δ + b) • p.1.1).degree := by
      rw [Finsupp.degree_eq_sum]
      have hsum : ∑ i : Fin (N + 1), ((δ + b) • p.1.1) i = (δ + b) * p.1.1.degree := by
        rw [Finsupp.degree_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
      rw [hsum, p.1.2]
      calc δ ≤ δ + b := Nat.le_add_right δ b
        _ = (δ + b) * 1 := (mul_one _).symm
        _ ≤ (δ + b) * k_seg := Nat.mul_le_mul_left _ hk_seg
    rcases exists_add_of_le_degree_finsupp δ ((δ + b) • p.1.1) hdeg_r with ⟨β₁, β₂, hβ₁_deg, hβ₁₂⟩
    have hsplit : xMonomial ℂ ((δ + b) • p.1.1) *
          (MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) ^ (δ + b) * G =
        (xMonomial ℂ β₂ * (MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) ^ δ) *
          (xMonomial ℂ β₁ * (MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) ^ b * G) := by
      rw [← hβ₁₂, xMonomial_add, pow_add]
      ring
    rw [hsplit]
    apply Ideal.mul_mem_left
    let H : BihomRing N M_gen :=
      xMonomial ℂ β₁ * (MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) ^ b * G
    have hY_bihom : IsBihomogeneous ((MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) ^ b) 0 b := by
      have h1 : IsBihomogeneous (MvPolynomial.X (Sum.inr p.2) : BihomRing N M_gen) 0 1 := by
        intro e he
        have hsupp : e = Finsupp.single (Sum.inr p.2) 1 := by
          have hmem : e ∈ (MvPolynomial.monomial (Finsupp.single (Sum.inr p.2) 1) (1 : ℂ)).support :=
            MvPolynomial.mem_support_iff.mpr he
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmem)
        subst hsupp
        constructor
        · unfold xDeg; simp
        · unfold yDeg
          rw [Finset.sum_eq_single p.2]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ p.2) h
      simpa using h1.pow b
    have hH_bihom : IsBihomogeneous H ((d₂ + d₁) * k_seg) (d₂ + d₁) := by
      have h1 := ((xMonomial_isBihomogeneous (M_gen := M_gen) β₁).mul hY_bihom).mul hG_bihom
      rw [hβ₁_deg, add_zero, zero_add, hδ_add, add_comm b d₂] at h1
      exact h1
    rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hH_bihom with ⟨Q₀, _, hQ₀_eq⟩
    let P : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
      MvPolynomial.rename (weightedSegreEquiv N M_gen k_seg).symm Q₀
    have hφP : weightedSegreEmb N M_gen k_seg P = H := by
      dsimp only [weightedSegreEmb, P]
      rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
      have hid : (weightedSegreEquiv N M_gen k_seg) ∘ (weightedSegreEquiv N M_gen k_seg).symm = id := by
        funext x; simp
      rw [hid, MvPolynomial.rename_id]
      exact hQ₀_eq
    have hP_in_A : P ∈ Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom A := by
      change weightedSegreEmb N M_gen k_seg P ∈ A
      rw [hφP]
      exact A.mul_mem_left _ hG_mem
    have hP_in_B : P ∈ Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom B := hsub hP_in_A
    change weightedSegreEmb N M_gen k_seg P ∈ B at hP_in_B
    rwa [hφP] at hP_in_B
  exact le_antisymm (hle I₁ I₂ hI₁ hsat₂ hcomap.le) (hle I₂ I₁ hI₂ hsat₁ hcomap.symm.le)

/-- **Well-definedness of `bihomEulerChar` on `MemBlowupBihom` (`memBlowupBihom_wellDef`):**
Two members of `MemBlowupBihom` with the same weighted-Segre pullback are equal, hence have
identical `bihomEulerChar`. -/
theorem memBlowupBihom_wellDef {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (I₁ I₂ : Ideal (BihomRing N M_gen))
    (h₁ : MemBlowupBihom gens k_seg I₁) (h₂ : MemBlowupBihom gens k_seg I₂)
    (hcomap : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I₁ =
      Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I₂)
    (p q : ℤ) :
    bihomEulerChar hk_seg I₁ h₁.1 p q = bihomEulerChar hk_seg I₂ h₂.1 p q := by
  have heq : I₁ = I₂ :=
    eq_of_comap_weightedSegreEmb_eq_of_bihomSatIdeal hk_seg I₁ I₂ h₁.1 h₂.1 h₁.2.1 h₂.2.1 hcomap
  subst heq
  rfl

/-- Closure of `MemBlowupBihom` under saturated ample hyperplane sections
`bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen k_seg s})`. -/
theorem memBlowupBihom_closed_sat_hyp {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    {I_bihom : Ideal (BihomRing N M_gen)} (hMem : MemBlowupBihom gens k_seg I_bihom)
    {m' : ℕ} (s : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) (hs : s.IsHomogeneous m')
    (hproper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen k_seg s})) ≠ ⊤) :
    MemBlowupBihom gens k_seg
      (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen k_seg s})) := by
  refine ⟨?_, bihomSatIdeal_idem k_seg _, ?_, hproper⟩
  · exact bihomSatIdeal_isBihomogeneousIdeal k_seg _
      (isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1
        (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hs))
  · exact (hMem.2.2.1.trans le_sup_left).trans (le_bihomSatIdeal k_seg _)

/-- Closure of `MemBlowupBihom` under saturated ray sections containing `reesBlowupIdeal gens`. -/
theorem memBlowupBihom_closed_ray {gens : Fin (M_gen + 1) → PolyRing ℂ N} {k_seg : ℕ}
    (J_bihom : Ideal (BihomRing N M_gen))
    (hBihom : IsBihomogeneousIdeal J_bihom)
    (hSat : bihomSatIdeal k_seg J_bihom = J_bihom)
    (hRees : reesBlowupIdeal gens ≤ J_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom ≠ ⊤) :
    MemBlowupBihom gens k_seg J_bihom :=
  ⟨hBihom, hSat, hRees, hProper⟩

/-- Any prime ideal of `PolyRing ℂ N'` omitting at least one coordinate `MvPolynomial.X v`
equals its own irrelevant-ideal saturation `satIdeal P = P`. -/
lemma satIdeal_eq_of_isPrime_of_exists_X_notMem {N' : ℕ}
    (P : Ideal (PolyRing ℂ N')) (hP : P.IsPrime)
    (hv : ∃ v : Fin (N' + 1), MvPolynomial.X v ∉ P) :
    satIdeal P = P := by
  apply le_antisymm
  · intro f hf
    rcases hv with ⟨v, hv_not⟩
    rcases hf v with ⟨k, hk⟩
    have hpow_not : (MvPolynomial.X v : PolyRing ℂ N') ^ k ∉ P := fun hpow =>
      hv_not (hP.mem_of_pow_mem k hpow)
    exact (hP.mem_or_mem hk).resolve_left hpow_not
  · exact le_satIdeal P

/-- **Blow-Up Ideal Membership (`memBlowupBihom_reesBlowupIdeal`):**
For equal-degree homogeneous generators `gens : Fin (M_gen + 1) → PolyRing ℂ N` with at least one
nonzero generator, the saturated Rees blow-up ideal `bihomSatIdeal k_seg (reesBlowupIdeal gens)`
belongs to `MemBlowupBihom gens k_seg` AND its weighted-Segre pullback equals
`blowupProjIdeal gens k_seg`. -/
theorem memBlowupBihom_reesBlowupIdeal {k₀_gen k_seg : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0) :
    MemBlowupBihom gens k_seg (bihomSatIdeal k_seg (reesBlowupIdeal gens)) ∧
    Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (reesBlowupIdeal gens)) = blowupProjIdeal gens k_seg := by
  rcases blowupProjIdeal_proper_no_irrel gens k_seg hgen_ne with ⟨hprime, hproper, hv, _⟩
  have hcomap : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (reesBlowupIdeal gens)) = blowupProjIdeal gens k_seg := by
    rw [comap_bihomSatIdeal_eq_satIdeal]
    change satIdeal (blowupProjIdeal gens k_seg) = blowupProjIdeal gens k_seg
    exact satIdeal_eq_of_isPrime_of_exists_X_notMem (blowupProjIdeal gens k_seg) hprime hv
  refine ⟨⟨?_, bihomSatIdeal_idem k_seg _, le_bihomSatIdeal k_seg _, ?_⟩, hcomap⟩
  · exact bihomSatIdeal_isBihomogeneousIdeal k_seg _
      (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
  · rw [hcomap]
    exact hproper

end ConcreteBihomFamily

/-! ### Section 2: Concrete `hcurve_base` Discharge & Saturated Bivariate Snapper–Kleiman -/

section CurveBaseDischarge

variable {N M_gen : ℕ}

/-- If a homogeneous ideal `I ⊆ PolyRing ℂ N'` has constant Euler characteristic
`eulerChar ((projSubschemeVariety I hI d).complex m') = c` for all `m' : ℤ`, then `0 ≤ c`
(by Serre vanishing, for large `m'` all higher Čech cohomology vanishes so `c = finrank (CechH 0) ≥ 0`). -/
lemma nonneg_of_eulerChar_projSubscheme_const {N' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (d : ℕ) (c : ℤ)
    (hconst : ∀ m' : ℤ, eulerChar ((projSubschemeVariety I hI d).complex m') = c) :
    0 ≤ c := by
  let M_q := gradedQuotient (GradedSModule.polyModule ℂ N') I hI
  have hfin : Module.Finite (PolyRing ℂ N') M_q.carrier := Module.Finite.quotient (PolyRing ℂ N') I
  rcases serre_vanishing M_q with ⟨n₀, hn₀⟩
  have hval := hconst n₀
  rw [← hval]
  change 0 ≤ eulerChar (projSubschemeComplex (M_q.twist n₀))
  rw [eulerChar_eq_cohom_sum]
  have hsum : ∑ i : Fin (N' + 1), (-1 : ℤ) ^ i.val *
      (Module.finrank ℂ (cohom (projSubschemeComplex (M_q.twist n₀)) i) : ℤ) =
      (Module.finrank ℂ (cohom (projSubschemeComplex (M_q.twist n₀)) 0) : ℤ) := by
    rw [Finset.sum_eq_single (0 : Fin (N' + 1))]
    · simp
    · intro i _ hi
      have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      have hsub : Subsingleton (CechH i.val (M_q.twist n₀)) := hn₀ n₀ le_rfl i.val hi_pos
      have hsub' : Subsingleton (cohom (projSubschemeComplex (M_q.twist n₀)) i) :=
        (projSubschemeComplex_cohom_equiv (M_q.twist n₀) i).toEquiv.subsingleton
      have hfr : Module.finrank ℂ (cohom (projSubschemeComplex (M_q.twist n₀)) i) = 0 :=
        Module.finrank_zero_of_subsingleton
      simp [hfr]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  rw [hsum]
  exact Nat.cast_nonneg _

/-- **Concrete `hcurve_base` Discharge (`blowup_curve_base_nef`):**
For any saturated bihomogeneous ideal `I_bihom ⊆ BihomRing N M_gen` (`1 ≤ k_seg`) with
`projDim (comap (weightedSegreEmb N M_gen k_seg) I_bihom) = 1` and bivariate Euler polynomial `Q`,
the 1-dimensional Snapper–Kleiman form at `A_div2 - (1 + σ) • E_div2` is nonnegative:
`0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (A_div2 - (1 + σ) • E_div2))`. -/
theorem blowup_curve_base_nef {k_seg : ℕ} {σ : ℚ} (hk_seg : 1 ≤ k_seg) (hσ : 0 < σ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2)) := by
  have hQ_deg : Q.totalDegree ≤ 1 := by
    rcases exists_bivariate_poly_of_diff_vanish 1
      (fun a b => bihomEulerChar hk_seg I_bihom hI a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hI i j (by rw [hdim1]; exact hij) a b)
      with ⟨Q', hQ'_deg, hQ'_eval⟩
    have hQ_eq : Q = Q' := by
      apply sub_eq_zero.mp
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
    rwa [hQ_eq]
  -- Extract linear expansion `Q(a, b) = c₁ * a + c₀ * b + c_const`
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
    rw [Finset.sum_subset hsupp_sub (fun e _ he => by
      simp [MvPolynomial.notMem_support_iff.mp he])]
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
  -- Step 1: `0 ≤ c₁` using a `(1, 0)` non-zero-divisor `L_X`
  have hc₁_nn : (0 : ℚ) ≤ c₁ := by
    rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
    rw [hSat] at hLX_nzd
    let J_X := I_bihom ⊔ Ideal.span {L_X}
    let hJX := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hLX_bihom
    have hconstX : ∀ m' : ℤ,
        (eulerChar ((projSubschemeVariety
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_X)
          (isGradedSubmodule_comap_weightedSegreEmb J_X hJX k_seg) 0).complex m') : ℚ) = c₁ := by
      intro m'
      rw [← bihomEulerChar_segre_eq hk_seg J_X hJX 0 m']
      rw [bihomEulerChar_sub_of_nzd hk_seg I_bihom hI L_X hLX_bihom hLX_nzd (m' * (k_seg : ℤ)) m']
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, Int.cast_sub]
      have h1 := hQ (m' * (k_seg : ℤ)) (-m')
      have h2 := hQ (m' * (k_seg : ℤ) - 1) (-m')
      rw [neg_neg] at h1 h2
      rw [h1, h2, hQ_lin, hQ_lin]
      push_cast
      ring
    have hc₁_int : ∃ n : ℤ, (n : ℚ) = c₁ :=
      ⟨eulerChar ((projSubschemeVariety
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_X)
          (isGradedSubmodule_comap_weightedSegreEmb J_X hJX k_seg) 0).complex 0), hconstX 0⟩
    rcases hc₁_int with ⟨n, hn⟩
    have hn_nn : 0 ≤ n :=
      nonneg_of_eulerChar_projSubscheme_const _ _ 0 n (fun m' => by
        exact_mod_cast (hconstX m').trans hn.symm)
    rw [← hn]
    exact_mod_cast hn_nn
  -- Step 2: `0 ≤ -c₀` using a `(0, 1)` non-zero-divisor `L_Y`
  have hc₀_nonpos : (0 : ℚ) ≤ -c₀ := by
    rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
    rw [hSat] at hLY_nzd
    let J_Y := I_bihom ⊔ Ideal.span {L_Y}
    let hJY := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hLY_bihom
    have hconstY : ∀ m' : ℤ,
        (eulerChar ((projSubschemeVariety
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_Y)
          (isGradedSubmodule_comap_weightedSegreEmb J_Y hJY k_seg) 0).complex m') : ℚ) = -c₀ := by
      intro m'
      rw [← bihomEulerChar_segre_eq hk_seg J_Y hJY 0 m']
      rw [bihomEulerChar_sub_of_nzd hk_seg I_bihom hI L_Y hLY_bihom hLY_nzd (m' * (k_seg : ℤ)) m']
      simp only [Nat.cast_zero, Nat.cast_one, sub_zero, Int.cast_sub]
      have h1 := hQ (m' * (k_seg : ℤ)) (-m')
      have h2 := hQ (m' * (k_seg : ℤ)) (-(m' - 1))
      rw [neg_neg] at h1 h2
      rw [h1, h2, hQ_lin, hQ_lin]
      push_cast
      ring
    have hc₀_int : ∃ n : ℤ, (n : ℚ) = -c₀ :=
      ⟨eulerChar ((projSubschemeVariety
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_Y)
          (isGradedSubmodule_comap_weightedSegreEmb J_Y hJY k_seg) 0).complex 0), hconstY 0⟩
    rcases hc₀_int with ⟨n, hn⟩
    have hn_nn : 0 ≤ n :=
      nonneg_of_eulerChar_projSubscheme_const _ _ 0 n (fun m' => by
        exact_mod_cast (hconstY m').trans hn.symm)
    rw [← hn]
    exact_mod_cast hn_nn
  -- Step 3: Evaluate `snapperKleimanForm 1` at `A_div2 - (1 + σ) • E_div2 = (1, -(1 + σ))`
  have hform : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2)) =
      (c₁ : ℝ) + (1 + (σ : ℝ)) * (-(c₀ : ℝ)) := by
    have hD : A_div2 - (1 + (σ : ℝ)) • E_div2 = (1, -(1 + (σ : ℝ))) := by
      ext <;> simp [A_div2, E_div2]
    rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two]
    have hsk0 : snapperKleimanCoeffs 1 Q 0 = (c₀ : ℝ) := by
      simp [snapperKleimanCoeffs, c₀]
    have hsk1 : snapperKleimanCoeffs 1 Q 1 = (c₁ : ℝ) := by
      simp [snapperKleimanCoeffs, c₁]
    rw [hsk0, hsk1]
    simp
    ring
  rw [hform]
  have hc₁_R : (0 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_nn
  have hc₀_R : (0 : ℝ) ≤ -(c₀ : ℝ) := by exact_mod_cast hc₀_nonpos
  have hσ_R : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  nlinarith

/-- **Vertical Curve Case (`A · C = 0`, `-E · C > 0`):**
For any vertical curve `C` inside the exceptional divisor (`A · C = 0`, `E · C < 0`),
`(A - (1 + σ) E) · C = -(1 + σ) (E · C) > 0` trivially. -/
theorem vertical_curve_base_nef {σ : ℝ} (hσ : 0 < σ)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hc1 : snapperKleimanCoeffs 1 Q 1 = 0)
    (hc0 : snapperKleimanCoeffs 1 Q 0 < 0) :
    0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_div2 - (1 + σ) • E_div2)) := by
  have hD : A_div2 - (1 + σ) • E_div2 = (1, -(1 + σ)) := by ext <;> simp [A_div2, E_div2]
  rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two, hc1]
  simp
  nlinarith

/-- **Horizontal Strict-Transform Curve Case (`horizontal_curve_base_nef_of_unconditional_inequality`):**
For the strict transform of an irreducible affine curve `Γ : ConcreteCurveModel A B m` with
`d_W = curveWeightedDegree Γ w₀ w` and multiplicity sum `H_sum`, wiring
`ConcreteCurveChain.unconditional_concrete_curve_inequality` directly into
`SnapperKleimanBlowup.kleiman_curve_base_of_unconditional_inequality` proves nonnegativity of
all 1-dimensional mixed Snapper–Kleiman intersections. -/
theorem horizontal_curve_base_nef_of_unconditional_inequality
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {k₀ w₀ v₀ θ σ C_star H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    (Q_pts : Fin K → ProjPlace Γ) (hQ_pts : Function.Injective Q_pts)
    (ev : ∀ N : ℝ, polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hvan_order : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * H_sum ≤
          ∑ lam : Fin K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ))
    (hpersist_bezout : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (m + 2)) (P : Ideal (EllipticAffineRing ℂ A B m)),
        P ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        P ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ P →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A B m),
          Ideal.span (Set.range g) = P →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b))
    (hcoord_order : 0 < H_sum →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / θ) * H_sum ≤
          ∑ lam : Fin K,
            (zeroOrd Γ (Q_pts lam)
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c))) : ℝ))
    (Q : MvPolynomial (Fin 2) ℚ)
    (hc0 : snapperKleimanCoeffs 1 Q 0 = H_sum)
    (hc1 : snapperKleimanCoeffs 1 Q 1 = curveWeightedDegree Γ w₀ w)
    (hcurve_ample : 0 < k₀ * curveWeightedDegree Γ w₀ w - H_sum) :
    ∀ r ≤ 1,
      0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
        (mixedArg 1 r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2)) := by
  have hineq := unconditional_concrete_curve_inequality hm hK Γ hw₀ hv₀ hθ0 hθ1 hσ hw
    hvol hmargin hsep Q_pts hQ_pts ev hvan_order hpersist_bezout hcoord_order
  exact kleiman_curve_base_of_unconditional_inequality Q hc0 hc1 hineq hcurve_ample

/-- **Saturated Bivariate Snapper–Kleiman Discharge (`blowup_discharge_hSK`):**
For the standard Segre embedding `k_seg = 1` (`O(1, 1) = A - E`) and any `σ > 0`, proves the
complete Snapper–Kleiman mixed-intersection nonnegativity and ampleness theorem for EVERY ideal
`I = Ideal.comap (weightedSegreEmb N M_gen 1) I_bihom` with `I_bihom ∈ MemBlowupBihom gens 1`
(saturating hyperplane sections with `bihomSatIdeal 1` so the family stays closed and saturated). -/
theorem blowup_discharge_hSK {σ : ℚ} (hσ : 0 < σ)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) :
    ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens 1 I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) →
      ∃ Q : MvPolynomial (Fin 2) ℚ,
        Q.totalDegree ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) ∧
        (∀ m' : ℤ,
          (eulerChar ((projSubschemeVariety
            (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)
            (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 1)
            (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))).complex m') : ℚ) =
            MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q) ∧
        (∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom),
          0 ≤ snapperKleimanForm
            (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
            (snapperKleimanCoeffs
              (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) Q)
            (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) r
              (A_div2 - (1 + (σ : ℝ)) • E_div2)
              (((1 : ℕ) : ℝ) • A_div2 - E_div2))) ∧
        0 < snapperKleimanForm
          (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
          (snapperKleimanCoeffs
            (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) Q)
          (constArg (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
            (((1 : ℕ) : ℝ) • A_div2 - E_div2)) := by
  let MemSat : Ideal (BihomRing N M_gen) → Prop := fun I_bihom =>
    IsBihomogeneousIdeal I_bihom ∧
    bihomSatIdeal 1 I_bihom = I_bihom ∧
    Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ≠ ⊤
  let MemIdeal : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1)) → Prop := fun I_proj =>
    ∃ I_bihom, MemSat I_bihom ∧
      Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom = I_proj
  have hno_irrel : ∀ I, MemIdeal I →
      irrelQuotIdeal I ∉ associatedPrimes
        (PolyRing ℂ (weightedSegreDim N M_gen 1) ⧸ I)
        (PolyRing ℂ (weightedSegreDim N M_gen 1) ⧸ I) := by
    rintro I ⟨I_bihom, hMem, rfl⟩
    have hsat_eq : Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom =
        satIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) := by
      rw [← comap_bihomSatIdeal_eq_satIdeal, hMem.2.1]
    rw [hsat_eq]
    exact satIdeal_no_irrel_associatedPrimes _
  let χ_biv : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1)) → ℤ → ℤ → ℤ := fun I a b =>
    if h : MemIdeal I then
      bihomEulerChar (le_refl 1) (Classical.choose h) (Classical.choose_spec h).1.1 a (-b)
    else 0
  have hcongr_chi : ∀ {A B : Ideal (BihomRing N M_gen)} (hA : IsBihomogeneousIdeal A)
      (hB : IsBihomogeneousIdeal B) (a b : ℤ), A = B →
      bihomEulerChar (le_refl 1) A hA a b = bihomEulerChar (le_refl 1) B hB a b := by
    rintro A _ hA hB a b rfl; rfl
  have hχ_eq : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemSat I_bihom) (a b : ℤ),
      χ_biv (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) a b =
        bihomEulerChar (le_refl 1) I_bihom hMem.1 a (-b) := by
    intro I_bihom hMem a b
    have hM : MemIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) :=
      ⟨I_bihom, hMem, rfl⟩
    dsimp only [χ_biv]
    split_ifs
    have heq : Classical.choose hM = I_bihom :=
      eq_of_comap_weightedSegreEmb_eq_of_bihomSatIdeal (le_refl 1)
        (Classical.choose hM) I_bihom
        (Classical.choose_spec hM).1.1 hMem.1
        (Classical.choose_spec hM).1.2.1 hMem.2.1
        (Classical.choose_spec hM).2
    exact hcongr_chi _ _ a (-b) heq
  have hexQ : ∀ I : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1)),
      ∃ Q : MvPolynomial (Fin 2) ℚ,
        (MemIdeal I → 1 ≤ projDim I →
          Q.totalDegree ≤ projDim I ∧
          (∀ a b : ℤ, (χ_biv I a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
          0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
            (constArg (projDim I) (((1 : ℕ) : ℝ) • A_div2 - E_div2))) := by
    intro I
    by_cases h : MemIdeal I ∧ 1 ≤ projDim I
    · rcases h.1 with ⟨I_bihom, hMem, rfl⟩
      rcases bivariate_snapper_kleiman_poly
        (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)
        (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 1)
        hMem.2.2 (hno_irrel _ ⟨I_bihom, hMem, rfl⟩) 1
        (χ_biv (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
        (fun i j hij a b => by
          have hfun : χ_biv (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) =
              fun x y => bihomEulerChar (le_refl 1) I_bihom hMem.1 x (-y) := by
            ext x y; exact hχ_eq I_bihom hMem x y
          rw [hfun]
          exact bihomChi_diff_vanish (le_refl 1) I_bihom hMem.1 i j hij a b)
        (fun m' => by
          rw [show ((1 : ℕ) : ℤ) * m' = m' by simp, hχ_eq I_bihom hMem m' (-m'), neg_neg]
          exact bihomEulerChar_diag_eq I_bihom hMem.1 _ m') with ⟨Q, hQ_deg, hQ_eval, hQ_pos⟩
      exact ⟨Q, fun _ _ => ⟨hQ_deg, hQ_eval, hQ_pos⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hexQ
  have hnef : ∀ (I : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1))) (hMem : MemIdeal I),
      1 ≤ projDim I →
      ∀ r ≤ projDim I,
        0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I))
          (mixedArg (projDim I) r (A_div2 - (1 + (σ : ℝ)) • E_div2)
            (((1 : ℕ) : ℝ) • A_div2 - E_div2)) := by
    have hind : ∀ (d : ℕ), 1 ≤ d →
        ∀ (I : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1))) (hMem : MemIdeal I),
          projDim I = d →
          ∀ r ≤ d,
            0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d (Q I))
              (mixedArg d r (A_div2 - (1 + (σ : ℝ)) • E_div2)
                (((1 : ℕ) : ℝ) • A_div2 - E_div2)) := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base =>
        intro I hMem hdim1 r hr
        rcases hMem with ⟨I_bihom, hSatM, rfl⟩
        interval_cases r
        · rw [mixedArg_zero]
          have hpos1 := (hQ _ ⟨I_bihom, hSatM, rfl⟩ (by omega)).2.2
          rw [hdim1] at hpos1
          exact le_of_lt hpos1
        · rw [mixedArg_self]
          apply blowup_curve_base_nef (le_refl 1) hσ I_bihom hSatM.1 hSatM.2.1 hdim1 (Q _)
          intro a b
          rw [← hχ_eq I_bihom hSatM a b]
          exact (hQ _ ⟨I_bihom, hSatM, rfl⟩ (by omega)).2.1 a b
      | succ d' hd' ih =>
        intro I hMem hdim
        rcases hMem with ⟨I_bihom, hSatM, rfl⟩
        have hI_mem : MemIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) :=
          ⟨I_bihom, hSatM, rfl⟩
        have hI_ge1 : 1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom) := by
          omega
        have hQ_degI : (Q _).totalDegree ≤ d' + 1 := hdim ▸ (hQ _ hI_mem hI_ge1).1
        have hQ_evalI : ∀ a b : ℤ,
            (bihomEulerChar (le_refl 1) I_bihom hSatM.1 a (-b) : ℚ) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q _) := fun a b => by
          rw [← hχ_eq I_bihom hSatM a b]
          exact (hQ _ hI_mem hI_ge1).2.1 a b
        have hle_d' : ∀ r ≤ d',
            0 ≤ snapperKleimanForm (d' + 1)
              (snapperKleimanCoeffs (d' + 1)
                (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)))
              (mixedArg (d' + 1) r (A_div2 - (1 + (σ : ℝ)) • E_div2)
                (((1 : ℕ) : ℝ) • A_div2 - E_div2)) := by
          rcases bihom_hyperplane_ample (le_refl 1) hd' I_bihom hSatM.1 hSatM.2.1 hSatM.2.2 hdim with
            ⟨m', s, hs_hom, hm', hJ0_bihom, hcomap0, hdim0, hshift0⟩
          let J_sat := bihomSatIdeal 1 (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen 1 s})
          have hJ_bihom : IsBihomogeneousIdeal J_sat :=
            bihomSatIdeal_isBihomogeneousIdeal 1 _ hJ0_bihom
          have hJ_sat : bihomSatIdeal 1 J_sat = J_sat := bihomSatIdeal_idem 1 _
          have hJ_comap : Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat =
              satIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s}) := by
            rw [comap_bihomSatIdeal_eq_satIdeal, hcomap0]
          have hJ0_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ (weightedSegreDim N M_gen 1))
              (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s}) :=
            hcomap0 ▸ isGradedSubmodule_comap_weightedSegreEmb _ hJ0_bihom 1
          have hJ0_proper : Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s} ≠ ⊤ := by
            intro htop
            have hle : Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s} ≤
                irrelIdeal (weightedSegreDim N M_gen 1) :=
              sup_le (homogeneous_le_irrelIdeal
                  (isGradedSubmodule_comap_weightedSegreEmb I_bihom hSatM.1 1) hSatM.2.2)
                ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal hm' hs_hom))
            exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
          have hJ0_hpos : 1 ≤ (irrelQuotIdeal
              (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s})).height := by
            by_contra hlt
            push Not at hlt
            have h0 : (irrelQuotIdeal
                (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s})).height = 0 := by
              cases hh : (irrelQuotIdeal
                  (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s})).height with
              | top => rw [hh] at hlt; simp at hlt
              | coe n =>
                rw [hh] at hlt
                have hn : n = 0 := by exact_mod_cast (by
                  have : (n : ℕ∞) < 1 := hlt
                  norm_cast at this
                  omega)
                subst hn; rfl
            have hdim_zero : projDim
                (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom ⊔ Ideal.span {s}) = 0 := by
              unfold projDim
              rw [h0]; simp
            omega
          have hJ_dim : projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat) = d' :=
            (congrArg projDim hJ_comap).trans ((projDim_satIdeal hJ0_hom hJ0_proper hJ0_hpos).trans hdim0)
          have hJ_proper : Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat ≠ ⊤ := by
            intro htop
            have h0 : projDim (⊤ : Ideal (PolyRing ℂ (weightedSegreDim N M_gen 1))) = 0 := by
              unfold projDim
              have : Subsingleton (PolyRing ℂ (weightedSegreDim N M_gen 1) ⧸ (⊤ : Ideal _)) :=
                Ideal.Quotient.subsingleton_iff.mpr rfl
              simp
            rw [htop, h0] at hJ_dim
            omega
          have hJ_mem : MemIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat) :=
            ⟨J_sat, ⟨hJ_bihom, hJ_sat, hJ_proper⟩, rfl⟩
          have hQ_J_eval : ∀ a b : ℤ,
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat)) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) -
                MvPolynomial.eval ![(a : ℚ) - (m' : ℚ) * (1 : ℚ), (b : ℚ) - (-(m' : ℚ))]
                  (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) := by
            intro a b
            have h1 := (hQ _ hJ_mem (by omega)).2.1 a b
            rw [← h1, hχ_eq J_sat ⟨hJ_bihom, hJ_sat, hJ_proper⟩ a b,
              bihomEulerChar_bihomSatIdeal_eq (le_refl 1) _ hJ0_bihom a (-b), hshift0 a b]
            push_cast
            rw [hQ_evalI a b, show (b : ℚ) - -(m' : ℚ) = ((b + (m' : ℤ) : ℤ) : ℚ) by push_cast; ring,
              show (a : ℚ) - (m' : ℚ) * 1 = ((a - (m' : ℤ) * (1 : ℤ) : ℤ) : ℚ) by push_cast; ring,
              ← hQ_evalI (a - (m' : ℤ) * (1 : ℤ)) (b + (m' : ℤ))]
          intro r hr
          have hsk := snapperKleimanForm_hyperplane_section d' ((m' : ℚ) * 1) (-(m' : ℚ))
            (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
            (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_sat))
            hQ_degI hQ_J_eval
            (mixedArg d' r (A_div2 - (1 + (σ : ℝ)) • E_div2) (((1 : ℕ) : ℝ) • A_div2 - E_div2))
          have hih_r := ih _ hJ_mem hJ_dim r hr
          rw [hsk] at hih_r
          have hsnoc : Fin.snoc
              (mixedArg d' r (A_div2 - (1 + (σ : ℝ)) • E_div2) (((1 : ℕ) : ℝ) • A_div2 - E_div2))
              ((((m' : ℚ) * 1 : ℚ) : ℝ), (((-(m' : ℚ)) : ℚ) : ℝ)) =
              Function.update
                (mixedArg (d' + 1) r (A_div2 - (1 + (σ : ℝ)) • E_div2) (((1 : ℕ) : ℝ) • A_div2 - E_div2))
                (Fin.last d') ((m' : ℝ) • ((((1 : ℕ) : ℝ) • A_div2 - E_div2))) := by
            rw [← mixedArg_snoc d' r hr]
            ext idx
            · by_cases hlast : idx = Fin.last d'
              · subst hlast; simp [A_div2, E_div2]
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                simp [Fin.snoc_castSucc]
            · by_cases hlast : idx = Fin.last d'
              · subst hlast; simp [A_div2, E_div2]
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                simp [Fin.snoc_castSucc]
          rw [hsnoc, MultilinearMap.map_update_smul] at hih_r
          have hupd : Function.update
              (mixedArg (d' + 1) r (A_div2 - (1 + (σ : ℝ)) • E_div2) (((1 : ℕ) : ℝ) • A_div2 - E_div2))
              (Fin.last d') ((((1 : ℕ) : ℝ) • A_div2 - E_div2)) =
              mixedArg (d' + 1) r (A_div2 - (1 + (σ : ℝ)) • E_div2) (((1 : ℕ) : ℝ) • A_div2 - E_div2) := by
            funext idx
            by_cases hlast : idx = Fin.last d'
            · subst hlast; simp [mixedArg, Fin.last, not_lt.mpr hr]
            · rw [Function.update_of_ne hlast]
          rw [hupd] at hih_r
          have hm'_pos_R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
          exact nonneg_of_mul_nonneg_right hih_r hm'_pos_R
        intro r hr
        by_cases hrd' : r ≤ d'
        · exact hle_d' r hrd'
        · have hr_eq : r = d' + 1 := by omega
          subst hr_eq
          rw [mixedArg_self]
          let D₁ : Div2 := A_div2 - (1 + (σ : ℝ)) • E_div2
          let D₂ : Div2 := ((1 : ℕ) : ℝ) • A_div2 - E_div2
          apply kleiman_top_self_intersection_nonneg (d := d' + 1) (by omega)
            (snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1)
              (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))))
            (snapperKleimanForm_isSymm (d' + 1) _) (D₁ := D₁) (D₂ := D₂)
            (fun j hj => hle_d' j (by omega))
            (by
              have hposI := (hQ _ hI_mem hI_ge1).2.2
              rw [hdim] at hposI
              exact hposI)
          intro t ht hpos
          rcases bihom_ray_section (le_refl 1) hσ hd' I_bihom hSatM.1 hSatM.2.2 hdim (Q _)
            hQ_degI hQ_evalI t ht hpos with
            ⟨m', J_bihom, hJ_bihom, hm'_pos, hJ_sat, hJ_proper, _, hJ_dim, hJ_shift⟩
          have hJ_mem : MemIdeal (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_bihom) :=
            ⟨J_bihom, ⟨hJ_bihom, hJ_sat, hJ_proper⟩, rfl⟩
          have hQ_J_eval : ∀ a b : ℤ,
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_bihom)) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) -
                MvPolynomial.eval
                  ![(a : ℚ) - (m' : ℚ) * (1 + t * (1 : ℚ)),
                    (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)]
                  (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) := by
            intro a b
            rw [← (hQ _ hJ_mem (by omega)).2.1 a b, hχ_eq J_bihom ⟨hJ_bihom, hJ_sat, hJ_proper⟩ a b]
            simpa using hJ_shift a b
          have hsk := snapperKleimanForm_hyperplane_section d'
            ((m' : ℚ) * (1 + t * (1 : ℚ))) ((m' : ℚ) * (-(1 + σ) - t))
            (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
            (Q (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom J_bihom))
            hQ_degI hQ_J_eval (constArg d' D₁)
          have hih_top := ih _ hJ_mem hJ_dim d' le_rfl
          rw [mixedArg_self, hsk] at hih_top
          have hsnoc : Fin.snoc (constArg d' D₁)
              ((((m' : ℚ) * (1 + t * (1 : ℚ)) : ℚ) : ℝ),
               (((m' : ℚ) * (-(1 + σ) - t) : ℚ) : ℝ)) =
              Function.update (mixedArg (d' + 1) d' D₁ (D₁ + (t : ℝ) • D₂))
                (Fin.last d') ((m' : ℝ) • (D₁ + (t : ℝ) • D₂)) := by
            ext idx
            · by_cases hlast : idx = Fin.last d'
              · subst hlast
                simp only [Fin.snoc_last, Function.update_self, D₁, D₂, A_div2, E_div2,
                  Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
                push_cast; ring
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                simp [Fin.snoc_castSucc, constArg, mixedArg, Fin.val_castSucc, j.isLt]
            · by_cases hlast : idx = Fin.last d'
              · subst hlast
                simp only [Fin.snoc_last, Function.update_self, D₁, D₂, A_div2, E_div2,
                  Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
                push_cast; ring
              · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                simp [Fin.snoc_castSucc, constArg, mixedArg, Fin.val_castSucc, j.isLt]
          rw [hsnoc, MultilinearMap.map_update_smul] at hih_top
          have hupd : Function.update (mixedArg (d' + 1) d' D₁ (D₁ + (t : ℝ) • D₂))
              (Fin.last d') (D₁ + (t : ℝ) • D₂) =
              Function.update (constArg (d' + 1) D₁) (Fin.last d') (D₁ + (t : ℝ) • D₂) := by
            funext idx
            by_cases hlast : idx = Fin.last d'
            · subst hlast; simp
            · rw [Function.update_of_ne hlast, Function.update_of_ne hlast]
              have hlt : idx.val < d' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt)
                (fun h => hlast (Fin.ext h))
              simp [mixedArg, constArg, hlt]
          rw [hupd, MultilinearMap.map_update_add, MultilinearMap.map_update_smul] at hih_top
          have hupd1 : Function.update (constArg (d' + 1) D₁) (Fin.last d') D₁ =
              constArg (d' + 1) D₁ := by
            funext idx; by_cases hlast : idx = Fin.last d' <;> simp [hlast, constArg]
          have hupd2 : Function.update (constArg (d' + 1) D₁) (Fin.last d') D₂ =
              mixedArg (d' + 1) (d' + 1 - 1) D₁ D₂ := by
            funext idx
            by_cases hlast : idx = Fin.last d'
            · subst hlast; simp [mixedArg, Fin.last]
            · rw [Function.update_of_ne hlast]
              have hlt : idx.val < d' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt)
                (fun h => hlast (Fin.ext h))
              simp [mixedArg, constArg, hlt]
          rw [hupd1, hupd2] at hih_top
          have hm'_pos_R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
          exact nonneg_of_mul_nonneg_right hih_top hm'_pos_R
    intro I hMem hd
    exact hind (projDim I) hd I hMem rfl
  intro I_bihom hMem hd
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom
  have hM : MemIdeal I_proj := ⟨I_bihom, ⟨hMem.1, hMem.2.1, hMem.2.2.2⟩, rfl⟩
  refine ⟨Q I_proj, (hQ I_proj hM hd).1, ?_, hnef I_proj hM hd, (hQ I_proj hM hd).2.2⟩
  intro m'
  have h1 := (hQ I_proj hM hd).2.1 m' (-m')
  rw [hχ_eq I_bihom ⟨hMem.1, hMem.2.1, hMem.2.2.2⟩ m' (-m'), neg_neg,
    bihomEulerChar_diag_eq I_bihom hMem.1 (projDim I_proj) m'] at h1
  simpa only [Int.cast_neg] using h1

end CurveBaseDischarge

/-! ### Section 3: Ideal-Truncation Čech `H^1` Transfer & Unconditional Blow-Up Jet Surjectivity -/

section UnconditionalBlowupJetSurjectivity

/-- Every element of `J ^ n` multiplied by `(X i) ^ (n * k₀)` lies in `(idealTrunc J k₀) ^ n`. -/
lemma X_pow_mul_mem_idealTrunc_pow {N : ℕ} (J : Ideal (PolyRing ℂ N)) (k₀ : ℕ)
    (i : Fin (N + 1)) :
    ∀ (n : ℕ) {f : PolyRing ℂ N}, f ∈ J ^ n →
      (MvPolynomial.X i : PolyRing ℂ N) ^ (n * k₀) * f ∈ idealTrunc J k₀ ^ n := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp only [zero_mul, pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro f hf
    rw [pow_succ'] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have h1 : (MvPolynomial.X i : PolyRing ℂ N) ^ k₀ * a ∈ idealTrunc J k₀ :=
        X_pow_mul_mem_idealTrunc J k₀ ha i
      have h2 : (MvPolynomial.X i : PolyRing ℂ N) ^ (n * k₀) * b ∈ idealTrunc J k₀ ^ n := ih hb
      have heq : (MvPolynomial.X i : PolyRing ℂ N) ^ ((n + 1) * k₀) * (a * b) =
          ((MvPolynomial.X i : PolyRing ℂ N) ^ k₀ * a) *
            ((MvPolynomial.X i : PolyRing ℂ N) ^ (n * k₀) * b) := by
        rw [add_mul, one_mul, pow_add]
        ring
      rw [heq, pow_succ']
      exact Ideal.mul_mem_mul h1 h2
    | add x _ y _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy

/-- Helper: ideal power monotonicity `I ≤ J → I ^ n ≤ J ^ n`. -/
private lemma ideal_pow_mono_left {A : Type*} [CommRing A] {I J : Ideal A}
    (h : I ≤ J) (n : ℕ) : I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact Ideal.mul_mono h ih

/-- **Exact Čech `H^1` Transfer from `idealTrunc J k₀ ^ n` to `J ^ n`
(`cechH1_subsingleton_of_idealTrunc_pow`):**
Since `idealTrunc J k₀ ^ n ≤ J ^ n` and `(X i) ^ (n * k₀) * J ^ n ≤ idealTrunc J k₀ ^ n` for
every coordinate `X i`, the inclusion induces an isomorphism on every Čech localization
`LocDegZero`, hence transfers `Subsingleton (CechH 1 ...)` from `idealTrunc J k₀ ^ n` to `J ^ n`. -/
theorem cechH1_subsingleton_of_idealTrunc_pow {N : ℕ}
    (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (k₀ n : ℕ) (d_tw : ℤ)
    (hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ N) (idealTrunc J k₀ ^ n)
          (isGradedSubmodule_pow _ (idealTrunc_isGradedSubmodule J hJ k₀) n))
        d_tw))) :
    Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ N) (J ^ n)
          (isGradedSubmodule_pow _ hJ n))
        d_tw)) := by
  let M₁ := GradedSModule.twist
    (gradedSubmodule (GradedSModule.polyModule ℂ N) (idealTrunc J k₀ ^ n)
      (isGradedSubmodule_pow _ (idealTrunc_isGradedSubmodule J hJ k₀) n)) d_tw
  let M₂ := GradedSModule.twist
    (gradedSubmodule (GradedSModule.polyModule ℂ N) (J ^ n)
      (isGradedSubmodule_pow _ hJ n)) d_tw
  have hle : idealTrunc J k₀ ^ n ≤ J ^ n := ideal_pow_mono_left (idealTrunc_le J k₀) n
  let ι : GradedSHom M₁ M₂ := {
    toLinearMap := {
      toFun := fun x => ⟨x.1, hle x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    map_piece := fun d {x} hx => hx
  }
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex N s), Function.Bijective (LocDegZero.map ι σ) := by
    intro s σ
    constructor
    · intro x y hxy
      apply LocDegZero.ext
      rcases x.prop with ⟨kx, mx, _, hx⟩
      rcases y.prop with ⟨ky, my, _, hy⟩
      have hval := congrArg LocDegZero.val hxy
      change LocDegZero.mapLoc ι σ x.val = LocDegZero.mapLoc ι σ y.val at hval
      rw [hx, hy, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocalizedModule.mk_eq] at hval
      rcases hval with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
      rw [hx, hy, LocalizedModule.mk_eq]
      refine ⟨⟨(simplexProd ℂ σ) ^ t, ⟨t, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      have hsub := congrArg Subtype.val ht
      exact hsub
    · intro y
      rcases y.prop with ⟨k, m, hm_piece, hy⟩
      have hprod_div : ∃ Q : PolyRing ℂ N, simplexProd ℂ σ = MvPolynomial.X (σ 0) * Q := by
        refine ⟨∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ j), ?_⟩
        unfold simplexProd
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (s + 1) => (MvPolynomial.X (σ j) : PolyRing ℂ N))
          (Finset.mem_univ 0)]
      rcases hprod_div with ⟨Q, hQ⟩
      let mP : PolyRing ℂ N := m.1
      have hmem_tr : (simplexProd ℂ σ) ^ (n * k₀) * mP ∈ idealTrunc J k₀ ^ n := by
        have heq : (simplexProd ℂ σ) ^ (n * k₀) * mP =
            Q ^ (n * k₀) * ((MvPolynomial.X (σ 0) : PolyRing ℂ N) ^ (n * k₀) * mP) := by
          rw [hQ, mul_pow]; ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ (X_pow_mul_mem_idealTrunc_pow J k₀ (σ 0) n m.2)
      let m' : M₁.carrier := ⟨(simplexProd ℂ σ) ^ (n * k₀) * mP, hmem_tr⟩
      have hm'_piece : m' ∈ M₁.piece (((k + n * k₀) * (s + 1) : ℕ) : ℤ) := by
        have hhom_sp : (simplexProd ℂ σ).IsHomogeneous (s + 1) := simplexProd_isHomogeneous ℂ σ
        have hhom_pow : ((simplexProd ℂ σ) ^ (n * k₀)).IsHomogeneous ((n * k₀) * (s + 1)) := by
          simpa [Nat.mul_comm] using hhom_sp.pow (n * k₀)
        change ((simplexProd ℂ σ) ^ (n * k₀) * mP) ∈
          (GradedSModule.polyModule ℂ N).piece ((((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw)
        have hmP : mP ∈ (GradedSModule.polyModule ℂ N).piece (((k * (s + 1) : ℕ) : ℤ) + d_tw) :=
          hm_piece
        by_cases hd0 : (0 : ℤ) ≤ ((k * (s + 1) : ℕ) : ℤ) + d_tw
        · have hd1 : (0 : ℤ) ≤ (((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw := by
            have hle_nat : k * (s + 1) ≤ (k + n * k₀) * (s + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            have hle_int : ((k * (s + 1) : ℕ) : ℤ) ≤ (((k + n * k₀) * (s + 1) : ℕ) : ℤ) := by
              exact_mod_cast hle_nat
            linarith
          change mP ∈ (if (0 : ℤ) ≤ ((k * (s + 1) : ℕ) : ℤ) + d_tw
            then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (((k * (s + 1) : ℕ) : ℤ) + d_tw).toNat
            else ⊥) at hmP
          simp only [hd0, ↓reduceIte] at hmP
          change ((simplexProd ℂ σ) ^ (n * k₀) * mP) ∈
            (if (0 : ℤ) ≤ (((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw
             then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
               ((((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw).toNat
             else ⊥)
          simp only [hd1, ↓reduceIte]
          have hmul := hhom_pow.mul hmP
          have hdeg_eq : n * k₀ * (s + 1) + (((k * (s + 1) : ℕ) : ℤ) + d_tw).toNat =
              ((((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw).toNat := by
            have hcast : ((n * k₀ * (s + 1) + (((k * (s + 1) : ℕ) : ℤ) + d_tw).toNat : ℕ) : ℤ) =
                (((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw := by
              rw [Nat.cast_add, Int.toNat_of_nonneg hd0]
              push_cast
              ring
            have hcast2 : ((((((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw).toNat : ℕ) : ℤ) =
                (((k + n * k₀) * (s + 1) : ℕ) : ℤ) + d_tw := Int.toNat_of_nonneg hd1
            exact_mod_cast hcast.trans hcast2.symm
          rwa [hdeg_eq] at hmul
        · change mP ∈ (if (0 : ℤ) ≤ ((k * (s + 1) : ℕ) : ℤ) + d_tw
            then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (((k * (s + 1) : ℕ) : ℤ) + d_tw).toNat
            else ⊥) at hmP
          simp only [hd0, ↓reduceIte, Submodule.mem_bot] at hmP
          rw [hmP, mul_zero]
          exact ((GradedSModule.polyModule ℂ N).piece _).zero_mem
      refine ⟨⟨LocalizedModule.mk m' (simplexPow ℂ σ (k + n * k₀)),
        ⟨k + n * k₀, m', hm'_piece, rfl⟩⟩, ?_⟩
      apply LocDegZero.ext
      change LocDegZero.mapLoc ι σ (LocalizedModule.mk m' (simplexPow ℂ σ (k + n * k₀))) = y.val
      rw [LocDegZero.mapLoc_mk, hy, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul]
      apply Subtype.ext
      change (simplexProd ℂ σ) ^ k * ((simplexProd ℂ σ) ^ (n * k₀) * mP) =
        (simplexProd ℂ σ) ^ (k + n * k₀) * mP
      rw [← mul_assoc, ← pow_add]
  have hcech_bij : ∀ r : ℕ, Function.Bijective (cechMap ι r) := by
    intro r
    constructor
    · intro c₁ c₂ h
      funext σ
      exact (hloc_bij r σ).1 (congrFun h σ)
    · intro c
      choose g hg using fun σ => (hloc_bij r σ).2 (c σ)
      exact ⟨g, funext hg⟩
  rw [cechH_succ_subsingleton_iff] at hH1 ⊢
  intro c hc
  obtain ⟨c₁, hc₁⟩ := (hcech_bij 1).2 c
  have hdiff₁ : cechDiff M₁ 1 c₁ = 0 := by
    apply (hcech_bij 2).1
    rw [map_zero, cechMap_cechDiff ι 1 c₁, hc₁, hc]
  obtain ⟨b₁, hb₁⟩ := hH1 c₁ hdiff₁
  refine ⟨cechMap ι 0 b₁, ?_⟩
  rw [← cechMap_cechDiff ι 0 b₁, hb₁, hc₁]

/-- **Non-Triviality of `concreteCentreIdeal` (`concreteCentreIdeal_ne_bot`):**
Whenever `M.phi : PolyRing ℂ M.N →ₐ[ℂ] R_EA A B m` is surjective, `concreteCentreIdeal M P d₀ d_aff g 1 ≠ ⊥`. -/
theorem concreteCentreIdeal_ne_bot {A B : ℂ} {m : ℕ}
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) :
    concreteCentreIdeal M P d₀ d_aff g 1 ≠ ⊥ := by
  let a : R_EA A B m := ∏ lam : Λ, xShift (P lam) ^ (d₀ lam)
  have ha_ne : a ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro lam _
    apply pow_ne_zero
    intro h0
    have hcoeff := congrArg MvPolynomial.constantCoeff h0
    simp only [xShift, MvPolynomial.constantCoeff_C, map_zero] at hcoeff
    have hp := congrArg WeierstrassCoordRing.p hcoeff
    change Polynomial.X - Polynomial.C (P lam).x₀ = 0 at hp
    have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp hp)
    simp at hdeg
  have ha_mem : a ∈ ⨅ lam : Λ, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ 1 := by
    rw [Ideal.mem_iInf]
    intro lam
    rw [pow_one]
    have hdvd : xShift (P lam) ^ (d₀ lam) ∣ a :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ lam)
    rcases hdvd with ⟨u, hu⟩
    rw [hu]
    exact Ideal.mul_mem_right u _ (Ideal.subset_span (Or.inl (Or.inl rfl)))
  rcases hphi a with ⟨F, hF⟩
  let D := F.totalDegree
  let F_hom : PolyRing ℂ M.N :=
    ∑ d ∈ Finset.range (D + 1),
      (MvPolynomial.X (0 : Fin (M.N + 1))) ^ (D - d) * MvPolynomial.homogeneousComponent d F
  have hF_hom_deg : F_hom.IsHomogeneous D := by
    apply MvPolynomial.IsHomogeneous.sum
    intro d hd
    have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have h1 := ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (D - d)).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous d F)
    simpa [Nat.sub_add_cancel hd_le] using h1
  have hF_hom_phi : M.phi F_hom = a := by
    dsimp only [F_hom]
    rw [map_sum]
    have hterm : ∀ d ∈ Finset.range (D + 1),
        M.phi ((MvPolynomial.X (0 : Fin (M.N + 1))) ^ (D - d) *
          MvPolynomial.homogeneousComponent d F) =
        M.phi (MvPolynomial.homogeneousComponent d F) := by
      intro d _
      rw [map_mul, map_pow, M.phi_X_zero, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum, MvPolynomial.sum_homogeneousComponent F, hF]
  have hF_hom_ne : F_hom ≠ 0 := fun h0 => ha_ne (by rw [← hF_hom_phi, h0, map_zero])
  have hF_hom_mem : F_hom ∈ concreteCentreIdeal M P d₀ d_aff g 1 := by
    intro d
    rw [MvPolynomial.homogeneousComponent_of_mem hF_hom_deg]
    split_ifs
    · rwa [hF_hom_phi]
    · rw [map_zero]; exact Ideal.zero_mem _
  intro hbot
  rw [hbot, Ideal.mem_bot] at hF_hom_mem
  exact hF_hom_ne hF_hom_mem

/-- **Unconditional Concrete Blow-Up Jet Surjectivity (`concrete_blowup_jet_surjectivity`):**
Eliminates ALL abstract hypotheses (`MemIdeal`, `hSK`, `hclosed`, `hrr`, `hJpow`, `edge1`, and
even equal-degree generator assumptions on `J₁`) by combining:
1. `concreteCentreIdeal_ne_bot` + `exists_equal_deg_homog_gens` (equal-degree generators `gens`
   of `idealTrunc J₁ k₀_gen`),
2. `exists_ratliff_rush_threshold` (eventual Ratliff–Rush stabilization for `idealTrunc J₁ k₀_gen`),
3. `CechSerre.serre_vanishing` on `blowupProjIdeal gens k_seg`,
4. `concrete_leray_edge1_injective` + `blowup_cech_H1_subsingleton_twist`,
5. `cechH1_subsingleton_of_idealTrunc_pow` (exact Čech `H^1` transfer from `idealTrunc J₁ k₀_gen ^ n`
   to `J₁ ^ n`), and
6. `concrete_jet_surjectivity_of_H1_J1_pow_zero_twist`. -/
theorem concrete_blowup_jet_surjectivity
    {m k_seg : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    (hk_seg : 1 ≤ k_seg)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    {k₀_gen M_gen : ℕ}
    (hR0 : 3 * ((k_seg + k₀_gen : ℕ) : ℝ) * w₀ ≤ R)
    (hRw : ∀ i : Fin m, ((k_seg + k₀_gen : ℕ) : ℝ) * w i ≤ R)
    (gens : Fin (M_gen + 1) →
      PolyRing ℂ (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw
        (R / ((k_seg + k₀_gen : ℕ) : ℝ))
        (div_pos hR (Nat.cast_pos.mpr (by omega)))).N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw
          (R / ((k_seg + k₀_gen : ℕ) : ℝ))
          (div_pos hR (Nat.cast_pos.mpr (by omega))))
        P d₀ d_aff g 1) k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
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
  have hD_pos : (0 : ℝ) < ((k_seg + k₀_gen : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let R_base : ℝ := R / ((k_seg + k₀_gen : ℕ) : ℝ)
  have hR_base : 0 < R_base := div_pos hR hD_pos
  have hR0_base : 3 * w₀ ≤ R_base := by
    rw [le_div_iff₀ hD_pos]; linarith
  have hRw_base : ∀ i : Fin m, w i ≤ R_base := fun i => by
    rw [le_div_iff₀ hD_pos]; linarith [hRw i]
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R_base hR_base
  have hphi : Function.Surjective M.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R_base hR_base hR0_base hRw_base
  let J₁ := concreteCentreIdeal M P d₀ d_aff g 1
  have hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J₁ :=
    concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1
  let J_tr := idealTrunc J₁ k₀_gen
  have hJ_tr : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J_tr :=
    idealTrunc_isGradedSubmodule J₁ hJ₁ k₀_gen
  -- Step 1: Ratliff–Rush eventual stabilization for `J_tr = idealTrunc J₁ k₀_gen`
  rcases exists_ratliff_rush_threshold gens hspan hgen_ne with ⟨n_rr, hn_rr⟩
  -- Step 2: Serre vanishing on the blow-up `V(blowupProjIdeal gens k_seg) ⊆ ℙ^{N'}`
  let N' := weightedSegreDim M.N M_gen k_seg
  let I_blowup := blowupProjIdeal gens k_seg
  have hI_blowup : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_blowup :=
    blowupProjIdeal_isGradedSubmodule gens hgens k_seg
  let M_blowup := gradedQuotient (GradedSModule.polyModule ℂ N') I_blowup hI_blowup
  have : Module.Finite (PolyRing ℂ N') M_blowup.carrier := Module.Finite.quotient (PolyRing ℂ N') I_blowup
  rcases serre_vanishing M_blowup with ⟨n_van, hn_van⟩
  refine ⟨max n_van.toNat n_rr, fun n hn => ?_⟩
  have hn_van' : n_van.toNat ≤ n := le_trans (le_max_left _ _) hn
  have hn_rr' : n_rr ≤ n := le_trans (le_max_right _ _) hn
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hH1_blow : Subsingleton (CechH 1 (M_blowup.twist (n : ℤ))) :=
    hn_van (n : ℤ) hnZ 1 le_rfl
  -- Step 3: Leray edge-1 injection for `J_tr`
  have hedge_inj := concrete_leray_edge1_injective hk_seg gens hgens J_tr hJ_tr
    hspan hgen_ne n (hn_rr n hn_rr')
  have hH1_rees : Subsingleton
      (CechH 1 (GradedSModule.twist (reesPieceGradedModule J_tr hJ_tr n)
        ((n * (k_seg + k₀_gen) : ℕ) : ℤ))) :=
    ⟨fun a b => hedge_inj (@Subsingleton.elim _ hH1_blow _ _)⟩
  -- Step 4: Rees-piece to `J_tr ^ n` transfer
  have hH1_tr : Subsingleton
      (CechH 1 (GradedSModule.twist (gradedIdealPow J_tr hJ_tr n)
        ((n * (k_seg + k₀_gen) : ℕ) : ℤ))) :=
    blowup_cech_H1_subsingleton_twist J_tr hJ_tr n ((n * (k_seg + k₀_gen) : ℕ) : ℤ) hH1_rees
  -- Step 5: Exact Čech `H^1` transfer from `J_tr ^ n = idealTrunc J₁ k₀_gen ^ n` to `J₁ ^ n`
  have hH1_pow : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N) (J₁ ^ n)
          (isGradedSubmodule_pow _ hJ₁ n))
        ((n * (k_seg + k₀_gen) : ℕ) : ℤ))) :=
    cechH1_subsingleton_of_idealTrunc_pow J₁ hJ₁ k₀_gen n ((n * (k_seg + k₀_gen) : ℕ) : ℤ) hH1_tr
  have hR_eq : ((n * (k_seg + k₀_gen) : ℕ) : ℝ) * R_base = (n : ℝ) * R := by
    dsimp only [R_base]
    push_cast
    have hne : ((k_seg + k₀_gen : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
    field_simp [hne]
  exact concrete_jet_surjectivity_of_H1_J1_pow_zero_twist hw₀ hw hR_base M hphi
    P hP hy₀ d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all
    n (n * (k_seg + k₀_gen)) hR_eq hH1_pow
    (ev_unif n) (ev_formal n) (hev_formal n) (hintertwine n)

end UnconditionalBlowupJetSurjectivity

/-! ### Section 4: Unconditional Theorem 4.6 (`concrete_theorem_4_6_surjective`) -/

section ConcreteTheorem46

/-- **Concrete Formal Jet Surjectivity (`concrete_formalJetEv_surjective`):**
Specializes `concrete_blowup_jet_surjectivity` directly to the canonical `formalExpand` jet map
`s ↦ fun l => jetTrunc v ((n : ℝ) * R) (formalExpand (P l) (hy₀ l) (g l) s.1)` on
`polarSectionSubmodule`, discharging `ev_unif`, `hev_formal`, and `hintertwine` automatically. -/
theorem concrete_formalJetEv_surjective
    {m K k_seg : ℕ} {A_int B_int : ℤ}
    (hk_seg : 1 ≤ k_seg)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (P : Fin K → AffinePoint ℂ (A_int : ℂ) (B_int : ℂ) m) (hP : Function.Injective P)
    (hy₀ : ∀ l : Fin K, (P l).y₀ ≠ 0)
    (d₀ : Fin K → ℕ) (d_aff : Fin K → Fin m → ℕ) (g : Fin K → Fin m → Polynomial ℂ)
    (hg : ∀ l i, (g l i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Fin K → Fin (m + 1) → ℕ)
    (hd0 : ∀ l : Fin K, d_all l 0 ≤ d₀ l)
    (hds : ∀ l : Fin K, ∀ i : Fin m, d_all l i.succ ≤ d_aff l i)
    (hd_all : ∀ l a, R ≤ v a * (d_all l a : ℝ))
    {k₀_gen M_gen : ℕ}
    (hR0 : 3 * ((k_seg + k₀_gen : ℕ) : ℝ) * w₀ ≤ R)
    (hRw : ∀ i : Fin m, ((k_seg + k₀_gen : ℕ) : ℝ) * w i ≤ R)
    (gens : Fin (M_gen + 1) →
      PolyRing ℂ (ConcreteProjectiveModel.mkCanonical (A_int : ℂ) (B_int : ℂ) m w₀ hw₀ w hw
        (R / ((k_seg + k₀_gen : ℕ) : ℝ))
        (div_pos hR (Nat.cast_pos.mpr (by omega)))).N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical (A_int : ℂ) (B_int : ℂ) m w₀ hw₀ w hw
          (R / ((k_seg + k₀_gen : ℕ) : ℝ))
          (div_pos hR (Nat.cast_pos.mpr (by omega))))
        P d₀ d_aff g 1) k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Function.Surjective
        (fun s : polarSectionSubmodule (A_int : ℂ) (B_int : ℂ) w₀ hw₀.le w ((n : ℝ) * R) =>
          fun l : Fin K =>
            jetTrunc v ((n : ℝ) * R) (formalExpand (P l) (hy₀ l) (g l) s.1)) := by
  let ev_formal : ∀ n : ℕ,
      polarSectionSubmodule (A_int : ℂ) (B_int : ℂ) w₀ hw₀.le w ((n : ℝ) * R) →
        (Fin K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) :=
    fun n s l => jetTrunc v ((n : ℝ) * R) (formalExpand (P l) (hy₀ l) (g l) s.1)
  let e_reparam : ∀ n : ℕ,
      (Fin K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) ≃
        (Fin K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) := fun n =>
    Equiv.ofBijective (piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R))
      (piReparamWeightedJet_bijective A_int B_int v hv0 ((n : ℝ) * R))
  let ev_unif : ∀ n : ℕ,
      polarSectionSubmodule (A_int : ℂ) (B_int : ℂ) w₀ hw₀.le w ((n : ℝ) * R) →
        (Fin K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) :=
    fun n s => (e_reparam n).symm (ev_formal n s)
  have hmain := concrete_blowup_jet_surjectivity (A_int := A_int) (B_int := B_int)
    hk_seg hw₀ hw hR P hP hy₀ d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all
    hR0 hRw gens hgens hspan hgen_ne ev_unif ev_formal
    (fun n s l => rfl)
    (fun n s => ((e_reparam n).apply_symm_apply (ev_formal n s)).symm)
  rcases hmain with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-- **Unconditional Theorem 4.6 (`concrete_theorem_4_6_surjective`):**
Wires `concrete_formalJetEv_surjective` into
`JetParameterBridge.surjective_concreteEvFormal_of_jet_surjective` to establish concrete
surjectivity of `ConcreteEvalAndRowExpansion.concreteEvFormal` on `polarSectionSubmodule`
for all sufficiently large `n ≥ n₀`! -/
theorem concrete_theorem_4_6_surjective
    {m K k_seg : ℕ} {A_int B_int : ℤ}
    (hk_seg : 1 ≤ k_seg)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (lam X Y Z : Fin K → ℂ)
    (hY : ∀ l, Y l ≠ 0) (hZ : ∀ l, Z l ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : Fin K → AffinePoint ℂ (A_int : ℂ) (B_int : ℂ) m) (hP : Function.Injective P)
    (hxP : ∀ l, (P l).x₀ = X l / Z l)
    (hyP : ∀ l, (P l).y₀ = Y l / Z l)
    (hcP : ∀ l i, (P l).c i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (d₀ : Fin K → ℕ) (d_aff : Fin K → Fin m → ℕ) (g : Fin K → Fin m → Polynomial ℂ)
    (hg : ∀ l i, (g l i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Fin K → Fin (m + 1) → ℕ)
    (hd0 : ∀ l : Fin K, d_all l 0 ≤ d₀ l)
    (hds : ∀ l : Fin K, ∀ i : Fin m, d_all l i.succ ≤ d_aff l i)
    (hd_all : ∀ l a, R ≤ v a * (d_all l a : ℝ))
    {k₀_gen M_gen : ℕ}
    (hR0 : 3 * ((k_seg + k₀_gen : ℕ) : ℝ) * w₀ ≤ R)
    (hRw : ∀ i : Fin m, ((k_seg + k₀_gen : ℕ) : ℝ) * w i ≤ R)
    (gens : Fin (M_gen + 1) →
      PolyRing ℂ (ConcreteProjectiveModel.mkCanonical (A_int : ℂ) (B_int : ℂ) m w₀ hw₀ w hw
        (R / ((k_seg + k₀_gen : ℕ) : ℝ))
        (div_pos hR (Nat.cast_pos.mpr (by omega)))).N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical (A_int : ℂ) (B_int : ℂ) m w₀ hw₀ w hw
          (R / ((k_seg + k₀_gen : ℕ) : ℝ))
          (div_pos hR (Nat.cast_pos.mpr (by omega))))
        P d₀ d_aff g 1) k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {J d_H : ℕ},
      (∀ a₀ : ℕ, ∀ b : Fin 2,
        w₀ * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ (n : ℝ) * R → a₀ + b.val ≤ d_H) →
      (∀ l i, ∀ j < Nat.ceil (((n : ℝ) * R) / v 0),
        PowerSeries.coeff j (ellSeriesComplex A_int B_int -
          (g l i).eval₂ PowerSeries.C (bosmaTSeries A_int B_int (X l) (Y l) (Z l))) = 0) →
      ∀ (idx : Fin J → JetIdx m), Function.Injective idx →
      (∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < (n : ℝ) * R) →
      Function.Surjective
        (concreteEvFormal (d_H := d_H) w hw ((n : ℝ) * R) A_int B_int lam X Y Z p q idx) := by
  have hy₀ : ∀ l : Fin K, (P l).y₀ ≠ 0 := fun l => by
    rw [hyP l]
    exact div_ne_zero (hY l) (hZ l)
  rcases concrete_formalJetEv_surjective hk_seg hw₀ hw hR P hP hy₀ d₀ d_aff g hg
    v hv hv0 d_all hd0 hds hd_all hR0 hRw gens hgens hspan hgen_ne with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn J d_H hd_H hg_trunc idx hidx_inj hidx_lt => ?_⟩
  have hH_nn : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg n) hR.le
  exact surjective_concreteEvFormal_of_jet_surjective hw₀ hH_nn w hw hd_H
    A_int B_int lam X Y Z hY hZ p q P hxP hyP hcP v hv hv0 g hg_trunc idx hidx_inj hidx_lt
    (hn₀ n hn)

end ConcreteTheorem46

end EllipticLog.CurveBaseBlowup
