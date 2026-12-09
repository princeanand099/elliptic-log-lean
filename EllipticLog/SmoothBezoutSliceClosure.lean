import EllipticLog.SmoothChainAndWeightedBezout
import EllipticLog.AffineFiberOffLineClosure
import EllipticLog.ConcreteColengthAndOffLine
import EllipticLog.ConcreteLocalCurveData
import EllipticLog.WeightedBezout
import EllipticLog.ConcreteCurveNormalization
import Mathlib.RingTheory.Length
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Unconditional Smooth-Chain Weighted Bézout Closure (Proposition 4.5)

This module discharges `hbezout_smooth` (and `hcolength`) unconditionally strictly on top of
Mathlib (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`), proving:
- `nonTorsion_local_curve_ineq_unconditional`
- `originPeriod_nonConst_local_curve_ineq_unconditional`
-/

noncomputable section

open scoped BigOperators Classical Matrix
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.EllipticCurveInequality
open EllipticLog.CurveInequalityCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveBridge
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteLocalCurveData
open EllipticLog.ConcreteColengthAndOffLine
open EllipticLog.SmoothChainAndWeightedBezout
open EllipticLog.AffineFiberOffLineClosure
open EllipticLog.Section567Pipeline

namespace EllipticLog.SmoothBezoutSliceClosure

/-! ### Section 1: Characteristic-0 Derivation Extension & Conormal Dichotomy over `K_Z` -/

section DerivationExtension

/-- Apply a `ℂ`-derivation `D : Derivation ℂ F F` coefficientwise to a polynomial `P : Polynomial F`. -/
def polyMapDeriv {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) :
    Polynomial F → Polynomial F := fun P =>
  ∑ i ∈ P.support, Polynomial.monomial i (D (P.coeff i))

lemma coeff_polyMapDeriv {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (P : Polynomial F) (n : ℕ) :
    (polyMapDeriv D P).coeff n = D (P.coeff n) := by
  unfold polyMapDeriv
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [Polynomial.coeff_monomial, hin]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    · intro i hi
      have hin : i ≠ n := fun h => hn (h ▸ hi)
      simp [Polynomial.coeff_monomial, hin]

lemma polyMapDeriv_add {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (P Q : Polynomial F) :
    polyMapDeriv D (P + Q) = polyMapDeriv D P + polyMapDeriv D Q := by
  ext n; simp [coeff_polyMapDeriv, map_add]

lemma polyMapDeriv_smul {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (c : ℂ) (P : Polynomial F) :
    polyMapDeriv D (c • P) = c • polyMapDeriv D P := by
  ext n; simp [coeff_polyMapDeriv, D.map_smul]

lemma polyMapDeriv_C {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) (a : F) :
    polyMapDeriv D (Polynomial.C a) = Polynomial.C (D a) := by
  ext n
  rw [coeff_polyMapDeriv, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyMapDeriv_X {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) :
    polyMapDeriv D (Polynomial.X : Polynomial F) = 0 := by
  ext n
  rw [coeff_polyMapDeriv, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp [D.map_one_eq_zero]

lemma polyMapDeriv_mul {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (P Q : Polynomial F) :
    polyMapDeriv D (P * Q) = polyMapDeriv D P * Q + P * polyMapDeriv D Q := by
  ext n
  simp only [coeff_polyMapDeriv, Polynomial.coeff_add, Polynomial.coeff_mul]
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma natDegree_polyMapDeriv_lt_of_monic {F : Type*} [Field F] [Algebra ℂ F]
    (D : Derivation ℂ F F) {P : Polynomial F} (hP : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    (polyMapDeriv D P).natDegree < P.natDegree := by
  by_cases h0 : polyMapDeriv D P = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_polyMapDeriv]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [hP.coeff_natDegree, D.map_one_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]

/-- Helper: evaluate `(D P)(α) + P'(α) * β`. -/
def polyEvalDerivFun {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) (P : Polynomial F) : L :=
  Polynomial.aeval α (polyMapDeriv D P) + Polynomial.aeval α (Polynomial.derivative P) * β

lemma aeval_smul_C {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L] (α : L) (c : ℂ) (P : Polynomial F) :
    Polynomial.aeval α (c • P) = c • Polynomial.aeval α P := by
  have h1 : c • P = Polynomial.C (algebraMap ℂ F c) * P := by
    ext n; simp [Algebra.smul_def]
  rw [h1, map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℂ F L, ← Algebra.smul_def]

lemma polyEvalDerivFun_add {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) (P Q : Polynomial F) :
    polyEvalDerivFun D α β (P + Q) = polyEvalDerivFun D α β P + polyEvalDerivFun D α β Q := by
  simp only [polyEvalDerivFun, polyMapDeriv_add, map_add, add_mul]; ring

lemma polyEvalDerivFun_sub {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) (P Q : Polynomial F) :
    polyEvalDerivFun D α β (P - Q) = polyEvalDerivFun D α β P - polyEvalDerivFun D α β Q := by
  have h1 := polyEvalDerivFun_add D α β (P - Q) Q
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

lemma polyEvalDerivFun_smul {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) (c : ℂ) (P : Polynomial F) :
    polyEvalDerivFun D α β (c • P) = c • polyEvalDerivFun D α β P := by
  simp only [polyEvalDerivFun, polyMapDeriv_smul, Polynomial.derivative_smul, aeval_smul_C,
    smul_add, smul_mul_assoc]

lemma polyEvalDerivFun_one {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) :
    polyEvalDerivFun D α β 1 = 0 := by
  have h1 : polyMapDeriv D (1 : Polynomial F) = 0 := by
    ext n; rw [coeff_polyMapDeriv, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp [D.map_one_eq_zero]
  simp [polyEvalDerivFun, h1]

lemma polyEvalDerivFun_mul {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (α β : L) (P Q : Polynomial F) :
    polyEvalDerivFun D α β (P * Q) =
      Polynomial.aeval α P * polyEvalDerivFun D α β Q +
      Polynomial.aeval α Q * polyEvalDerivFun D α β P := by
  simp only [polyEvalDerivFun, polyMapDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
  ring

/-- Transport a `ℂ`-derivation across a `ℂ`-preserving ring equivalence. -/
def transportDeriv {K₁ K₂ : Type*} [CommRing K₁] [Algebra ℂ K₁] [CommRing K₂] [Algebra ℂ K₂]
    (e : K₁ ≃+* K₂) (he : ∀ c : ℂ, e (algebraMap ℂ K₁ c) = algebraMap ℂ K₂ c)
    (D : Derivation ℂ K₁ K₁) : Derivation ℂ K₂ K₂ where
  toFun z := e (D (e.symm z))
  map_add' z₁ z₂ := by simp [map_add]
  map_smul' c z := by
    have hsm : e.symm (c • z) = c • e.symm z := by
      apply e.injective
      rw [e.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul, he, e.apply_symm_apply]
    rw [hsm, D.map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, he]
  map_one_eq_zero' := by simp [D.map_one_eq_zero]
  leibniz' z₁ z₂ := by
    change e (D (e.symm (z₁ * z₂))) = z₁ • e (D (e.symm z₂)) + z₂ • e (D (e.symm z₁))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

/-- Helper: `aeval` on a subtype `IntermediateField` coincides with `aeval` on the ambient field. -/
lemma val_aeval_intermediateField {F L : Type*} [Field F] [Field L] [Algebra F L]
    (K : IntermediateField F L) (α : K) (P : Polynomial F) :
    (Polynomial.aeval α P : L) = Polynomial.aeval (α : L) P := by
  have h := Polynomial.aeval_algHom_apply K.val α P
  simp

/-- **Simple Algebraic Extension of a `ℂ`-Derivation in Characteristic 0:** -/
lemma extendDerivSimpleAlg {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) {α : L} (hα : IsAlgebraic F α) :
    ∃ D' : Derivation ℂ (IntermediateField.adjoin F ({α} : Set L))
        (IntermediateField.adjoin F ({α} : Set L)),
      ∀ x : F, D' (algebraMap F _ x) = algebraMap F _ (D x) := by
  let K := IntermediateField.adjoin F ({α} : Set L)
  let αK : K := ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  have hα_int : IsIntegral F α := hα.isIntegral
  have hαK_int : IsIntegral F αK := by
    obtain ⟨P, hPm, hPe⟩ := hα_int
    refine ⟨P, hPm, ?_⟩
    apply Subtype.ext
    change (Polynomial.aeval αK P : L) = 0
    rw [val_aeval_intermediateField K αK P]
    exact hPe
  let P : Polynomial F := minpoly F αK
  have hP_monic : P.Monic := minpoly.monic hαK_int
  have hP_eval : Polynomial.aeval αK P = 0 := minpoly.aeval F αK
  have hP_deg : 1 ≤ P.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hαK_int)
  have hchar0_F : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hP'_ne : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hlc := congrArg (fun q : Polynomial F => q.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hlc
    have hidx : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hP_deg
    rw [hidx, hP_monic.coeff_natDegree, one_mul] at hlc
    have hcast : ((P.natDegree - 1 : ℕ) : F) + 1 = (P.natDegree : F) := by exact_mod_cast hidx
    rw [hcast] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega)) hlc
  have hP'_eval_ne : Polynomial.aeval αK (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have hdvd : P ∣ Polynomial.derivative P := minpoly.dvd F αK h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
    omega
  let β : K := -(Polynomial.aeval αK (polyMapDeriv D P)) /
      Polynomial.aeval αK (Polynomial.derivative P)
  have hΦ_P : polyEvalDerivFun D αK β P = 0 := by
    simp only [polyEvalDerivFun, β]
    field_simp [hP'_eval_ne]
    ring
  have hsurj : Function.Surjective (Polynomial.aeval αK : Polynomial F →ₐ[F] K) := by
    intro z
    have hz : z.1 ∈ Algebra.adjoin F ({α} : Set L) := by
      have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα
      have : z.1 ∈ (IntermediateField.adjoin F ({α} : Set L)).toSubalgebra := z.2
      rwa [heq] at this
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨Q, hQ⟩ := hz
    refine ⟨Q, Subtype.ext ?_⟩
    rw [val_aeval_intermediateField K αK Q]
    exact hQ
  have hker : ∀ Q₁ Q₂ : Polynomial F, Polynomial.aeval αK Q₁ = Polynomial.aeval αK Q₂ →
      polyEvalDerivFun D αK β Q₁ = polyEvalDerivFun D αK β Q₂ := by
    intro Q₁ Q₂ heq
    have hsub : Polynomial.aeval αK (Q₁ - Q₂) = 0 := by rw [map_sub, heq, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd F αK hsub
    have h0 : polyEvalDerivFun D αK β (Q₁ - Q₂) = 0 := by
      rw [hR, polyEvalDerivFun_mul, hP_eval, hΦ_P, zero_mul, mul_zero, add_zero]
    rw [polyEvalDerivFun_sub] at h0
    exact sub_eq_zero.mp h0
  let lift : K → Polynomial F := Function.surjInv hsurj
  have hlift : ∀ z : K, Polynomial.aeval αK (lift z) = z := Function.surjInv_eq hsurj
  let D' : Derivation ℂ K K :=
    { toFun := fun z => polyEvalDerivFun D αK β (lift z)
      map_add' := fun z₁ z₂ => by
        rw [← polyEvalDerivFun_add]
        apply hker
        rw [hlift, map_add, hlift, hlift]
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← polyEvalDerivFun_smul]
        apply hker
        rw [hlift, aeval_smul_C, hlift]
      map_one_eq_zero' := by
        change polyEvalDerivFun D αK β (lift 1) = 0
        rw [← polyEvalDerivFun_one D αK β]
        apply hker
        rw [hlift, map_one]
      leibniz' := fun z₁ z₂ => by
        change polyEvalDerivFun D αK β (lift (z₁ * z₂)) =
          z₁ • polyEvalDerivFun D αK β (lift z₂) + z₂ • polyEvalDerivFun D αK β (lift z₁)
        have h1 : polyEvalDerivFun D αK β (lift (z₁ * z₂)) =
            polyEvalDerivFun D αK β (lift z₁ * lift z₂) := by
          apply hker; rw [hlift, map_mul, hlift, hlift]
        rw [h1, polyEvalDerivFun_mul, hlift, hlift, smul_eq_mul, smul_eq_mul] }
  refine ⟨D', fun x => ?_⟩
  have hx : polyEvalDerivFun D αK β (lift (algebraMap F K x)) =
      polyEvalDerivFun D αK β (Polynomial.C x) := by
    apply hker; rw [hlift, Polynomial.aeval_C]
  change polyEvalDerivFun D αK β (lift (algebraMap F K x)) = algebraMap F K (D x)
  rw [hx]
  simp [polyEvalDerivFun, polyMapDeriv_C]

/-- **Simple Transcendental Extension of a `ℂ`-Derivation:** -/
lemma extendDerivSimpleTrans {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) {α : L} (hα : ¬ IsAlgebraic F α) (β : F) :
    ∃ D' : Derivation ℂ (IntermediateField.adjoin F ({α} : Set L))
        (IntermediateField.adjoin F ({α} : Set L)),
      (∀ x : F, D' (algebraMap F _ x) = algebraMap F _ (D x)) ∧
      D' ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩ = algebraMap F _ β := by
  let K := IntermediateField.adjoin F ({α} : Set L)
  let αK : K := ⟨α, IntermediateField.subset_adjoin F {α} (Set.mem_singleton α)⟩
  have haeval_inj : Function.Injective (Polynomial.aeval αK : Polynomial F →ₐ[F] K) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hPne
    apply hα
    refine ⟨P, hPne, ?_⟩
    have hval := congrArg Subtype.val hP
    rw [val_aeval_intermediateField K αK P] at hval
    exact hval
  let ιF : FractionRing (Polynomial F) →+* K := IsFractionRing.lift haeval_inj
  have hιF_surj : Function.Surjective ιF := by
    let S_sf : Subfield L := ιF.fieldRange.map K.val.toRingHom
    let S_sub : IntermediateField F L :=
      { S_sf with
        algebraMap_mem' := fun x => by
          refine ⟨algebraMap F K x, ?_, rfl⟩
          refine ⟨algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C x), ?_⟩
          rw [IsFractionRing.lift_algebraMap haeval_inj]
          exact Polynomial.aeval_C αK x }
    have hα_mem : α ∈ S_sub := by
      refine ⟨αK, ?_, rfl⟩
      refine ⟨algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X, ?_⟩
      rw [IsFractionRing.lift_algebraMap haeval_inj]
      exact Polynomial.aeval_X αK
    have hle : K ≤ S_sub := IntermediateField.adjoin_le_iff.mpr (by simpa using hα_mem)
    intro z
    obtain ⟨w, hw, hweq⟩ := hle z.2
    obtain ⟨q, rfl⟩ := hw
    refine ⟨q, Subtype.ext hweq⟩
  let eF : FractionRing (Polynomial F) ≃+* K := RingEquiv.ofBijective ιF ⟨ιF.injective, hιF_surj⟩
  let toFrac : Polynomial F →+* FractionRing (Polynomial F) := algebraMap (Polynomial F) _
  let D_poly : Derivation ℂ (Polynomial F) (FractionRing (Polynomial F)) :=
    { toFun := fun P => toFrac (polyMapDeriv D P + Polynomial.derivative P * Polynomial.C β)
      map_add' := fun P Q => by
        simp only [polyMapDeriv_add, map_add, add_mul]; ring
      map_smul' := fun c P => by
        have h1 : polyMapDeriv D (c • P) = c • polyMapDeriv D P := polyMapDeriv_smul D c P
        have h2 : Polynomial.derivative (c • P) = c • Polynomial.derivative P :=
          Polynomial.derivative_smul c P
        rw [h1, h2, smul_mul_assoc, ← smul_add, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        rw [map_mul]
        congr 1
      map_one_eq_zero' := by
        change toFrac (polyMapDeriv D 1 + Polynomial.derivative 1 * Polynomial.C β) = 0
        have h1 : polyMapDeriv D (1 : Polynomial F) = 0 := by
          ext n; rw [coeff_polyMapDeriv, Polynomial.coeff_one, Polynomial.coeff_zero]
          split_ifs <;> simp [D.map_one_eq_zero]
        simp [h1]
      leibniz' := fun P Q => by
        change toFrac (polyMapDeriv D (P * Q) + Polynomial.derivative (P * Q) * Polynomial.C β) =
          P • toFrac (polyMapDeriv D Q + Polynomial.derivative Q * Polynomial.C β) +
          Q • toFrac (polyMapDeriv D P + Polynomial.derivative P * Polynomial.C β)
        rw [polyMapDeriv_mul, Polynomial.derivative_mul, Algebra.smul_def P, Algebra.smul_def Q]
        simp only [map_add, map_mul]
        change toFrac (polyMapDeriv D P) * toFrac Q + toFrac P * toFrac (polyMapDeriv D Q) +
            (toFrac (Polynomial.derivative P) * toFrac Q + toFrac P * toFrac (Polynomial.derivative Q)) *
              toFrac (Polynomial.C β) =
          toFrac P * (toFrac (polyMapDeriv D Q) + toFrac (Polynomial.derivative Q) * toFrac (Polynomial.C β)) +
          toFrac Q * (toFrac (polyMapDeriv D P) + toFrac (Polynomial.derivative P) * toFrac (Polynomial.C β))
        ring }
  let D_frac : Derivation ℂ (FractionRing (Polynomial F)) (FractionRing (Polynomial F)) :=
    extendDerivToFracDomain D_poly
  have heF_C : ∀ c : ℂ, eF (algebraMap ℂ (FractionRing (Polynomial F)) c) = algebraMap ℂ K c := by
    intro c
    have h1 : algebraMap ℂ (FractionRing (Polynomial F)) c =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C (algebraMap ℂ F c)) := by
      rw [IsScalarTower.algebraMap_apply ℂ (Polynomial F) (FractionRing (Polynomial F))]
      rfl
    rw [h1]
    change ιF (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C (algebraMap ℂ F c))) = _
    rw [IsFractionRing.lift_algebraMap haeval_inj]
    change Polynomial.aeval αK (Polynomial.C (algebraMap ℂ F c)) = _
    rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℂ F K]
  let D' : Derivation ℂ K K := transportDeriv eF heF_C D_frac
  refine ⟨D', ?_, ?_⟩
  · intro x
    have hsymm : eF.symm (algebraMap F K x) =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C x) := by
      apply eF.injective
      rw [eF.apply_symm_apply]
      change _ = ιF (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C x))
      rw [IsFractionRing.lift_algebraMap haeval_inj]
      exact (Polynomial.aeval_C αK x).symm
    change eF (D_frac (eF.symm (algebraMap F K x))) = algebraMap F K (D x)
    rw [hsymm, extendDerivToFracDomain_apply]
    change eF (toFrac (polyMapDeriv D (Polynomial.C x) +
        Polynomial.derivative (Polynomial.C x) * Polynomial.C β)) = algebraMap F K (D x)
    rw [polyMapDeriv_C, Polynomial.derivative_C, zero_mul, add_zero]
    change ιF (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C (D x))) = _
    rw [IsFractionRing.lift_algebraMap haeval_inj]
    exact Polynomial.aeval_C αK (D x)
  · have hsymm : eF.symm αK =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X := by
      apply eF.injective
      rw [eF.apply_symm_apply]
      change _ = ιF (algebraMap (Polynomial F) (FractionRing (Polynomial F)) Polynomial.X)
      rw [IsFractionRing.lift_algebraMap haeval_inj]
      exact (Polynomial.aeval_X αK).symm
    change eF (D_frac (eF.symm αK)) = algebraMap F K β
    rw [hsymm, extendDerivToFracDomain_apply]
    change eF (toFrac (polyMapDeriv D Polynomial.X +
        Polynomial.derivative Polynomial.X * Polynomial.C β)) = algebraMap F K β
    rw [polyMapDeriv_X, Polynomial.derivative_X, one_mul, zero_add]
    change ιF (algebraMap (Polynomial F) (FractionRing (Polynomial F)) (Polynomial.C β)) = _
    rw [IsFractionRing.lift_algebraMap haeval_inj]
    exact Polynomial.aeval_C αK β

/-- **Extending a `ℂ`-Derivation Across Any Finitely Generated Field Extension in Characteristic 0:** -/
lemma extendDerivFinGen {F L : Type*} [Field F] [Algebra ℂ F] [Field L] [Algebra ℂ L]
    [Algebra F L] [IsScalarTower ℂ F L]
    (D : Derivation ℂ F F) (S : Finset L)
    (hS : IntermediateField.adjoin F (S : Set L) = ⊤) :
    ∃ D' : Derivation ℂ L L, ∀ x : F, D' (algebraMap F L x) = algebraMap F L (D x) := by
  suffices h : ∀ (T : Finset L),
      ∃ D_T : Derivation ℂ (IntermediateField.adjoin F (T : Set L))
          (IntermediateField.adjoin F (T : Set L)),
        ∀ x : F, D_T (algebraMap F _ x) = algebraMap F _ (D x) by
    obtain ⟨D_S, hD_S⟩ := h S
    let e : (IntermediateField.adjoin F (S : Set L)) ≃ₐ[F] L :=
      (IntermediateField.equivOfEq hS).trans IntermediateField.topEquiv
    have he_C : ∀ c : ℂ, e.toRingEquiv (algebraMap ℂ _ c) = algebraMap ℂ L c := fun c => by
      change e (algebraMap ℂ _ c) = algebraMap ℂ L c
      rw [IsScalarTower.algebraMap_apply ℂ F (IntermediateField.adjoin F (S : Set L)),
        e.commutes, ← IsScalarTower.algebraMap_apply ℂ F L]
    refine ⟨transportDeriv e.toRingEquiv he_C D_S, fun x => ?_⟩
    have hsymm : e.toRingEquiv.symm (algebraMap F L x) = algebraMap F _ x := by
      apply e.toRingEquiv.injective; rw [e.toRingEquiv.apply_symm_apply]; exact (e.commutes x).symm
    change e.toRingEquiv (D_S (e.toRingEquiv.symm (algebraMap F L x))) = algebraMap F L (D x)
    rw [hsymm, hD_S x]
    exact e.commutes (D x)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    let e0 : F ≃ₐ[F] (IntermediateField.adjoin F ((∅ : Finset L) : Set L)) :=
      (IntermediateField.botEquiv F L).symm.trans (IntermediateField.equivOfEq (by simp))
    have he0_C : ∀ c : ℂ, e0.toRingEquiv (algebraMap ℂ F c) = algebraMap ℂ _ c := fun c => by
      change e0 (algebraMap ℂ F c) = algebraMap ℂ _ c
      have h1 : e0 (algebraMap ℂ F c) = algebraMap F _ (algebraMap ℂ F c) := e0.commutes _
      rw [h1, ← IsScalarTower.algebraMap_apply ℂ F _]
    refine ⟨transportDeriv e0.toRingEquiv he0_C D, fun x => ?_⟩
    have hsymm : e0.toRingEquiv.symm (algebraMap F _ x) = x := by
      apply e0.toRingEquiv.injective; rw [e0.toRingEquiv.apply_symm_apply]; exact (e0.commutes x).symm
    change e0.toRingEquiv (D (e0.toRingEquiv.symm (algebraMap F _ x))) = algebraMap F _ (D x)
    rw [hsymm]
    exact e0.commutes (D x)
  | insert a T ha ih =>
    obtain ⟨D_T, hD_T⟩ := ih
    let KT := IntermediateField.adjoin F (T : Set L)
    let KTa := IntermediateField.adjoin KT ({a} : Set L)
    let K_ins := IntermediateField.adjoin F ((insert a T : Finset L) : Set L)
    have hKT_le : KT ≤ K_ins := IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin F _ (by simp [hx])
    have hadj_mem : ∀ z : L, z ∈ KTa ↔ z ∈ K_ins := fun z => by
      constructor
      · intro hz
        let K_ins_KT : IntermediateField KT L :=
          { K_ins.toSubfield with
            algebraMap_mem' := fun x => hKT_le x.2 }
        have hle : KTa ≤ K_ins_KT := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact IntermediateField.subset_adjoin F _ (by simp)
        exact hle hz
      · intro hz
        have hle : K_ins ≤ KTa.restrictScalars F := by
          rw [IntermediateField.adjoin_le_iff]
          intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hxT
          · exact IntermediateField.subset_adjoin KT ({x} : Set L) (Set.mem_singleton x)
          · exact KTa.algebraMap_mem ⟨x, IntermediateField.subset_adjoin F (T : Set L) hxT⟩
        exact hle hz
    have _ : IsScalarTower ℂ KT L := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℂ L c = (algebraMap ℂ KT c : L)
      rw [IsScalarTower.algebraMap_apply ℂ F KT c]
      exact IsScalarTower.algebraMap_apply ℂ F L c
    have hstep : ∃ D_a : Derivation ℂ KTa KTa,
        ∀ y : KT, D_a (algebraMap KT KTa y) = algebraMap KT KTa (D_T y) := by
      by_cases halg : IsAlgebraic KT a
      · exact extendDerivSimpleAlg D_T halg
      · obtain ⟨D_a, hD_a, _⟩ := extendDerivSimpleTrans D_T halg 0
        exact ⟨D_a, hD_a⟩
    obtain ⟨D_a, hD_a⟩ := hstep
    let e_eq : KTa ≃+* K_ins :=
      { toFun := fun z => ⟨z.1, (hadj_mem z.1).mp z.2⟩
        invFun := fun z => ⟨z.1, (hadj_mem z.1).mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have he_eq_C : ∀ c : ℂ, e_eq (algebraMap ℂ KTa c) = algebraMap ℂ K_ins c := fun c => by
      apply Subtype.ext
      change (algebraMap ℂ KTa c : L) = (algebraMap ℂ K_ins c : L)
      rw [IsScalarTower.algebraMap_apply ℂ KT KTa c, IsScalarTower.algebraMap_apply ℂ F KT c,
        IsScalarTower.algebraMap_apply ℂ F K_ins c]
      rfl
    refine ⟨transportDeriv e_eq he_eq_C D_a, fun x => ?_⟩
    have hsymm : e_eq.symm (algebraMap F K_ins x) = algebraMap KT KTa (algebraMap F KT x) :=
      Subtype.ext rfl
    change e_eq (D_a (e_eq.symm (algebraMap F K_ins x))) = algebraMap F K_ins (D x)
    rw [hsymm, hD_a (algebraMap F KT x), hD_T x]
    exact Subtype.ext rfl

/-- **Transcendence-Derivation Criterion (`isAlgebraic_of_forall_deriv_zero`):** -/
theorem isAlgebraic_of_forall_deriv_zero {F L : Type*} [Field F] [Algebra ℂ F]
    [Field L] [Algebra ℂ L] [Algebra F L] [IsScalarTower ℂ F L]
    (S : Finset L) (hS : IntermediateField.adjoin F (S : Set L) = ⊤)
    {u : L} (hD : ∀ D : Derivation ℂ L L, (∀ x : F, D (algebraMap F L x) = 0) → D u = 0) :
    IsAlgebraic F u := by
  by_contra htr
  obtain ⟨D_u, hD_uF, hD_uu⟩ := extendDerivSimpleTrans (0 : Derivation ℂ F F) htr (1 : F)
  let Ku := IntermediateField.adjoin F ({u} : Set L)
  have _ : IsScalarTower ℂ Ku L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ L c = (algebraMap ℂ Ku c : L)
    rw [IsScalarTower.algebraMap_apply ℂ F Ku c]
    exact IsScalarTower.algebraMap_apply ℂ F L c
  have hS_Ku : IntermediateField.adjoin Ku (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (S : Set L) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin F (S : Set L) ≤
        (IntermediateField.adjoin Ku (S : Set L)).restrictScalars F := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      exact IntermediateField.subset_adjoin Ku (S : Set L) hs
    exact hle hz
  obtain ⟨D_L, hD_L⟩ := extendDerivFinGen D_u S hS_Ku
  have hDL_F : ∀ x : F, D_L (algebraMap F L x) = 0 := fun x => by
    have : algebraMap F L x = algebraMap Ku L (algebraMap F Ku x) := rfl
    rw [this, hD_L, hD_uF]
    simp
  have hDL_u : D_L u = 1 := by
    let uK : Ku := ⟨u, IntermediateField.subset_adjoin F {u} (Set.mem_singleton u)⟩
    have : u = algebraMap Ku L uK := rfl
    rw [this, hD_L uK, hD_uu, map_one, map_one]
  have h0 := hD D_L hDL_F
  rw [hDL_u] at h0
  exact one_ne_zero h0

/-- Helper: `xGen ^ k = ⟨X^k, 0⟩` in `WeierstrassCoordRing ℂ A B`. -/
private lemma xGen_pow_eq (A B : ℂ) (k : ℕ) :
    (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k = ⟨Polynomial.X ^ k, 0⟩ := by
  induction k with
  | zero => apply WeierstrassCoordRing.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]

/-- Helper: `⟨monomial n a, 0⟩ = ofBase a * xGen ^ n` in `WeierstrassCoordRing ℂ A B`. -/
private lemma monomial_zero_eq_ofBase_mul_xGen_pow (A B : ℂ) (n : ℕ) (a : ℂ) :
    (⟨Polynomial.monomial n a, 0⟩ : WeierstrassCoordRing ℂ A B) =
      WeierstrassCoordRing.ofBase A B a * (WeierstrassCoordRing.xGen A B) ^ n := by
  rw [xGen_pow_eq]
  apply WeierstrassCoordRing.ext
  · simp [WeierstrassCoordRing.ofBase, Polynomial.C_mul_X_pow_eq_monomial]
  · simp [WeierstrassCoordRing.ofBase]

/-- Helper: `delta (xGen ^ k) = k * xGen^(k-1) * (2 * yGen)`. -/
private lemma delta_xGen_pow (A B : ℂ) (k : ℕ) :
    WeierstrassCoordRing.delta ((WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k) =
      (k : WeierstrassCoordRing ℂ A B) * (WeierstrassCoordRing.xGen A B) ^ (k - 1) *
        (2 * WeierstrassCoordRing.yGen A B) := by
  induction k with
  | zero => simp [WeierstrassCoordRing.delta_one]
  | succ k ih =>
    rw [pow_succ, WeierstrassCoordRing.delta_mul, ih, WeierstrassCoordRing.delta_xGen]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring

/-- Every `EllipticAffineRing ℂ A B m ⧸ Z` fraction field `K_Z` is finitely generated as a field
over `ℂ` by `{x, y, X_0, ..., X_{m-1}}`. -/
lemma adjoin_gens_eq_top_KZ {A B : ℂ} {m : ℕ}
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime] :
    let toK : EllipticAffineRing ℂ A B m →ₐ[ℂ]
        FractionRing (EllipticAffineRing ℂ A B m ⧸ Z) :=
      (IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z) _).comp (Ideal.Quotient.mkₐ ℂ Z)
    let S : Finset (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) :=
      insert (toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B)))
        (insert (toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)))
          (Finset.univ.image fun i : Fin m => toK (MvPolynomial.X i)))
    IntermediateField.adjoin ℂ (S : Set (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))) = ⊤ := by
  intro toK S
  rw [eq_top_iff]
  intro z _
  let M := IntermediateField.adjoin ℂ (S : Set (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
  have hx_mem : toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B)) ∈ M :=
    IntermediateField.subset_adjoin ℂ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hy_mem : toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)) ∈ M :=
    IntermediateField.subset_adjoin ℂ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hX_mem : ∀ i : Fin m, toK (MvPolynomial.X i) ∈ M := fun i =>
    IntermediateField.subset_adjoin ℂ _
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hR_mem : ∀ r : EllipticAffineRing ℂ A B m, toK r ∈ M := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C u =>
      have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
        apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
      have hpoly : ∀ q : Polynomial ℂ,
          toK (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A B)) ∈ M := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h1 h2 =>
          have : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
            apply WeierstrassCoordRing.ext <;> simp
          rw [this, map_add, map_add]; exact add_mem h1 h2
        | monomial n a =>
          rw [monomial_zero_eq_ofBase_mul_xGen_pow, map_mul, map_pow, map_mul, map_pow]
          have ha : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B a)) = algebraMap ℂ _ a :=
            toK.commutes a
          rw [ha]
          exact mul_mem (M.algebraMap_mem a) (pow_mem hx_mem n)
      rw [hu, map_add, map_mul, map_add, map_mul]
      exact add_mem (hpoly u.p) (mul_mem (hpoly u.q) hy_mem)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX_mem i)
  refine Localization.induction_on z ?_
  rintro ⟨a, b⟩
  have hmk : Localization.mk a b =
      algebraMap (EllipticAffineRing ℂ A B m ⧸ Z) _ a / algebraMap (EllipticAffineRing ℂ A B m ⧸ Z) _ b.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk]
  obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨rb, hrb⟩ := Ideal.Quotient.mk_surjective b.1
  rw [← hrb]
  exact div_mem (hR_mem ra) (hR_mem rb)

/-- The canonical `ℂ`-derivation `δ_E` on `FractionRing (WeierstrassCoordRing ℂ A B)` extending
`WeierstrassCoordRing.delta`. -/
def deltaFrac (A B : ℂ) :
    Derivation ℂ (FractionRing (WeierstrassCoordRing ℂ A B))
      (FractionRing (WeierstrassCoordRing ℂ A B)) :=
  extendDerivToFracDomain
    { toFun := fun u => algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta u)
      map_add' := fun u v => by rw [WeierstrassCoordRing.delta_add, map_add]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        have h1 : algebraMap ℂ (WeierstrassCoordRing ℂ A B) c = WeierstrassCoordRing.ofBase A B c := rfl
        rw [h1, WeierstrassCoordRing.delta_mul, WeierstrassCoordRing.delta_ofBase, zero_mul, zero_add,
          map_mul, ← h1, ← IsScalarTower.algebraMap_apply ℂ (WeierstrassCoordRing ℂ A B) _]
      map_one_eq_zero' := by
        change algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta 1) = 0
        rw [WeierstrassCoordRing.delta_one, map_zero]
      leibniz' := fun u v => by
        change algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta (u * v)) =
          u • algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta v) +
          v • algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta u)
        rw [WeierstrassCoordRing.delta_mul, map_add, map_mul, map_mul,
          Algebra.smul_def, Algebra.smul_def]
        ring }

lemma deltaFrac_algebraMap (A B : ℂ) (u : WeierstrassCoordRing ℂ A B) :
    deltaFrac A B (algebraMap (WeierstrassCoordRing ℂ A B) _ u) =
      algebraMap (WeierstrassCoordRing ℂ A B) _ (WeierstrassCoordRing.delta u) :=
  extendDerivToFracDomain_apply _ u

/-- If `¬ IsConstOnCurve Γ`, then `Γ.weierstrassToFuncField` is injective. -/
lemma weierstrassToFuncField_injective_of_not_isConstOnCurve {A B : ℂ} {m : ℕ}
    (Γ : ConcreteCurveModel A B m) (hnonconst : ¬ IsConstOnCurve Γ) :
    Function.Injective Γ.weierstrassToFuncField := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu_ne
  let normU : Polynomial ℂ :=
    u.p ^ 2 - (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) * u.q ^ 2
  have hcub_ne : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : Polynomial ℂ) ≠ 0 := by
    intro hc
    have h3 := congrArg (fun p : Polynomial ℂ => p.coeff 3) hc
    simp at h3
  have hnorm_ne : normU ≠ 0 := by
    intro h0
    have heq : u.p ^ 2 = (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) * u.q ^ 2 :=
      sub_eq_zero.mp h0
    by_cases hq : u.q = 0
    · rw [hq, zero_pow (by norm_num), mul_zero] at heq
      have hp : u.p = 0 := eq_zero_of_pow_eq_zero heq
      exact hu_ne (WeierstrassCoordRing.ext hp hq)
    · have hdeg := congrArg Polynomial.natDegree heq
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hcub_ne (pow_ne_zero 2 hq),
        Polynomial.natDegree_pow] at hdeg
      have hcub_deg : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : Polynomial ℂ).natDegree = 3 := by
        compute_degree!
      rw [hcub_deg] at hdeg
      omega
  have hnorm_eval : Polynomial.aeval Γ.xCoord normU = 0 := by
    have hmul : Γ.weierstrassToFuncField (u * ⟨u.p, -u.q⟩) = 0 := by
      rw [map_mul, hu, zero_mul]
    have hprod : u * ⟨u.p, -u.q⟩ = ⟨normU, 0⟩ := by
      apply WeierstrassCoordRing.ext
      · simp only [WeierstrassCoordRing.mul_p, normU, weierstrassCubic]; ring
      · simp only [WeierstrassCoordRing.mul_q]; ring
    rw [hprod] at hmul
    have haeval : ∀ q : Polynomial ℂ,
        Γ.weierstrassToFuncField ⟨q, 0⟩ = Polynomial.aeval Γ.xCoord q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply WeierstrassCoordRing.ext <;> simp
        rw [this, map_add, map_add, h1, h2]
      | monomial n a =>
        rw [monomial_zero_eq_ofBase_mul_xGen_pow, map_mul, map_pow, Polynomial.aeval_monomial]
        have ha : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B a) = algebraMap ℂ Γ.FuncField a :=
          Γ.weierstrassToFuncField.commutes a
        rw [ha]; rfl
    rwa [← haeval]
  have halg : IsIntegral ℂ Γ.xCoord := isAlgebraic_iff_isIntegral.mp ⟨normU, hnorm_ne, hnorm_eval⟩
  obtain ⟨c, hc⟩ := eq_algebraMap_of_isIntegral_algClosed halg
  exact hnonconst ⟨c, hc⟩

set_option maxHeartbeats 400000 in
/-- **Impossibility of `δ_E(u) = 1` in `ℂ(E)` when `¬ IsConstOnCurve Γ`:** -/
lemma deltaFrac_eq_one_impossible {A B : ℂ} {m : ℕ}
    (Γ : ConcreteCurveModel A B m) (hnonconst : ¬ IsConstOnCurve Γ) :
    ¬ ∃ u : FractionRing (WeierstrassCoordRing ℂ A B), deltaFrac A B u = 1 := by
  rintro ⟨u, hu⟩
  have hinj : Function.Injective Γ.weierstrassToFuncField :=
    weierstrassToFuncField_injective_of_not_isConstOnCurve Γ hnonconst
  let ιE : FractionRing (WeierstrassCoordRing ℂ A B) →+* Γ.FuncField :=
    IsFractionRing.lift hinj
  have hcomp : ∀ w : WeierstrassCoordRing ℂ A B,
      ιE (algebraMap (WeierstrassCoordRing ℂ A B) _ w) = Γ.weierstrassToFuncField w :=
    fun w => IsFractionRing.lift_algebraMap hinj w
  have hd_w : ∀ w : WeierstrassCoordRing ℂ A B,
      Γ.d_ext (Γ.weierstrassToFuncField w) =
        Γ.weierstrassToFuncField (WeierstrassCoordRing.delta w) • Γ.omegaE_pullback := by
    intro w
    have hpoly : ∀ q : Polynomial ℂ,
        Γ.d_ext (Γ.weierstrassToFuncField ⟨q, 0⟩) =
          Γ.weierstrassToFuncField (WeierstrassCoordRing.delta ⟨q, 0⟩) • Γ.omegaE_pullback := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have hadd : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply WeierstrassCoordRing.ext <;> simp
        rw [hadd, map_add, map_add, WeierstrassCoordRing.delta_add, map_add, add_smul, h1, h2]
      | monomial n a =>
        rw [monomial_zero_eq_ofBase_mul_xGen_pow, map_mul, map_pow, Γ.d_ext.leibniz]
        have ha_eq : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B a) =
            algebraMap ℂ Γ.FuncField a := Γ.weierstrassToFuncField.commutes a
        rw [ha_eq, Γ.d_ext.map_algebraMap, smul_zero, add_zero, Γ.d_ext.leibniz_pow]
        have hx_eq : Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B) = Γ.xCoord := rfl
        rw [hx_eq, ← Γ.two_y_smul_omegaE_pullback]
        rw [WeierstrassCoordRing.delta_mul, WeierstrassCoordRing.delta_ofBase, zero_mul, zero_add,
          delta_xGen_pow A B n, map_mul, map_mul, map_mul, map_natCast, map_pow, map_mul, map_ofNat,
          ha_eq, hx_eq]
        change algebraMap ℂ Γ.FuncField a • ((n : ℕ) • (Γ.xCoord ^ (n - 1) • ((2 * Γ.yCoord) • Γ.omegaE_pullback))) =
          (algebraMap ℂ Γ.FuncField a * ((n : Γ.FuncField) * Γ.xCoord ^ (n - 1) * (2 * Γ.yCoord))) • Γ.omegaE_pullback
        rw [← Nat.cast_smul_eq_nsmul Γ.FuncField, smul_smul, smul_smul, smul_smul]
        congr 1; ring
    have hw : w = ⟨w.p, 0⟩ + ⟨w.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
    rw [hw, map_add, map_mul, map_add, Γ.d_ext.leibniz, hpoly w.p, hpoly w.q]
    have hy_eq : Γ.weierstrassToFuncField (WeierstrassCoordRing.yGen A B) = Γ.yCoord := rfl
    have hx_eq : Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B) = Γ.xCoord := rfl
    have hA_eq : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B A) =
        algebraMap ℂ Γ.FuncField A := Γ.weierstrassToFuncField.commutes A
    rw [hy_eq, ← Γ.cubicDeriv_smul_omegaE_pullback,
      WeierstrassCoordRing.delta_add, WeierstrassCoordRing.delta_mul,
      WeierstrassCoordRing.delta_yGen, map_add, map_add, map_mul, map_mul, map_add, map_mul,
      map_pow, map_ofNat, hA_eq, hx_eq, hy_eq, smul_smul, smul_smul, ← add_smul, ← add_smul]
    refine congrArg (· • Γ.omegaE_pullback) ?_
    ring
  revert hu
  refine Localization.induction_on u ?_
  rintro ⟨a, b⟩ hu
  have hmk : Localization.mk a b =
      algebraMap (WeierstrassCoordRing ℂ A B) _ a / algebraMap (WeierstrassCoordRing ℂ A B) _ b.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk] at hu
  have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hιb_ne : Γ.weierstrassToFuncField b.1 ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb_ne
  have hbm_ne : algebraMap (WeierstrassCoordRing ℂ A B) (FractionRing (WeierstrassCoordRing ℂ A B)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb_ne
  have hmul := congrArg Γ.d_ext (div_mul_cancel₀ (Γ.weierstrassToFuncField a) hιb_ne)
  rw [Γ.d_ext.leibniz, hd_w a, hd_w b.1, smul_smul] at hmul
  have hmul_f := congrArg (deltaFrac A B) (div_mul_cancel₀ (algebraMap (WeierstrassCoordRing ℂ A B) _ a) hbm_ne)
  rw [(deltaFrac A B).leibniz, deltaFrac_algebraMap, deltaFrac_algebraMap, smul_eq_mul, smul_eq_mul] at hmul_f
  have hι_f := congrArg ιE hmul_f
  rw [map_add, map_mul, map_mul, map_div₀, hcomp, hcomp, hcomp, hcomp] at hι_f
  have h1 : Γ.weierstrassToFuncField b.1 • Γ.d_ext (Γ.weierstrassToFuncField a / Γ.weierstrassToFuncField b.1) =
      (Γ.weierstrassToFuncField (WeierstrassCoordRing.delta a) -
        (Γ.weierstrassToFuncField a / Γ.weierstrassToFuncField b.1) *
          Γ.weierstrassToFuncField (WeierstrassCoordRing.delta b.1)) • Γ.omegaE_pullback := by
    rw [sub_smul]
    exact eq_sub_of_add_eq' hmul
  have h2 : ιE (deltaFrac A B (algebraMap _ _ a / algebraMap _ _ b.1)) * Γ.weierstrassToFuncField b.1 =
      Γ.weierstrassToFuncField (WeierstrassCoordRing.delta a) -
        (Γ.weierstrassToFuncField a / Γ.weierstrassToFuncField b.1) *
          Γ.weierstrassToFuncField (WeierstrassCoordRing.delta b.1) := by
    rw [mul_comm]; exact eq_sub_of_add_eq' hι_f
  rw [hu, map_one, one_mul] at h2
  rw [← h2] at h1
  have hinv := congrArg (fun v => (Γ.weierstrassToFuncField b.1)⁻¹ • v) h1
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hιb_ne, one_smul, one_smul] at hinv
  exact concrete_omegaE_unconditionally_not_exact Γ hnonconst ⟨_, hinv⟩

set_option maxHeartbeats 400000 in
/-- Every `ℂ`-derivation `D` on `K_Z = FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)` decomposes
in terms of the invariant frame `(deltaCoeff, pderiv 0, ..., pderiv (m - 1))` and annihilates the
row space of `(ringJacobian g).map toK`. -/
lemma deriv_KZ_frame_decomp {A B : ℂ} {m : ℕ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {Z : Ideal (EllipticAffineRing ℂ A B m)} [Z.IsPrime]
    {n : ℕ} (g : Fin n → EllipticAffineRing ℂ A B m) (hg : Ideal.span (Set.range g) = Z)
    (D : Derivation ℂ (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))) :
    let R := EllipticAffineRing ℂ A B m
    let K_Z := FractionRing (R ⧸ Z)
    let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
    let J_Z : Matrix (Fin n) (Fin (m + 1)) K_Z := (ringJacobian g).map toK.toRingHom
    ∃ v : Fin (m + 1) → K_Z,
      (∀ f : R, D (toK f) = v 0 * toK (deltaCoeff f) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f)) ∧
      (∀ w ∈ Submodule.span K_Z (Set.range J_Z), ∑ j : Fin (m + 1), w j * v j = 0) := by
  intro R K_Z toK J_Z
  let xZ : K_Z := toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
  let yZ : K_Z := toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B))
  have hrelZ : yZ ^ 2 = xZ ^ 3 + algebraMap ℂ K_Z A * xZ + algebraMap ℂ K_Z B := by
    have h := congrArg (fun u => toK (MvPolynomial.C u)) (WeierstrassCoordRing.yGen_sq (R := ℂ) A B)
    have hA : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B A)) = algebraMap ℂ K_Z A := toK.commutes A
    have hB : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B B)) = algebraMap ℂ K_Z B := toK.commutes B
    simpa only [xZ, yZ, map_pow, map_add, map_mul, hA, hB] using h
  obtain ⟨U, V, hUV⟩ := SmoothCurveModel.omegaE_regular_on_affine A B hΔ
  have heval := congrArg (Polynomial.aeval xZ) hUV
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    map_ofNat] at heval
  rw [← hrelZ] at heval
  have h2ne : (2 : K_Z) ≠ 0 := by
    have : (2 : K_Z) = algebraMap ℂ K_Z (2 : ℂ) := by rw [map_ofNat]
    rw [this]; exact (_root_.map_ne_zero _).mpr (by norm_num)
  have hDy_rel : 2 * yZ * D yZ = (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D xZ := by
    have h := congrArg D hrelZ
    simp only [map_add, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    rw [D.map_algebraMap A, D.map_algebraMap B] at h
    norm_num at h
    linear_combination h
  let v0 : K_Z := (2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ + Polynomial.aeval xZ V * D yZ
  have hDx : D xZ = v0 * (2 * yZ) := by
    have h1 : 2 * yZ * (Polynomial.aeval xZ V * D yZ) =
        Polynomial.aeval xZ V * (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D xZ := by
      calc 2 * yZ * (Polynomial.aeval xZ V * D yZ)
          = Polynomial.aeval xZ V * (2 * yZ * D yZ) := by ring
        _ = Polynomial.aeval xZ V * ((3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D xZ) := by rw [hDy_rel]
        _ = _ := by ring
    have h2 : v0 * (2 * yZ) =
        (Polynomial.aeval xZ U * yZ ^ 2 + Polynomial.aeval xZ V * (3 * xZ ^ 2 + algebraMap ℂ K_Z A)) * D xZ := by
      simp only [v0]
      calc ((2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ + Polynomial.aeval xZ V * D yZ) * (2 * yZ)
          = ((2 : K_Z)⁻¹ * 2) * Polynomial.aeval xZ U * yZ ^ 2 * D xZ +
              2 * yZ * (Polynomial.aeval xZ V * D yZ) := by ring
        _ = Polynomial.aeval xZ U * yZ ^ 2 * D xZ +
              Polynomial.aeval xZ V * (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D xZ := by
            rw [inv_mul_cancel₀ h2ne, one_mul, h1]
        _ = _ := by ring
    rw [h2, heval, one_mul]
  have hDy : D yZ = v0 * (3 * xZ ^ 2 + algebraMap ℂ K_Z A) := by
    have h1 : (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * ((2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ) =
        Polynomial.aeval xZ U * yZ ^ 2 * D yZ := by
      calc (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * ((2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ)
          = (2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * ((3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D xZ) := by ring
        _ = (2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * (2 * yZ * D yZ) := by rw [← hDy_rel]
        _ = ((2 : K_Z)⁻¹ * 2) * Polynomial.aeval xZ U * yZ ^ 2 * D yZ := by ring
        _ = Polynomial.aeval xZ U * yZ ^ 2 * D yZ := by rw [inv_mul_cancel₀ h2ne, one_mul]
    have h2 : v0 * (3 * xZ ^ 2 + algebraMap ℂ K_Z A) =
        (Polynomial.aeval xZ U * yZ ^ 2 + Polynomial.aeval xZ V * (3 * xZ ^ 2 + algebraMap ℂ K_Z A)) * D yZ := by
      simp only [v0]
      calc ((2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ + Polynomial.aeval xZ V * D yZ) *
              (3 * xZ ^ 2 + algebraMap ℂ K_Z A)
          = (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * ((2 : K_Z)⁻¹ * Polynomial.aeval xZ U * yZ * D xZ) +
              Polynomial.aeval xZ V * (3 * xZ ^ 2 + algebraMap ℂ K_Z A) * D yZ := by ring
        _ = _ := by rw [h1]; ring
    rw [h2, heval, one_mul]
  let v : Fin (m + 1) → K_Z := Fin.cons v0 (fun i => D (toK (MvPolynomial.X i)))
  have hformula : ∀ f : R,
      D (toK f) = v 0 * toK (deltaCoeff f) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u =>
      have hpoly : ∀ q : Polynomial ℂ,
          D (toK (MvPolynomial.C ⟨q, 0⟩)) = v0 * toK (MvPolynomial.C (WeierstrassCoordRing.delta ⟨q, 0⟩)) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h1 h2 =>
          have hadd : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
            apply WeierstrassCoordRing.ext <;> simp
          rw [hadd, map_add, map_add, map_add, WeierstrassCoordRing.delta_add, map_add, map_add,
            mul_add, h1, h2]
        | monomial n a =>
          have ha_eq : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B a)) = algebraMap ℂ K_Z a :=
            toK.commutes a
          rw [monomial_zero_eq_ofBase_mul_xGen_pow, map_mul, map_pow, map_mul, map_pow, D.leibniz, ha_eq,
            D.map_algebraMap, smul_zero, add_zero, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          rw [WeierstrassCoordRing.delta_mul, WeierstrassCoordRing.delta_ofBase, zero_mul, zero_add,
            delta_xGen_pow A B n]
          simp only [map_mul, map_pow, map_natCast, map_ofNat, ha_eq]
          change algebraMap ℂ K_Z a * ((n : K_Z) * (xZ ^ (n - 1) * D xZ)) =
            v0 * (algebraMap ℂ K_Z a * ((n : K_Z) * xZ ^ (n - 1) * (2 * yZ)))
          rw [hDx]; ring
      have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
        apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
      have hA_eq : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B A)) = algebraMap ℂ K_Z A :=
        toK.commutes A
      simp only [deltaCoeff_C, MvPolynomial.pderiv_C, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, v, Fin.cons_zero]
      rw [hu, map_add, map_mul, map_add, map_mul, map_add, D.leibniz, smul_eq_mul, smul_eq_mul,
        hpoly u.p, hpoly u.q,
        WeierstrassCoordRing.delta_add, WeierstrassCoordRing.delta_mul, WeierstrassCoordRing.delta_yGen]
      simp only [map_add, map_mul, map_pow, map_ofNat, hA_eq]
      change v0 * toK (MvPolynomial.C (WeierstrassCoordRing.delta ⟨u.p, 0⟩)) +
          (toK (MvPolynomial.C ⟨u.q, 0⟩) * D yZ +
            yZ * (v0 * toK (MvPolynomial.C (WeierstrassCoordRing.delta ⟨u.q, 0⟩)))) =
        v0 * (toK (MvPolynomial.C (WeierstrassCoordRing.delta ⟨u.p, 0⟩)) +
          (toK (MvPolynomial.C (WeierstrassCoordRing.delta ⟨u.q, 0⟩)) * yZ +
            toK (MvPolynomial.C ⟨u.q, 0⟩) * (3 * xZ ^ 2 + algebraMap ℂ K_Z A)))
      rw [hDy]; ring
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, deltaCoeff_add, map_add, mul_add]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring
    | mul_X p i hp =>
      rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hp, deltaCoeff_mul, deltaCoeff_X,
        mul_zero, add_zero, map_mul]
      have hpd : ∀ j : Fin m, toK (MvPolynomial.pderiv j (p * MvPolynomial.X i)) =
          toK p * toK ((Pi.single j (1 : R) : Fin m → R) i) +
            toK (MvPolynomial.X i) * toK (MvPolynomial.pderiv j p) := fun j => by
        rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      have hsum : ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j (p * MvPolynomial.X i)) =
          toK p * v i.succ + toK (MvPolynomial.X i) * ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j p) := by
        simp only [hpd, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [Pi.single_eq_same, map_one, mul_one, mul_comm]
          · intro j _ hji; rw [Pi.single_eq_of_ne hji.symm, map_zero, mul_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      change toK p * v i.succ + toK (MvPolynomial.X i) * (v 0 * toK (deltaCoeff p) +
          ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j p)) =
        v 0 * (toK (deltaCoeff p) * toK (MvPolynomial.X i)) +
          (toK p * v i.succ + toK (MvPolynomial.X i) * ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j p))
      ring
  refine ⟨v, hformula, ?_⟩
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨r, rfl⟩
    have hgr0 : toK (g r) = 0 := by
      have hmem : g r ∈ Z := hg ▸ Ideal.subset_span ⟨r, rfl⟩
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (g r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have h0 := congrArg D hgr0
    rw [map_zero, hformula (g r)] at h0
    rw [Fin.sum_univ_succ]
    change toK (deltaCoeff (g r)) * v 0 + ∑ i : Fin m, toK (MvPolynomial.pderiv i (g r)) * v i.succ = 0
    have h0' : v 0 * toK (deltaCoeff (g r)) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i (g r)) = 0 := h0
    rw [mul_comm (toK (deltaCoeff (g r))) (v 0)]
    have hs : ∑ i : Fin m, toK (MvPolynomial.pderiv i (g r)) * v i.succ =
        ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i (g r)) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hs]; exact h0'
  · simp
  · intro a b _ _ ha hb
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  · intro c a _ ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]

set_option maxHeartbeats 400000 in
/-- **Conormal Dichotomy over `K_Z` Forces `IsConstOnCurve Γ`:** -/
theorem conormal_dichotomy_over_KZ_forces_isConstOnCurve
    {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)
    {wFull vFull : Fin (m + 1) → ℝ} {C_star : ℝ}
    (hsep : SeparatedWeights wFull vFull C_star)
    {Z : Ideal (EllipticAffineRing ℂ A B m)} [Z.IsPrime] (_hZ_ne_bot : Z ≠ ⊥) (hZ_le : Z ≤ Γ.p)
    {n : ℕ} (g : Fin n → EllipticAffineRing ℂ A B m) (hg : Ideal.span (Set.range g) = Z)
    {k : ℕ} (hk_pos : 1 ≤ k)
    (M_Z : Matrix (Fin k) (Fin (m + 1)) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
    (piv : Fin k → Fin (m + 1))
    (hRREF : IsDescRREF M_Z piv)
    (hspan : Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (Set.range ((ringJacobian g).map
          ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
            (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)).toRingHom)))
    (htrans : ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M_Z B_set →
      ∏ a ∈ Finset.univ.image piv, wFull a ≤ C_star * ∏ b ∈ B_set, vFull b) :
    IsConstOnCurve Γ := by
  let R := EllipticAffineRing ℂ A B m
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  let J_Z : Matrix (Fin n) (Fin (m + 1)) K_Z := (ringJacobian g).map toK.toRingHom
  let xZ : K_Z := toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
  let yZ : K_Z := toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B))
  rcases normalBasis_dichotomy hsep hRREF htrans with ⟨_, r0, _, hrow0⟩ | ⟨_, hrows⟩
  · -- Case 1: `e_0 ∈ rowspace(J_Z)`, so every `D ∈ Der_ℂ(K_Z)` satisfies `D xZ = 0`.
    have hDx_all : ∀ D : Derivation ℂ K_Z K_Z, (∀ c : ℂ, D (algebraMap ℂ K_Z c) = 0) → D xZ = 0 := by
      intro D _
      obtain ⟨v, hform, horth⟩ := deriv_KZ_frame_decomp Γ.hΔ g hg D
      have he0_mem : (Pi.single (0 : Fin (m + 1)) (1 : K_Z)) ∈ Submodule.span K_Z (Set.range J_Z) := by
        rw [← hspan, ← hrow0]
        exact Submodule.subset_span ⟨r0, rfl⟩
      have hv0 : v 0 = 0 := by
        have h0 := horth _ he0_mem
        rw [Finset.sum_eq_single (0 : Fin (m + 1))] at h0
        · simpa using h0
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hx : D xZ = v 0 * toK (deltaCoeff (MvPolynomial.C (WeierstrassCoordRing.xGen A B))) +
          ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i (MvPolynomial.C (WeierstrassCoordRing.xGen A B))) :=
        hform (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
      rw [hv0, zero_mul, zero_add] at hx
      simp [hx]
    let S_gens : Finset K_Z :=
      insert xZ (insert yZ (Finset.univ.image fun i : Fin m => toK (MvPolynomial.X i)))
    have hS_top : IntermediateField.adjoin ℂ (S_gens : Set K_Z) = ⊤ := adjoin_gens_eq_top_KZ Z
    have halg_x : IsAlgebraic ℂ xZ := isAlgebraic_of_forall_deriv_zero S_gens hS_top hDx_all
    obtain ⟨c, hc⟩ := eq_algebraMap_of_isIntegral_algClosed halg_x.isIntegral
    have hmem_Z : MvPolynomial.C (WeierstrassCoordRing.xGen A B) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∈ Z := by
      have h0 : toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B) -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 := by
        have hc_eq : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = algebraMap ℂ K_Z c :=
          toK.commutes c
        rw [map_sub, hc_eq]
        exact sub_eq_zero.mpr hc
      have hmk0 : Ideal.Quotient.mk Z (MvPolynomial.C (WeierstrassCoordRing.xGen A B) -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 :=
        IsFractionRing.injective (R ⧸ Z) K_Z (by simpa [toK] using h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    refine ⟨c, ?_⟩
    have hmem_p : MvPolynomial.C (WeierstrassCoordRing.xGen A B) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∈ Γ.p := hZ_le hmem_Z
    have h0 : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.xGen A B) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem_p, map_zero]
    have hc_eq : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) =
        algebraMap ℂ Γ.FuncField c := Γ.toFuncField.commutes c
    rw [map_sub, hc_eq] at h0
    exact sub_eq_zero.mp h0
  · -- Case 2: `0 ∉ A` and every row `r` equals `e_{piv r} - e_0`.
    by_contra hnonconst
    let r0 : Fin k := ⟨0, hk_pos⟩
    have hpiv_ne : piv r0 ≠ 0 := by
      intro h0
      have hrow := hrows r0
      have h1 := congrFun hrow 0
      rw [h0] at h1
      simp only [Pi.sub_apply, Pi.single_eq_same, sub_self] at h1
      have h2 := hRREF.pivot_one r0
      rw [h0] at h2
      exact one_ne_zero (h2.symm.trans h1)
    let i0 : Fin m := (piv r0).pred hpiv_ne
    have hi0_succ : i0.succ = piv r0 := Fin.succ_pred _ _
    let toK_E : WeierstrassCoordRing ℂ A B →ₐ[ℂ] K_Z :=
      toK.comp (ConcreteCurveModel.weierstrassToAffine (A := A) (B := B) (m := m))
    have htoK_E_apply : ∀ u : WeierstrassCoordRing ℂ A B, toK_E u = toK (MvPolynomial.C u) := fun _ => rfl
    have htoK_E_inj : Function.Injective toK_E := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hmemZ : MvPolynomial.C u ∈ Z := by
        have hmk0 : Ideal.Quotient.mk Z (MvPolynomial.C u) = 0 :=
          IsFractionRing.injective (R ⧸ Z) K_Z (by simpa [htoK_E_apply, toK] using hu)
        exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      have hmemp : MvPolynomial.C u ∈ Γ.p := hZ_le hmemZ
      have h0 : Γ.weierstrassToFuncField u = 0 := by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p (MvPolynomial.C u)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemp, map_zero]
      exact weierstrassToFuncField_injective_of_not_isConstOnCurve Γ hnonconst (h0.trans (map_zero _).symm)
    let F_E := FractionRing (WeierstrassCoordRing ℂ A B)
    let ιE : F_E →+* K_Z := IsFractionRing.lift htoK_E_inj
    let _ : Algebra F_E K_Z := ιE.toAlgebra
    have _ : IsScalarTower ℂ F_E K_Z := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap ℂ K_Z c = ιE (algebraMap (WeierstrassCoordRing ℂ A B) F_E (WeierstrassCoordRing.ofBase A B c))
      rw [IsFractionRing.lift_algebraMap htoK_E_inj]
      exact (toK_E.commutes c).symm
    have hD_rel : ∀ D : Derivation ℂ K_Z K_Z, D xZ = 2 * yZ * D (toK (MvPolynomial.X i0)) := by
      intro D
      obtain ⟨v, hform, horth⟩ := deriv_KZ_frame_decomp Γ.hΔ g hg D
      have hmem : M_Z r0 ∈ Submodule.span K_Z (Set.range J_Z) := by
        rw [← hspan]; exact Submodule.subset_span ⟨r0, rfl⟩
      have h0 := horth _ hmem
      rw [hrows r0] at h0
      have hsub : v (piv r0) - v 0 = 0 := by
        have hsum : ∑ j : Fin (m + 1),
            ((Pi.single (piv r0) (1 : K_Z) : Fin (m + 1) → K_Z) j -
              (Pi.single (0 : Fin (m + 1)) (1 : K_Z) : Fin (m + 1) → K_Z) j) * v j =
            v (piv r0) - v 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (piv r0), Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hsum]; exact h0
      have hv_eq : v i0.succ = v 0 := by rw [hi0_succ]; exact sub_eq_zero.mp hsub
      have hDx : D xZ = v 0 * toK (deltaCoeff (MvPolynomial.C (WeierstrassCoordRing.xGen A B))) +
          ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j (MvPolynomial.C (WeierstrassCoordRing.xGen A B))) :=
        hform (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
      have hDXi : D (toK (MvPolynomial.X i0)) = v 0 * toK (deltaCoeff (MvPolynomial.X i0)) +
          ∑ j : Fin m, v j.succ * toK (MvPolynomial.pderiv j (MvPolynomial.X i0)) :=
        hform (MvPolynomial.X i0)
      have hDx' : D xZ = v 0 * (2 * yZ) := by
        rw [deltaCoeff_C, WeierstrassCoordRing.delta_xGen] at hDx
        simp only [MvPolynomial.pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, add_zero,
          map_mul, map_ofNat] at hDx
        exact hDx
      have hDXi' : D (toK (MvPolynomial.X i0)) = v i0.succ := by
        rw [deltaCoeff_X, map_zero, mul_zero, zero_add] at hDXi
        rw [Finset.sum_eq_single i0] at hDXi
        · rw [MvPolynomial.pderiv_X, Pi.single_eq_same, map_one, mul_one] at hDXi
          exact hDXi
        · intro j _ hji; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hDx', hDXi', hv_eq]; ring
    have hyZ_ne : yZ ≠ 0 := by
      intro hy0
      have : WeierstrassCoordRing.yGen A B = 0 := htoK_E_inj (by simpa [htoK_E_apply, yZ] using hy0)
      have hq := congrArg WeierstrassCoordRing.q this
      simp [WeierstrassCoordRing.yGen] at hq
    have h2yZ_ne : 2 * yZ ≠ 0 := mul_ne_zero (by
      have : (2 : K_Z) = algebraMap ℂ K_Z (2 : ℂ) := by rw [map_ofNat]
      rw [this]; exact (_root_.map_ne_zero _).mpr (by norm_num)) hyZ_ne
    have hx_alg : xZ = algebraMap F_E K_Z (algebraMap (WeierstrassCoordRing ℂ A B) F_E
        (WeierstrassCoordRing.xGen A B)) := by
      change xZ = ιE (algebraMap (WeierstrassCoordRing ℂ A B) F_E (WeierstrassCoordRing.xGen A B))
      rw [IsFractionRing.lift_algebraMap htoK_E_inj]; rfl
    have hy_alg : yZ = algebraMap F_E K_Z (algebraMap (WeierstrassCoordRing ℂ A B) F_E
        (WeierstrassCoordRing.yGen A B)) := by
      change yZ = ιE (algebraMap (WeierstrassCoordRing ℂ A B) F_E (WeierstrassCoordRing.yGen A B))
      rw [IsFractionRing.lift_algebraMap htoK_E_inj]; rfl
    let S_aff : Finset K_Z := Finset.univ.image fun i : Fin m => toK (MvPolynomial.X i)
    have hS_aff_top : IntermediateField.adjoin F_E (S_aff : Set K_Z) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hzC : z ∈ IntermediateField.adjoin ℂ
          ((insert xZ (insert yZ S_aff) : Finset K_Z) : Set K_Z) := by
        rw [adjoin_gens_eq_top_KZ Z]; trivial
      have hle : IntermediateField.adjoin ℂ
          ((insert xZ (insert yZ S_aff) : Finset K_Z) : Set K_Z) ≤
          (IntermediateField.adjoin F_E (S_aff : Set K_Z)).restrictScalars ℂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hw
        rcases hw with rfl | rfl | hw'
        · rw [hx_alg]; exact (IntermediateField.adjoin F_E (S_aff : Set K_Z)).algebraMap_mem _
        · rw [hy_alg]; exact (IntermediateField.adjoin F_E (S_aff : Set K_Z)).algebraMap_mem _
        · exact IntermediateField.subset_adjoin F_E (S_aff : Set K_Z) hw'
      exact hle hzC
    have halg_Xi0 : IsAlgebraic F_E (toK (MvPolynomial.X i0)) := by
      refine isAlgebraic_of_forall_deriv_zero S_aff hS_aff_top fun D hDF => ?_
      have hDx0 : D xZ = 0 := by rw [hx_alg]; exact hDF _
      have hrel := hD_rel D
      rw [hDx0] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_left h2yZ_ne
    obtain ⟨D_ext, hD_ext⟩ := extendDerivFinGen (deltaFrac A B) S_aff hS_aff_top
    have hD_ext_x : D_ext xZ = 2 * yZ := by
      rw [hx_alg, hD_ext, deltaFrac_algebraMap, WeierstrassCoordRing.delta_xGen]
      change ιE (algebraMap _ F_E (2 * WeierstrassCoordRing.yGen A B)) = 2 * yZ
      rw [IsFractionRing.lift_algebraMap htoK_E_inj]
      change toK_E (2 * WeierstrassCoordRing.yGen A B) = 2 * yZ
      rw [map_mul, map_ofNat]; rfl
    have hD_ext_Xi0 : D_ext (toK (MvPolynomial.X i0)) = 1 := by
      have hrel := hD_rel D_ext
      rw [hD_ext_x] at hrel
      exact mul_left_cancel₀ h2yZ_ne (by linear_combination -hrel)
    let P_min : Polynomial F_E := minpoly F_E (toK (MvPolynomial.X i0))
    have hP_monic : P_min.Monic := minpoly.monic halg_Xi0.isIntegral
    have hP_eval : Polynomial.aeval (toK (MvPolynomial.X i0)) P_min = 0 :=
      minpoly.aeval F_E (toK (MvPolynomial.X i0))
    have hP_deg : 1 ≤ P_min.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos halg_Xi0.isIntegral)
    have hD_aeval : ∀ Q : Polynomial F_E,
        D_ext (Polynomial.aeval (toK (MvPolynomial.X i0)) Q) =
          Polynomial.aeval (toK (MvPolynomial.X i0)) (polyMapDeriv (deltaFrac A B) Q + Polynomial.derivative Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, hp, hq, polyMapDeriv_add, map_add]
        simp only [map_add]
        ring
      | monomial k c =>
        rw [Polynomial.aeval_monomial, D_ext.leibniz, hD_ext c, D_ext.leibniz_pow, hD_ext_Xi0,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, nsmul_eq_mul]
        have hpm : polyMapDeriv (deltaFrac A B) (Polynomial.monomial k c) =
            Polynomial.monomial k (deltaFrac A B c) := by
          ext n; rw [coeff_polyMapDeriv, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          split_ifs <;> simp
        rw [hpm, Polynomial.derivative_monomial, map_add, Polynomial.aeval_monomial,
          Polynomial.aeval_monomial, map_mul, map_natCast]
        have hring : ∀ (a b c1 d e : K_Z), a * (b * c1) + d * e = e * d + a * b * c1 := fun _ _ _ _ _ => by ring
        exact hring _ _ _ _ _
    have hQ0 : Polynomial.aeval (toK (MvPolynomial.X i0))
        (polyMapDeriv (deltaFrac A B) P_min + Polynomial.derivative P_min) = 0 := by
      rw [← hD_aeval P_min, hP_eval, map_zero]
    have hQ_deg : (polyMapDeriv (deltaFrac A B) P_min + Polynomial.derivative P_min).natDegree <
        P_min.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact natDegree_polyMapDeriv_lt_of_monic (deltaFrac A B) hP_monic hP_deg
      · exact Polynomial.natDegree_derivative_lt (by omega)
    have hQ_eq0 : polyMapDeriv (deltaFrac A B) P_min + Polynomial.derivative P_min = 0 := by
      by_contra hQne
      have hdvd : P_min ∣ (polyMapDeriv (deltaFrac A B) P_min + Polynomial.derivative P_min) :=
        minpoly.dvd F_E (toK (MvPolynomial.X i0)) hQ0
      have hle := Polynomial.natDegree_le_of_dvd hdvd hQne
      omega
    have hcoeff := congrArg (fun q : Polynomial F_E => q.coeff (P_min.natDegree - 1)) hQ_eq0
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_polyMapDeriv, Polynomial.coeff_derivative] at hcoeff
    have hidx : P_min.natDegree - 1 + 1 = P_min.natDegree := Nat.sub_add_cancel hP_deg
    rw [hidx, hP_monic.coeff_natDegree, one_mul] at hcoeff
    have hcast : ((P_min.natDegree - 1 : ℕ) : F_E) + 1 = (P_min.natDegree : F_E) := by
      rw [← Nat.cast_add_one, hidx]
    rw [hcast] at hcoeff
    have hd_ne : ((P_min.natDegree : ℕ) : F_E) ≠ 0 := by
      have hchar0 : CharZero F_E := charZero_of_injective_algebraMap (algebraMap ℂ F_E).injective
      exact Nat.cast_ne_zero.mpr (by omega)
    let dC : ℂ := (P_min.natDegree : ℂ)
    have hd_alg : ((P_min.natDegree : ℕ) : F_E) = algebraMap ℂ F_E dC := by simp [dC]
    let u : F_E := (-dC⁻¹) • P_min.coeff (P_min.natDegree - 1)
    have hu : deltaFrac A B u = 1 := by
      change deltaFrac A B ((-dC⁻¹) • P_min.coeff (P_min.natDegree - 1)) = 1
      rw [(deltaFrac A B).map_smul, Algebra.smul_def, map_neg, map_inv₀]
      have hdel_eq : deltaFrac A B (P_min.coeff (P_min.natDegree - 1)) = -(algebraMap ℂ F_E dC) := by
        rw [← hd_alg]; exact eq_neg_of_add_eq_zero_left hcoeff
      rw [hdel_eq, neg_mul_neg, inv_mul_cancel₀ (hd_alg ▸ hd_ne)]
    exact deltaFrac_eq_one_impossible Γ hnonconst ⟨u, hu⟩

end DerivationExtension

/-! ### Section 2: Thresholded Derivative Chain & Backwards Minimal-Prime Persistence -/

section ThresholdedDerivativeChain

variable {A B : ℂ} {m : ℕ}

lemma frameD_add (a : Fin (m + 1)) (f g : EllipticAffineRing ℂ A B m) :
    frameD a (f + g) = frameD a f + frameD a g := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameD frameD0
    simp only [Fin.cases_zero, deltaCoeff_add, map_add, Finset.sum_add_distrib]
    ring
  · simp [frameD, frameDPos]

lemma frameD_zero (a : Fin (m + 1)) :
    frameD a (0 : EllipticAffineRing ℂ A B m) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameD frameD0
    have h0 : deltaCoeff (0 : EllipticAffineRing ℂ A B m) = 0 := by
      have h := deltaCoeff_add (A := A) (B := B) (m := m) 0 0
      have h2 := congrArg (fun x => x - deltaCoeff (0 : EllipticAffineRing ℂ A B m)) h
      simpa using h2.symm
    simp [h0]
  · simp [frameD, frameDPos]

lemma frameD_mul (a : Fin (m + 1)) (f g : EllipticAffineRing ℂ A B m) :
    frameD a (f * g) = f * frameD a g + g * frameD a f := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameD frameD0
    simp only [Fin.cases_zero, deltaCoeff_mul, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    have h1 : ∑ i : Fin m, f * (MvPolynomial.pderiv i) g = f * ∑ i : Fin m, (MvPolynomial.pderiv i) g :=
      (Finset.mul_sum _ _ _).symm
    have h2 : ∑ i : Fin m, g * (MvPolynomial.pderiv i) f = g * ∑ i : Fin m, (MvPolynomial.pderiv i) f :=
      (Finset.mul_sum _ _ _).symm
    rw [h1, h2]; ring
  · simp only [frameD, frameDPos, Fin.cases_succ, Derivation.leibniz, smul_eq_mul]

lemma frameD_smul_C (a : Fin (m + 1)) (c : ℂ) (f : EllipticAffineRing ℂ A B m) :
    frameD a (c • f) = c • frameD a f := by
  have h1 : c • f = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) * f := by
    rw [Algebra.smul_def]; rfl
  have h2 : c • frameD a f = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) * frameD a f := by
    rw [Algebra.smul_def]; rfl
  rw [h1, h2, frameD_mul]
  have h0 : frameD a (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 := by
    refine Fin.cases ?_ (fun i => ?_) a
    · unfold frameD frameD0
      simp [deltaCoeff_C, WeierstrassCoordRing.delta_ofBase]
    · simp [frameD, frameDPos]
  rw [h0, mul_zero, add_zero]

lemma pderivIter_add_fun (α : Fin m → ℕ) (f g : EllipticAffineRing ℂ A B m) :
    pderivIter α (f + g) = pderivIter α f + pderivIter α g := by
  unfold pderivIter
  suffices h : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[α i] acc) (f + g) =
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[α i] acc) f +
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[α i] acc) g from h _
  intro l
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldr_cons, ih]
    generalize t.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) f = x
    generalize t.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) g = y
    induction α i with
    | zero => rfl
    | succ k ihk => simp only [Function.iterate_succ_apply', ihk, map_add]

lemma frameIter_add_fun (γ : Fin (m + 1) → ℕ) (f g : EllipticAffineRing ℂ A B m) :
    frameIter γ (f + g) = frameIter γ f + frameIter γ g := by
  unfold frameIter
  rw [pderivIter_add_fun]
  generalize pderivIter (fun i => γ i.succ) f = x
  generalize pderivIter (fun i => γ i.succ) g = y
  induction γ 0 with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact frameD_add 0 _ _

lemma frameIter_zero_idx (f : EllipticAffineRing ℂ A B m) :
    frameIter (0 : Fin (m + 1) → ℕ) f = f := by
  unfold frameIter pderivIter
  simp only [Pi.zero_apply, Function.iterate_zero, id_eq]
  have hfold : ∀ l : List (Fin m), l.foldr (fun _ acc => acc) f = f := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  exact hfold (List.finRange m)

lemma frameIter_zero_fun (γ : Fin (m + 1) → ℕ) :
    frameIter γ (0 : EllipticAffineRing ℂ A B m) = 0 := by
  unfold frameIter pderivIter
  have hfold : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[γ i.succ] acc) (0 : EllipticAffineRing ℂ A B m) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldr_cons, ih]
      induction γ i.succ with
      | zero => rfl
      | succ k ihk => simp [Function.iterate_succ_apply', ihk]
  rw [hfold]
  induction γ 0 with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact frameD_zero 0

lemma frameIter_smul_C (γ : Fin (m + 1) → ℕ) (c : ℂ) (f : EllipticAffineRing ℂ A B m) :
    frameIter γ (c • f) = c • frameIter γ f := by
  unfold frameIter pderivIter
  have hfold : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[γ i.succ] acc) (c • f) =
      c • l.foldr (fun i acc => (MvPolynomial.pderiv i)^[γ i.succ] acc) f := by
    intro l
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldr_cons, ih]
      generalize t.foldr (fun j acc => (MvPolynomial.pderiv j)^[γ j.succ] acc) f = x
      induction γ i.succ with
      | zero => rfl
      | succ k ihk =>
        simp only [Function.iterate_succ_apply', ihk]
        exact frameD_smul_C i.succ c _
  rw [hfold]
  generalize (List.finRange m).foldr (fun i acc => (MvPolynomial.pderiv i)^[γ i.succ] acc) f = x
  induction γ 0 with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact frameD_smul_C 0 c _

lemma frameD_iterate_comm (a b : Fin (m + 1)) (k : ℕ) (f : EllipticAffineRing ℂ A B m) :
    frameD a ((frameD b)^[k] f) = (frameD b)^[k] (frameD a f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [frameD_comm a b, ih]

lemma frameD_frameIter_eq (a : Fin (m + 1)) (γ : Fin (m + 1) → ℕ)
    (f : EllipticAffineRing ℂ A B m) :
    frameD a (frameIter γ f) = frameIter (γ + Pi.single a 1) f := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameIter
    have h0 : (γ + (Pi.single (0 : Fin (m + 1)) 1 : Fin (m + 1) → ℕ)) 0 = γ 0 + 1 := by simp
    have hsucc : (fun j : Fin m => (γ + (Pi.single (0 : Fin (m + 1)) 1 : Fin (m + 1) → ℕ)) j.succ) =
        fun j : Fin m => γ j.succ := by
      ext j; simp
    rw [h0, hsucc, Function.iterate_succ_apply']
    rfl
  · unfold frameIter
    have h0 : (γ + (Pi.single i.succ 1 : Fin (m + 1) → ℕ)) 0 = γ 0 := by simp
    rw [h0]
    have hcomm : frameD i.succ ((frameD0^[γ 0]) (pderivIter (fun j => γ j.succ) f)) =
        (frameD0^[γ 0]) (frameD i.succ (pderivIter (fun j => γ j.succ) f)) :=
      frameD_iterate_comm i.succ 0 (γ 0) _
    rw [hcomm]
    refine congrArg (frameD0^[γ 0]) ?_
    -- Show `pderiv i (pderivIter α f) = pderivIter (α + Pi.single i 1) f`.
    unfold pderivIter
    have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
    have hmem : i ∈ List.finRange m := List.mem_finRange i
    suffices h : ∀ (l : List (Fin m)), l.Nodup →
        ∀ (α : Fin m → ℕ),
          (if i ∈ l then MvPolynomial.pderiv i (l.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) f)
           else l.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) f) =
          l.foldr (fun j acc => (MvPolynomial.pderiv j)^[(α + (Pi.single i 1 : Fin m → ℕ)) j] acc) f by
      have h1 := h (List.finRange m) hnodup (fun j => γ j.succ)
      rw [ite_eq_left_iff.mpr (fun hn => absurd hmem hn)] at h1
      have hfn : (fun j : Fin m => (γ + (Pi.single i.succ 1 : Fin (m + 1) → ℕ)) j.succ) =
          (fun j : Fin m => γ j.succ) + (Pi.single i 1 : Fin m → ℕ) := by
        ext j
        simp only [Pi.add_apply, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
          simp [hji, hne]
      have harg : ∀ j : Fin m, (γ + (Pi.single i.succ 1 : Fin (m + 1) → ℕ)) j.succ =
          ((fun k : Fin m => γ k.succ) + (Pi.single i 1 : Fin m → ℕ)) j := fun j => congrFun hfn j
      simp_rw [harg]
      exact h1
    intro l
    induction l with
    | nil => intro _ α; simp
    | cons a t ih =>
      intro hnd α
      rw [List.nodup_cons] at hnd
      by_cases hia : i = a
      · subst hia
        have hnot : i ∉ t := hnd.1
        have iht := ih hnd.2 α
        rw [ite_eq_right_iff.mpr (fun hm => absurd hm hnot)] at iht
        simp only [List.mem_cons, true_or, ↓reduceIte, List.foldr_cons, Pi.add_apply,
          Pi.single_eq_same, Function.iterate_succ_apply', iht]
      · have heq_a : (α + (Pi.single i 1 : Fin m → ℕ)) a = α a := by simp [Pi.single_eq_of_ne (Ne.symm hia)]
        by_cases hit : i ∈ t
        · have iht := ih hnd.2 α
          rw [ite_eq_left_iff.mpr (fun hn => absurd hit hn)] at iht
          simp only [List.mem_cons, hia, false_or, hit, ↓reduceIte, List.foldr_cons, heq_a]
          rw [← iht]
          exact frameD_iterate_comm i.succ a.succ (α a) _
        · have iht := ih hnd.2 α
          rw [ite_eq_right_iff.mpr (fun hm => absurd hm hit)] at iht
          simp only [List.mem_cons, hia, hit, or_self, ↓reduceIte, List.foldr_cons, heq_a, iht]

lemma frameIter_comp (β γ : Fin (m + 1) → ℕ) (f : EllipticAffineRing ℂ A B m) :
    frameIter β (frameIter γ f) = frameIter (β + γ) f := by
  suffices h : ∀ n : ℕ, ∀ β γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), β a) = n →
      frameIter β (frameIter γ f) = frameIter (β + γ) f from h _ β γ rfl
  intro n
  induction n with
  | zero =>
    intro β γ h0
    have hβ0 : β = 0 := by
      ext a
      have ha : β a ≤ ∑ b : Fin (m + 1), β b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      simp only [Pi.zero_apply]; omega
    subst hβ0
    rw [frameIter_zero_idx, zero_add]
  | succ n ih =>
    intro β γ hsum
    have hex : ∃ a : Fin (m + 1), 1 ≤ β a := by
      by_contra hall
      push Not at hall
      have : ∑ a : Fin (m + 1), β a = 0 := Finset.sum_eq_zero fun a _ => by have := hall a; omega
      omega
    obtain ⟨a, ha⟩ := hex
    let β' : Fin (m + 1) → ℕ := fun b => if b = a then β a - 1 else β b
    have hβ_eq : β = β' + Pi.single a 1 := by
      ext b
      by_cases hba : b = a
      · subst hba; simp only [β', ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
      · simp [β', hba]
    have hsum' : ∑ b : Fin (m + 1), β' b = n := by
      have h1 : ∑ b : Fin (m + 1), β b = (∑ b : Fin (m + 1), β' b) + 1 := by
        rw [hβ_eq]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      omega
    rw [hβ_eq, ← frameD_frameIter_eq, ih β' γ hsum', frameD_frameIter_eq]
    congr 1
    ext b; simp only [Pi.add_apply]; ring

lemma jetCost_add (v : Fin (m + 1) → ℝ) (β γ : Fin (m + 1) → ℕ) :
    jetCost v (β + γ) = jetCost v β + jetCost v γ := by
  unfold jetCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Nat.cast_add]; ring

/-- **Ideal stability under bounded `frameIter`:** if every `frameIter β' f` with `jetCost v β' ≤ M`
lies in an ideal `J`, then the same holds for `a * f` for any `a : R`. -/
lemma frameIter_mul_mem_of_le {v : Fin (m + 1) → ℝ} (hv : ∀ a, 0 ≤ v a)
    {J : Ideal (EllipticAffineRing ℂ A B m)} :
    ∀ n : ℕ, ∀ (a f : EllipticAffineRing ℂ A B m) (β : Fin (m + 1) → ℕ) (M : ℝ),
      (∑ b : Fin (m + 1), β b) = n →
      jetCost v β ≤ M →
      (∀ γ : Fin (m + 1) → ℕ, jetCost v γ ≤ M → frameIter γ f ∈ J) →
      frameIter β (a * f) ∈ J := by
  intro n
  induction n with
  | zero =>
    intro a f β M h0 hβ hf
    have hβ0 : β = 0 := by
      ext b
      have hb : β b ≤ ∑ c : Fin (m + 1), β c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      simp only [Pi.zero_apply]; omega
    subst hβ0
    rw [frameIter_zero_idx]
    have hf0 : f ∈ J := by
      have := hf 0 (by simpa [jetCost] using hβ)
      rwa [frameIter_zero_idx] at this
    exact J.mul_mem_left a hf0
  | succ n ih =>
    intro a f β M hsum hβ hf
    have hex : ∃ b : Fin (m + 1), 1 ≤ β b := by
      by_contra hall
      push Not at hall
      have : ∑ b : Fin (m + 1), β b = 0 := Finset.sum_eq_zero fun b _ => by have := hall b; omega
      omega
    obtain ⟨b, hb⟩ := hex
    let β' : Fin (m + 1) → ℕ := fun c => if c = b then β b - 1 else β c
    have hβ_eq : β = β' + Pi.single b 1 := by
      ext c
      by_cases hcb : c = b
      · subst hcb; simp only [β', ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
      · simp [β', hcb]
    have hsum' : ∑ c : Fin (m + 1), β' c = n := by
      have h1 : ∑ c : Fin (m + 1), β c = (∑ c : Fin (m + 1), β' c) + 1 := by
        rw [hβ_eq]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
        · intro h; exact absurd (Finset.mem_univ b) h
      omega
    have hcost_single : jetCost v (Pi.single b 1) = v b := by
      unfold jetCost
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hcost_β' : jetCost v β' ≤ M - v b := by
      rw [hβ_eq, jetCost_add, hcost_single] at hβ; linarith
    -- Write `frameIter β (a * f) = frameIter β' (frameD b (a * f))` using commutativity!
    have hstep : frameIter β (a * f) = frameIter β' (frameD b (a * f)) := by
      rw [hβ_eq, ← frameIter_comp]
      have h1 : frameIter (Pi.single b 1) (a * f) = frameD b (a * f) := by
        have := frameD_frameIter_eq b 0 (a * f)
        rw [frameIter_zero_idx, zero_add] at this
        exact this.symm
      rw [h1]
    rw [hstep, frameD_mul, frameIter_add_fun]
    refine J.add_mem ?_ ?_
    · -- `frameIter β' (a * frameD b f) ∈ J`: apply IH with `M' = M - v b` and `f' = frameD b f`!
      refine ih a (frameD b f) β' (M - v b) hsum' hcost_β' (fun γ hγ => ?_)
      have h1 : frameIter γ (frameD b f) = frameIter (γ + Pi.single b 1) f := by
        have h2 := frameD_frameIter_eq b 0 f
        rw [frameIter_zero_idx, zero_add] at h2
        rw [h2, frameIter_comp]
      rw [h1]
      apply hf
      rw [jetCost_add, hcost_single]; linarith
    · -- `frameIter β' (f * frameD b a) = frameIter β' (frameD b a * f) ∈ J`: apply IH with `M' = M`!
      rw [mul_comm]
      have hcost_β'_M : jetCost v β' ≤ M := by linarith [hv b]
      exact ih (frameD b a) f β' M hsum' hcost_β'_M hf

/-- The thresholded derivative ideal `I_M = span {frameIter γ F_N | jetCost vFull γ ≤ M}`. -/
def thresholdIdeal (F_N : EllipticAffineRing ℂ A B m) (vFull : Fin (m + 1) → ℝ) (M : ℝ) :
    Ideal (EllipticAffineRing ℂ A B m) :=
  Ideal.span {f | ∃ γ : Fin (m + 1) → ℕ, jetCost vFull γ ≤ M ∧ f = frameIter γ F_N}

lemma thresholdIdeal_mono (F_N : EllipticAffineRing ℂ A B m) (vFull : Fin (m + 1) → ℝ)
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    thresholdIdeal F_N vFull M₁ ≤ thresholdIdeal F_N vFull M₂ := by
  refine Ideal.span_mono ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, hγ.trans hM, rfl⟩

lemma frameIter_mem_thresholdIdeal_add (F_N : EllipticAffineRing ℂ A B m)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 ≤ vFull a) {M₁ M₂ : ℝ}
    {f : EllipticAffineRing ℂ A B m} (hf : f ∈ thresholdIdeal F_N vFull M₁)
    {β : Fin (m + 1) → ℕ} (hβ : jetCost vFull β ≤ M₂) :
    frameIter β f ∈ thresholdIdeal F_N vFull (M₁ + M₂) := by
  refine Submodule.span_induction (p := fun f _ => ∀ β, jetCost vFull β ≤ M₂ → frameIter β f ∈ thresholdIdeal F_N vFull (M₁ + M₂)) ?_ ?_ ?_ ?_ hf β hβ
  · rintro _ ⟨γ, hγ, rfl⟩ β hβ
    rw [frameIter_comp]
    refine Ideal.subset_span ⟨β + γ, ?_, rfl⟩
    rw [jetCost_add]; linarith
  · intro β _; rw [frameIter_zero_fun]; exact (thresholdIdeal F_N vFull (M₁ + M₂)).zero_mem
  · intro x y _ _ hx hy β hβ
    rw [frameIter_add_fun]
    exact (thresholdIdeal F_N vFull (M₁ + M₂)).add_mem (hx β hβ) (hy β hβ)
  · intro a x _ hx β hβ
    rw [smul_eq_mul]
    exact frameIter_mul_mem_of_le hv _ a x β M₂ rfl hβ (fun γ hγ => hx γ hγ)

/-- **Backwards Minimal-Prime Persistence on the Thresholded Derivative Chain:**
Given `F_N ≠ 0` with `InPolarSectionSpace w₀ w N F_N` and `frameIter γ F_N ∈ Γ.p` for all
`jetCost vFull γ ≤ τ * N`, sets `δ := τ / (m + 2)` and extracts `r ≤ m` and a prime `Z` with:
- `Z ∈ (thresholdIdeal F_N vFull (r * δ * N)).minimalPrimes`,
- `thresholdIdeal F_N vFull ((r + 1) * δ * N) ≤ Z ≤ Γ.p`,
- `F_N ∈ Z`, `1 ≤ Z.height.toNat ≤ m`,
- every `f ∈ thresholdIdeal F_N vFull (r * δ * N)` satisfies `∀ β, jetCost vFull β ≤ δ * N → frameIter β f ∈ Z`. -/
theorem exists_persistent_threshold_prime
    (Γ : ConcreteCurveModel A B m)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 ≤ vFull a)
    {τ N : ℝ} (hτ : 0 < τ) (hN : 0 < N)
    {F_N : EllipticAffineRing ℂ A B m} (hF_ne : F_N ≠ 0)
    (hderiv_van : ∀ γ : Fin (m + 1) → ℕ, jetCost vFull γ ≤ τ * N → frameIter γ F_N ∈ Γ.p) :
    let δ : ℝ := τ / ((m + 2 : ℕ) : ℝ)
    ∃ (r : ℕ) (Z : Ideal (EllipticAffineRing ℂ A B m)),
      r ≤ m ∧
      Z ∈ (thresholdIdeal F_N vFull ((r : ℝ) * δ * N)).minimalPrimes ∧
      thresholdIdeal F_N vFull (((r + 1 : ℕ) : ℝ) * δ * N) ≤ Z ∧
      Z ≤ Γ.p ∧ F_N ∈ Z ∧
      1 ≤ Z.height.toNat ∧ Z.height.toNat ≤ m ∧
      (∀ f ∈ thresholdIdeal F_N vFull ((r : ℝ) * δ * N),
        ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ δ * N → frameIter β f ∈ Z) := by
  intro δ
  have hδ_pos : 0 < δ := div_pos hτ (by positivity)
  let I : ℕ → Ideal (EllipticAffineRing ℂ A B m) := fun r =>
    thresholdIdeal F_N vFull ((r : ℝ) * δ * N)
  have hI_mono : ∀ {a b : ℕ}, a ≤ b → I a ≤ I b := fun {a b} hab =>
    thresholdIdeal_mono F_N vFull (by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      nlinarith [mul_pos hδ_pos hN])
  have hI_le_p : ∀ r ≤ m + 2, I r ≤ Γ.p := by
    intro r hr
    simp only [I, thresholdIdeal]
    rw [Ideal.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    apply hderiv_van γ
    refine hγ.trans ?_
    have hr' : (r : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hr
    have hmul : (r : ℝ) * δ ≤ τ := by
      simp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))]
      nlinarith
    nlinarith
  have hF_in_I0 : F_N ∈ I 0 := by
    refine Ideal.subset_span ⟨0, ?_, (frameIter_zero_idx F_N).symm⟩
    simp [jetCost]
  -- Build a backwards chain of minimal primes `Z_0 ≤ Z_1 ≤ ... ≤ Z_{m+1} ≤ Γ.p`.
  have hchain : ∀ k : ℕ, k ≤ m + 1 →
      ∃ Zs : Fin (k + 1) → Ideal (EllipticAffineRing ℂ A B m),
        (∀ j : Fin (k + 1), Zs j ∈ (I j.val).minimalPrimes) ∧
        (∀ j : Fin k, Zs j.castSucc ≤ Zs j.succ) ∧
        Zs ⟨k, Nat.lt_succ_self k⟩ ≤ Γ.p := by
    -- Build backwards from `k` down to `0` by inducting on `d = k - j`!
    intro k hk
    have hback : ∀ d : ℕ, d ≤ k →
        ∃ W : Fin (d + 1) → Ideal (EllipticAffineRing ℂ A B m),
          (∀ j : Fin (d + 1), W j ∈ (I (k - d + j.val)).minimalPrimes) ∧
          (∀ j : Fin d, W j.castSucc ≤ W j.succ) ∧
          W ⟨d, Nat.lt_succ_self d⟩ ≤ Γ.p := by
      intro d
      induction d with
      | zero =>
        intro _
        obtain ⟨Zk, hZk_min, hZk_le⟩ :=
          @Ideal.exists_minimalPrimes_le _ _ (I k) Γ.p Γ.hp_prime (hI_le_p k (by omega))
        refine ⟨fun _ => Zk, fun j => by simpa [Fin.eq_zero j] using hZk_min,
          fun j => Fin.elim0 j, hZk_le⟩
      | succ d ih =>
        intro hdk
        obtain ⟨W, hW_min, hW_le, hW_top⟩ := ih (by omega)
        have hW0_prime : (W 0).IsPrime := (hW_min 0).1.1
        have hI_le_W0 : I (k - (d + 1)) ≤ W 0 :=
          (hI_mono (by omega : k - (d + 1) ≤ k - d + 0)).trans (hW_min 0).1.2
        obtain ⟨Z_prev, hZp_min, hZp_le⟩ :=
          @Ideal.exists_minimalPrimes_le _ _ (I (k - (d + 1))) (W 0) hW0_prime hI_le_W0
        let W' : Fin (d + 2) → Ideal (EllipticAffineRing ℂ A B m) := Fin.cons Z_prev W
        refine ⟨W', ?_, ?_, hW_top⟩
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simpa [W'] using hZp_min
          · have hidx : k - (d + 1) + j'.succ.val = k - d + j'.val := by simp; omega
            rw [hidx]; exact hW_min j'
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simpa [W'] using hZp_le
          · exact hW_le j'
    obtain ⟨W, hW_min, hW_le, hW_top⟩ := hback k le_rfl
    refine ⟨W, fun j => by simpa using hW_min j, hW_le, hW_top⟩
  obtain ⟨Zs, hZs_min, hZs_le, hZs_top⟩ := hchain (m + 1) le_rfl
  have hZs_le_p : ∀ j : Fin (m + 2), Zs j ≤ Γ.p := by
    have hstep : ∀ d : ℕ, ∀ j : Fin (m + 2), m + 1 - j.val ≤ d → Zs j ≤ Γ.p := by
      intro d; induction d with
      | zero =>
        intro j hj
        have hj_le := j.isLt; have : j = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact hZs_top
      | succ d ih =>
        intro j hj
        by_cases htop : j.val = m + 1
        · have : j = ⟨m + 1, by omega⟩ := Fin.ext htop
          rw [this]; exact hZs_top
        · let j' : Fin (m + 1) := ⟨j.val, by omega⟩
          have h1 : Zs j ≤ Zs j'.succ := hZs_le j'
          exact h1.trans (ih j'.succ (by simp [j']; omega))
    intro j; exact hstep (m + 1 - j.val) j le_rfl
  have hZs_ht : ∀ j : Fin (m + 2), 1 ≤ (Zs j).height.toNat ∧ (Zs j).height.toNat ≤ m := by
    intro j
    have _ : (Zs j).IsPrime := (hZs_min j).1.1
    have hF_j : F_N ∈ Zs j := (hZs_min j).1.2 (hI_mono (Nat.zero_le _) hF_in_I0)
    have hne : Zs j ≠ ⊥ := fun h => hF_ne (Ideal.mem_bot.mp (h ▸ hF_j))
    have hle : (Zs j).height ≤ (m : ℕ∞) := (Ideal.height_mono (hZs_le_p j)).trans (curvePrime_height_le Γ)
    have hnt : (Zs j).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
    have hpos : 1 ≤ (Zs j).height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
      simpa using this
    cases h : (Zs j).height with
    | top => exact absurd h hnt
    | coe k =>
      rw [h] at hpos hle
      simp only [ENat.toNat_natCast]
      exact ⟨by exact_mod_cast hpos, by exact_mod_cast hle⟩
  -- Pigeonhole on `(Zs j).height.toNat ∈ [1, m]` for `j : Fin (m + 2)`!
  have hmaps : Set.MapsTo (fun j : Fin (m + 2) => (Zs j).height.toNat)
      (Finset.univ : Finset (Fin (m + 2))) (Finset.Icc 1 m) :=
    fun j _ => Finset.mem_Icc.mpr (hZs_ht j)
  have hcard : (Finset.Icc 1 m).card < (Finset.univ : Finset (Fin (m + 2))).card := by
    simp only [Nat.card_Icc, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, _, b, _, hab, heq_ht⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hmono_Zs : ∀ x y : Fin (m + 2), x ≤ y → Zs x ≤ Zs y := by
    intro x y hxy
    suffices ∀ d : ℕ, ∀ x y : Fin (m + 2), y.val = x.val + d → Zs x ≤ Zs y from
      this (y.val - x.val) x y (by omega)
    intro d; induction d with
    | zero => intro x y h; rw [Fin.ext (by omega : x.val = y.val)]
    | succ d ih =>
      intro x y h
      let j : Fin (m + 1) := ⟨x.val + d, by omega⟩
      have hj : y = j.succ := Fin.ext (by simp [j]; omega)
      rw [hj]
      exact (ih x j.castSucc (by simp [j])).trans (hZs_le j)
  have hmono_ht : ∀ x y : Fin (m + 2), x ≤ y → (Zs x).height.toNat ≤ (Zs y).height.toNat := by
    intro x y hxy
    have hle := Ideal.height_mono (hmono_Zs x y hxy)
    have hntx : (Zs x).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZs_le_p x)).trans (curvePrime_height_le Γ))
    have hnty : (Zs y).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZs_le_p y)).trans (curvePrime_height_le Γ))
    rw [← ENat.natCast_toNat hntx, ← ENat.natCast_toNat hnty] at hle
    exact_mod_cast hle
  have hex_r : ∃ r : Fin (m + 1), (Zs r.castSucc).height.toNat = (Zs r.succ).height.toNat := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · let r : Fin (m + 1) := ⟨a.val, by omega⟩
      refine ⟨r, le_antisymm (hmono_ht _ _ (Fin.le_iff_val_le_val.mpr (by simp [r]))) ?_⟩
      have h1 : (Zs r.succ).height.toNat ≤ (Zs b).height.toNat := hmono_ht _ _ (by change a.val + 1 ≤ b.val; omega)
      have h2 : r.castSucc = a := Fin.ext rfl
      rw [h2, heq_ht]; exact h1
    · let r : Fin (m + 1) := ⟨b.val, by omega⟩
      refine ⟨r, le_antisymm (hmono_ht _ _ (Fin.le_iff_val_le_val.mpr (by simp [r]))) ?_⟩
      have h1 : (Zs r.succ).height.toNat ≤ (Zs a).height.toNat := hmono_ht _ _ (by change b.val + 1 ≤ a.val; omega)
      have h2 : r.castSucc = b := Fin.ext rfl
      rw [h2, ← heq_ht]; exact h1
  obtain ⟨r, hr_eq⟩ := hex_r
  have hZ_eq : Zs r.castSucc = Zs r.succ := by
    by_contra hne
    have hlt : Zs r.castSucc < Zs r.succ := lt_of_le_of_ne (hZs_le r) hne
    have _ : (Zs r.castSucc).IsPrime := (hZs_min r.castSucc).1.1
    have _ : (Zs r.succ).IsPrime := (hZs_min r.succ).1.1
    have hnt1 : (Zs r.castSucc).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZs_le_p r.castSucc)).trans (curvePrime_height_le Γ))
    have hnt2 : (Zs r.succ).height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZs_le_p r.succ)).trans (curvePrime_height_le Γ))
    have _ : (Zs r.succ).FiniteHeight := ⟨Or.inr hnt2⟩
    have hht_lt : (Zs r.castSucc).height < (Zs r.succ).height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rw [← ENat.natCast_toNat hnt1, ← ENat.natCast_toNat hnt2, hr_eq] at hht_lt
    exact lt_irrefl _ hht_lt
  refine ⟨r.val, Zs r.castSucc, by omega, hZs_min r.castSucc, ?_, hZs_le_p r.castSucc,
    (hZs_min r.castSucc).1.2 (hI_mono (Nat.zero_le _) hF_in_I0),
    (hZs_ht r.castSucc).1, (hZs_ht r.castSucc).2, ?_⟩
  · rw [hZ_eq]
    exact (hZs_min r.succ).1.2
  · intro f hf β hβ
    have hmem := frameIter_mem_thresholdIdeal_add F_N hv hf hβ
    have hidx : (r.val : ℝ) * δ * N + δ * N = ((r.val + 1 : ℕ) : ℝ) * δ * N := by push_cast; ring
    rw [hidx] at hmem
    rw [hZ_eq]
    exact (hZs_min r.succ).1.2 hmem

end ThresholdedDerivativeChain

/-! ### Section 3: Formal Frame Taylor Map `Φ_B : R_Z → MvPowerSeries (Fin k) K_Z` & Multiplicity Lower Bound -/

section FormalFrameTaylorMap

variable {A B : ℂ} {m k : ℕ}

/-- Embed a `Fin k →₀ ℕ` multi-index into `Fin (m + 1) → ℕ` along `eB : Fin k ≃ B_set`. -/
def embedB {B_set : Finset (Fin (m + 1))} (eB : Fin k ≃ B_set) (α : Fin k →₀ ℕ) :
    Fin (m + 1) → ℕ := fun a =>
  if h : a ∈ B_set then α (eB.symm ⟨a, h⟩) else 0

lemma embedB_zero {B_set : Finset (Fin (m + 1))} (eB : Fin k ≃ B_set) :
    embedB eB 0 = 0 := by
  ext a; unfold embedB; split_ifs <;> rfl

lemma embedB_add {B_set : Finset (Fin (m + 1))} (eB : Fin k ≃ B_set) (α β : Fin k →₀ ℕ) :
    embedB eB (α + β) = embedB eB α + embedB eB β := by
  ext a; simp only [embedB, Pi.add_apply, Finsupp.coe_add]; split_ifs <;> simp

lemma embedB_single {B_set : Finset (Fin (m + 1))} (eB : Fin k ≃ B_set) (j : Fin k) (n : ℕ) :
    embedB eB (Finsupp.single j n) = Pi.single (eB j).1 n := by
  ext a
  unfold embedB
  by_cases ha : a ∈ B_set
  · simp only [ha, ↓reduceDIte]
    by_cases heq : a = (eB j).1
    · subst heq
      have hsymm : eB.symm ⟨(eB j).1, ha⟩ = j := by
        apply eB.injective; apply Subtype.ext; simp
      rw [hsymm, Finsupp.single_eq_same, Pi.single_eq_same]
    · have hne : eB.symm ⟨a, ha⟩ ≠ j := fun h => heq (by
        have := congrArg (fun x => (eB x).1) h
        simpa using this)
      rw [Finsupp.single_eq_of_ne hne, Pi.single_eq_of_ne heq]
  · simp only [ha, ↓reduceDIte]
    have hne : a ≠ (eB j).1 := fun h => ha (h ▸ (eB j).2)
    rw [Pi.single_eq_of_ne hne]

lemma jetCost_embedB {k' : ℕ} {B_set : Finset (Fin (m + 1))} (eB : Fin (k' + 1) ≃ B_set)
    (vFull : Fin (m + 1) → ℝ) (α : Fin (k' + 1) →₀ ℕ) :
    jetCost vFull (embedB eB α) = vWeight (fun j => vFull (eB j).1) α := by
  unfold jetCost vWeight
  calc ∑ a : Fin (m + 1), vFull a * (embedB eB α a : ℝ)
      = ∑ a ∈ B_set, vFull a * (embedB eB α a : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B_set) fun a _ ha => ?_
        simp [embedB, ha]
    _ = ∑ b : B_set, vFull b.1 * (embedB eB α b.1 : ℝ) := (Finset.sum_coe_sort B_set _).symm
    _ = ∑ j : Fin (k' + 1), vFull (eB j).1 * (embedB eB α (eB j).1 : ℝ) :=
        (Fintype.sum_equiv eB _ _ (fun _ => rfl)).symm
    _ = ∑ j : Fin (k' + 1), vFull (eB j).1 * (α j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [embedB, (eB j).2]

/-- Product of factorials `∏ j, (α j)!`. -/
def factProd (α : Fin k →₀ ℕ) : ℕ := ∏ j : Fin k, (α j).factorial

lemma factProd_pos (α : Fin k →₀ ℕ) : 0 < factProd α :=
  Finset.prod_pos fun j _ => Nat.factorial_pos (α j)

lemma factProd_zero : factProd (0 : Fin k →₀ ℕ) = 1 := by simp [factProd]

lemma factProd_single_one (j : Fin k) : factProd (Finsupp.single j 1) = 1 := by
  unfold factProd
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [Finsupp.single_eq_of_ne hij]; simp

lemma factProd_add_single (α : Fin k →₀ ℕ) (j : Fin k) :
    factProd (α + Finsupp.single j 1) = (α j + 1) * factProd α := by
  unfold factProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hj : ((α + (Finsupp.single j 1 : Fin k →₀ ℕ)) j).factorial = (α j + 1) * (α j).factorial := by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  rw [hj, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [Finsupp.single_eq_of_ne hij]

lemma frameD_one (a : Fin (m + 1)) : frameD a (1 : EllipticAffineRing ℂ A B m) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameD frameD0
    have h1 : deltaCoeff (1 : EllipticAffineRing ℂ A B m) = 0 := by
      change deltaCoeff (MvPolynomial.C (1 : WeierstrassCoordRing ℂ A B)) = 0
      rw [deltaCoeff_C, WeierstrassCoordRing.delta_one, map_zero]
    simp [h1]
  · simp [frameD, frameDPos]

lemma frameIter_one_eq_zero {γ : Fin (m + 1) → ℕ} (hγ : γ ≠ 0) :
    frameIter γ (1 : EllipticAffineRing ℂ A B m) = 0 := by
  have hex : ∃ a : Fin (m + 1), 1 ≤ γ a := by
    by_contra hall; push Not at hall
    apply hγ; ext a; have := hall a; simp only [Pi.zero_apply]; omega
  obtain ⟨a, ha⟩ := hex
  let γ' : Fin (m + 1) → ℕ := fun b => if b = a then γ a - 1 else γ b
  have hγ_eq : γ = γ' + Pi.single a 1 := by
    ext b
    by_cases hba : b = a
    · subst hba; simp only [γ', ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
    · simp [γ', hba]
  rw [hγ_eq, ← frameIter_comp]
  have h1 := frameD_frameIter_eq a 0 (1 : EllipticAffineRing ℂ A B m)
  rw [frameIter_zero_idx, zero_add] at h1
  rw [← h1, frameD_one, frameIter_zero_fun]

/-- **Formal Frame Taylor Homomorphism (`taylorFrameMap`):** -/
def taylorFrameMap (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set) :
    EllipticAffineRing ℂ A B m →ₐ[ℂ]
      MvPowerSeries (Fin k) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) := by
  let R := EllipticAffineRing ℂ A B m
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  let cfun : R → (Fin k →₀ ℕ) → K_Z := fun f α =>
    ((factProd α : ℕ) : K_Z)⁻¹ * toK (frameIter (embedB eB α) f)
  have hchar0 : CharZero K_Z := charZero_of_injective_algebraMap (algebraMap ℂ K_Z).injective
  have hmul : ∀ n : ℕ, ∀ (α : Fin k →₀ ℕ) (f g : R),
      (∑ j : Fin k, α j) = n →
      cfun (f * g) α = ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, cfun f uv.1 * cfun g uv.2 := by
    intro n
    induction n with
    | zero =>
      intro α f g h0
      have hα0 : α = 0 := by
        ext j
        have hj : α j ≤ ∑ i : Fin k, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      subst hα0
      have hant0 : Finset.HasAntidiagonal.antidiagonal (0 : Fin k →₀ ℕ) = {(0, 0)} := by
        ext ⟨u, v⟩; rw [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq, add_eq_zero]
      rw [hant0, Finset.sum_singleton]
      simp [cfun, factProd_zero, embedB_zero, frameIter_zero_idx, map_mul]
    | succ n ih =>
      intro α f g hsum
      have hex : ∃ j : Fin k, 1 ≤ α j := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin k, α j = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
        omega
      obtain ⟨j, hj⟩ := hex
      let α' : Fin k →₀ ℕ := α - Finsupp.single j 1
      have hα_eq : α = α' + Finsupp.single j 1 := by
        ext i
        simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hij : i = j
        · subst hij; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hij]
      have hsum' : ∑ i : Fin k, α' i = n := by
        have h1 : ∑ i : Fin k, α i = (∑ i : Fin k, α' i) + 1 := by
          rw [hα_eq]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
          · intro h; exact absurd (Finset.mem_univ j) h
        omega
      have hαj_ne : ((α j : ℕ) : K_Z) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hαj_ne
      have hlhs : ((α j : ℕ) : K_Z) * cfun (f * g) α =
          cfun (f * frameD (eB j).1 g) α' + cfun (g * frameD (eB j).1 f) α' := by
        simp only [cfun]
        rw [hα_eq, factProd_add_single, Nat.cast_mul, mul_inv]
        have hcast : (((α' + (Finsupp.single j 1 : Fin k →₀ ℕ)) j : ℕ) : K_Z) = ((α' j + 1 : ℕ) : K_Z) := by simp
        rw [hcast]
        have h1ne : ((α' j + 1 : ℕ) : K_Z) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1ne, one_mul]
        have hstep : frameIter (embedB eB (α' + Finsupp.single j 1)) (f * g) =
            frameIter (embedB eB α') (frameD (eB j).1 (f * g)) := by
          rw [embedB_add, embedB_single, ← frameIter_comp]
          have h1 := frameD_frameIter_eq (eB j).1 0 (f * g)
          rw [frameIter_zero_idx, zero_add] at h1
          rw [← h1]
        rw [hstep, frameD_mul, frameIter_add_fun, map_add, mul_add]
      rw [hlhs, ih α' f (frameD (eB j).1 g) hsum', ih α' g (frameD (eB j).1 f) hsum']
      have hshift : ∀ (h : R) (v : Fin k →₀ ℕ),
          cfun (frameD (eB j).1 h) v = ((v j + 1 : ℕ) : K_Z) * cfun h (v + Finsupp.single j 1) := by
        intro h v
        simp only [cfun]
        rw [factProd_add_single, Nat.cast_mul, mul_inv]
        have h1ne : ((v j + 1 : ℕ) : K_Z) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1ne, one_mul]
        congr 2
        rw [embedB_add, embedB_single, ← frameIter_comp]
        have h1 := frameD_frameIter_eq (eB j).1 0 h
        rw [frameIter_zero_idx, zero_add] at h1
        rw [← h1]
      have hsum_R : ((α j : ℕ) : K_Z) * ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, cfun f uv.1 * cfun g uv.2 =
          (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, ((uv.2 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2)) +
          (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, ((uv.1 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun uv huv => ?_
        have huv_eq : uv.1 + uv.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        have hj_add : uv.1 j + uv.2 j = α j := by
          have := congrArg (fun x : Fin k →₀ ℕ => x j) huv_eq; simpa using this
        have hcast : ((α j : ℕ) : K_Z) = ((uv.2 j : ℕ) : K_Z) + ((uv.1 j : ℕ) : K_Z) := by
          rw [← hj_add, Nat.cast_add]; ring
        rw [hcast, add_mul]
      rw [hsum_R]
      congr 1
      · have hfilt : ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, ((uv.2 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2) =
            ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal α).filter (fun uv => uv.2 j ≠ 0),
              ((uv.2 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun uv huv hnot => ?_
          have h0 : uv.2 j = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨huv, hne⟩)
          simp [h0]
        rw [hfilt]
        refine Finset.sum_nbij (fun uv => (uv.1, uv.2 + Finsupp.single j 1)) ?_ ?_ ?_ ?_
        · intro uv huv
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          refine ⟨by rw [← add_assoc, huv, ← hα_eq], by simp⟩
        · intro x _ y _ hxy
          dsimp only at hxy
          rcases Prod.mk.inj hxy with ⟨h1, h2⟩
          exact Prod.ext h1 (add_right_cancel h2)
        · intro uv huv
          rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
          let v' : Fin k →₀ ℕ := uv.2 - Finsupp.single j 1
          have hv' : v' + Finsupp.single j 1 = uv.2 := by
            ext i; simp only [v', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            by_cases hij : i = j
            · subst hij; simp only [Finsupp.single_eq_same]; have := huv.2; omega
            · simp [Finsupp.single_eq_of_ne hij]
          refine ⟨(uv.1, v'), ?_, Prod.ext rfl hv'⟩
          rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
          apply add_right_cancel (b := Finsupp.single j 1)
          rw [add_assoc, hv', huv.1, hα_eq]
        · intro uv _
          rw [hshift g uv.2]
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          ring
      · have hfilt : ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal α, ((uv.1 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2) =
            ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal α).filter (fun uv => uv.1 j ≠ 0),
              ((uv.1 j : ℕ) : K_Z) * (cfun f uv.1 * cfun g uv.2) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun uv huv hnot => ?_
          have h0 : uv.1 j = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨huv, hne⟩)
          simp [h0]
        rw [hfilt]
        refine Finset.sum_nbij (fun uv => (uv.2 + Finsupp.single j 1, uv.1)) ?_ ?_ ?_ ?_
        · intro uv huv
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          dsimp only
          refine ⟨by rw [add_comm (uv.2 + Finsupp.single j 1), ← add_assoc, huv, ← hα_eq], by simp⟩
        · intro x _ y _ hxy
          dsimp only at hxy
          rcases Prod.mk.inj hxy with ⟨h2, h1⟩
          exact Prod.ext h1 (add_right_cancel h2)
        · intro uv huv
          rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv
          let u' : Fin k →₀ ℕ := uv.1 - Finsupp.single j 1
          have hu' : u' + Finsupp.single j 1 = uv.1 := by
            ext i; simp only [u', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            by_cases hij : i = j
            · subst hij; simp only [Finsupp.single_eq_same]; have := huv.2; omega
            · simp [Finsupp.single_eq_of_ne hij]
          refine ⟨(uv.2, u'), ?_, Prod.ext hu' rfl⟩
          rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
          apply add_right_cancel (b := Finsupp.single j 1)
          rw [add_assoc, hu', add_comm, huv.1, hα_eq]
        · intro uv _
          rw [hshift f uv.2]
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          ring
  let toPS : R → MvPowerSeries (Fin k) K_Z := fun f => cfun f
  exact
    { toFun := toPS
      map_one' := by
        ext α
        change cfun 1 α = MvPowerSeries.coeff α (1 : MvPowerSeries (Fin k) K_Z)
        rw [MvPowerSeries.coeff_one]
        simp only [cfun]
        by_cases hα : α = 0
        · subst hα; simp [factProd_zero, embedB_zero, frameIter_zero_idx]
        · simp only [hα, ↓reduceIte]
          have hne : embedB eB α ≠ 0 := by
            intro h0; apply hα; ext j
            have := congrFun h0 (eB j).1
            simpa [embedB, (eB j).2] using this
          rw [frameIter_one_eq_zero hne, map_zero, mul_zero]
      map_mul' := fun f g => by
        ext α
        change cfun (f * g) α = MvPowerSeries.coeff α (toPS f * toPS g)
        rw [MvPowerSeries.coeff_mul]
        exact hmul _ α f g rfl
      map_zero' := by
        ext α
        change cfun 0 α = 0
        simp [cfun, frameIter_zero_fun]
      map_add' := fun f g => by
        ext α
        change cfun (f + g) α = cfun f α + cfun g α
        simp [cfun, frameIter_add_fun, map_add, mul_add]
      commutes' := fun c => by
        ext α
        change cfun (algebraMap ℂ R c) α = MvPowerSeries.coeff α (algebraMap ℂ (MvPowerSeries (Fin k) K_Z) c)
        simp only [cfun]
        have halg : algebraMap ℂ (MvPowerSeries (Fin k) K_Z) c =
            MvPowerSeries.C (algebraMap ℂ K_Z c) := by
          rw [IsScalarTower.algebraMap_apply ℂ K_Z (MvPowerSeries (Fin k) K_Z)]
          rfl
        rw [halg, MvPowerSeries.coeff_C]
        by_cases hα : α = 0
        · subst hα
          simp only [↓reduceIte, factProd_zero, Nat.cast_one, inv_one, one_mul, embedB_zero,
            frameIter_zero_idx]
          exact toK.commutes c
        · simp only [hα, ↓reduceIte]
          have hne : embedB eB α ≠ 0 := by
            intro h0; apply hα; ext j
            have := congrFun h0 (eB j).1
            simpa [embedB, (eB j).2] using this
          have hc1 : algebraMap ℂ R c = c • (1 : R) := by rw [Algebra.smul_def, mul_one]
          rw [hc1, frameIter_smul_C, frameIter_one_eq_zero hne, smul_zero, map_zero, mul_zero] }

lemma coeff_taylorFrameMap (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set)
    (f : EllipticAffineRing ℂ A B m) (α : Fin k →₀ ℕ) :
    MvPowerSeries.coeff α (taylorFrameMap Z B_set eB f) =
      ((factProd α : ℕ) : FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))⁻¹ *
        ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
          (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z))
          (frameIter (embedB eB α) f) := by
  rfl

lemma constantCoeff_taylorFrameMap (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set)
    (f : EllipticAffineRing ℂ A B m) :
    MvPowerSeries.constantCoeff (taylorFrameMap Z B_set eB f) =
      ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
        (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)) f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorFrameMap]
  simp [factProd_zero, embedB_zero, frameIter_zero_idx]

/-- Lift `taylorFrameMap` to the localization `Localization.AtPrime Z`. -/
def taylorFrameMapLoc (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set) :
    Localization.AtPrime Z →+*
      MvPowerSeries (Fin k) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) :=
  IsLocalization.lift (M := Z.primeCompl) (g := (taylorFrameMap Z B_set eB).toRingHom) fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (MvPowerSeries.constantCoeff (taylorFrameMap Z B_set eB s.1))
    rw [constantCoeff_taylorFrameMap]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hmk : Ideal.Quotient.mk Z s.1 = 0 :=
      IsFractionRing.injective (EllipticAffineRing ℂ A B m ⧸ Z) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (by rw [map_zero]; exact h0)
    exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

lemma taylorFrameMapLoc_algebraMap (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set) (f : EllipticAffineRing ℂ A B m) :
    taylorFrameMapLoc Z B_set eB (algebraMap (EllipticAffineRing ℂ A B m) (Localization.AtPrime Z) f) =
      taylorFrameMap Z B_set eB f :=
  IsLocalization.lift_eq _ f

/-- Every constant `c : K_Z` is realized as the constant coefficient of `taylorFrameMapLoc u` for
some `u : Localization.AtPrime Z`. -/
lemma exists_loc_constantCoeff_eq (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set)
    (c : FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) :
    ∃ u : Localization.AtPrime Z, MvPowerSeries.constantCoeff (taylorFrameMapLoc Z B_set eB u) = c := by
  refine Localization.induction_on c ?_
  rintro ⟨a, b⟩
  obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨rb, hrb⟩ := Ideal.Quotient.mk_surjective b.1
  have hrb_not : rb ∈ Z.primeCompl := fun h => by
    have h0 : b.1 = 0 := by rw [← hrb]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact nonZeroDivisors.ne_zero b.2 h0
  refine ⟨IsLocalization.mk' (Localization.AtPrime Z) ra ⟨rb, hrb_not⟩, ?_⟩
  have hmk : Localization.mk (Ideal.Quotient.mk Z ra) b =
      algebraMap (EllipticAffineRing ℂ A B m ⧸ Z) _ (Ideal.Quotient.mk Z ra) /
        algebraMap (EllipticAffineRing ℂ A B m ⧸ Z) _ (Ideal.Quotient.mk Z rb) := by
    rw [hrb, Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk]
  have hspec := IsLocalization.mk'_spec' (Localization.AtPrime Z) ra (⟨rb, hrb_not⟩ : Z.primeCompl)
  have hmap := congrArg (fun x => MvPowerSeries.constantCoeff (taylorFrameMapLoc Z B_set eB x)) hspec
  rw [map_mul, map_mul, taylorFrameMapLoc_algebraMap, taylorFrameMapLoc_algebraMap,
    constantCoeff_taylorFrameMap, constantCoeff_taylorFrameMap] at hmap
  have hrb_ne : algebraMap (EllipticAffineRing ℂ A B m ⧸ Z)
      (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Ideal.Quotient.mk Z rb) ≠ 0 := by
    intro h0
    have : Ideal.Quotient.mk Z rb = 0 := IsFractionRing.injective (EllipticAffineRing ℂ A B m ⧸ Z) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (by rw [map_zero]; exact h0)
    exact hrb_not (Ideal.Quotient.eq_zero_iff_mem.mp this)
  exact eq_div_of_mul_eq hrb_ne (by simpa [mul_comm] using hmap)

set_option maxHeartbeats 400000 in
/-- **Surjectivity of `taylorFrameMapLoc` Modulo Every Total Degree `M`:** -/
theorem taylorFrameMapLoc_surj_mod_degree
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin k ≃ B_set)
    (g : Fin k → EllipticAffineRing ℂ A B m) (hg_mem : ∀ r, g r ∈ Z)
    (hdet : (Matrix.of fun r j : Fin k =>
      ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
        (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z))
        (frameD (eB j).1 (g r))).det ≠ 0) :
    ∀ (M : ℕ) (p : MvPowerSeries (Fin k) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))),
      ∃ x : Localization.AtPrime Z,
        ∀ α : Fin k →₀ ℕ, (∑ j : Fin k, α j) < M →
          MvPowerSeries.coeff α (taylorFrameMapLoc Z B_set eB x) = MvPowerSeries.coeff α p := by
  let R := EllipticAffineRing ℂ A B m
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  let Φ := taylorFrameMapLoc Z B_set eB
  let N_mat : Matrix (Fin k) (Fin k) K_Z := Matrix.of fun r j => toK (frameD (eB j).1 (g r))
  have hex_h : ∃ h : Fin k → Localization.AtPrime Z,
      (∀ j, MvPowerSeries.constantCoeff (Φ (h j)) = 0) ∧
      (∀ j j', MvPowerSeries.coeff (Finsupp.single j' 1) (Φ (h j)) = if j = j' then 1 else 0) := by
    let invN : Matrix (Fin k) (Fin k) K_Z := N_mat⁻¹
    have hmul_inv : invN * N_mat = 1 := Matrix.nonsing_inv_mul N_mat (isUnit_iff_ne_zero.mpr hdet)
    have hcoeff_lift : ∀ j r : Fin k, ∃ u : Localization.AtPrime Z,
        MvPowerSeries.constantCoeff (Φ u) = invN j r := fun j r =>
      exists_loc_constantCoeff_eq Z B_set eB (invN j r)
    choose u_mat hu_mat using hcoeff_lift
    let h : Fin k → Localization.AtPrime Z := fun j =>
      ∑ r : Fin k, u_mat j r * algebraMap R (Localization.AtPrime Z) (g r)
    have hgr0 : ∀ r : Fin k, MvPowerSeries.constantCoeff (Φ (algebraMap R (Localization.AtPrime Z) (g r))) = 0 := by
      intro r
      rw [taylorFrameMapLoc_algebraMap, constantCoeff_taylorFrameMap]
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (g r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hg_mem r), map_zero]
    refine ⟨h, ?_, ?_⟩
    · intro j
      simp only [h, map_sum, map_mul, hgr0, mul_zero, Finset.sum_const_zero]
    · intro j j'
      simp only [h, map_sum, map_mul]
      have hterm : ∀ r : Fin k,
          MvPowerSeries.coeff (Finsupp.single j' 1)
            (Φ (u_mat j r) * Φ (algebraMap R (Localization.AtPrime Z) (g r))) =
          invN j r * N_mat r j' := by
        intro r
        rw [MvPowerSeries.coeff_mul]
        have hant : Finset.HasAntidiagonal.antidiagonal (Finsupp.single j' (1 : ℕ)) =
            {(0, Finsupp.single j' 1), (Finsupp.single j' 1, 0)} := by
          ext ⟨u, v⟩
          simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro huv
            have hj1 : u j' + v j' = 1 := by
              have := congrArg (fun x : Fin k →₀ ℕ => x j') huv; simpa using this
            have hother : ∀ i ≠ j', u i = 0 ∧ v i = 0 := fun i hi => by
              have := congrArg (fun x : Fin k →₀ ℕ => x i) huv
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hi] at this
              omega
            rcases (by omega : u j' = 0 ∧ v j' = 1 ∨ u j' = 1 ∧ v j' = 0) with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
            · left
              refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
              · by_cases hi : i = j'
                · subst hi; exact hu0
                · exact (hother i hi).1
              · by_cases hi : i = j'
                · subst hi; rw [hv1, Finsupp.single_eq_same]
                · rw [(hother i hi).2, Finsupp.single_eq_of_ne hi]
            · right
              refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
              · by_cases hi : i = j'
                · subst hi; rw [hu1, Finsupp.single_eq_same]
                · rw [(hother i hi).1, Finsupp.single_eq_of_ne hi]
              · by_cases hi : i = j'
                · subst hi; exact hv0
                · exact (hother i hi).2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        rw [hant, Finset.sum_pair (by intro heq; have := congrArg (fun x => x.1 j') heq; simp at this)]
        dsimp only
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hu_mat j r, hgr0 r, mul_zero, add_zero,
          taylorFrameMapLoc_algebraMap, coeff_taylorFrameMap]
        rw [factProd_single_one, Nat.cast_one, inv_one, one_mul, embedB_single]
        have h1 := frameD_frameIter_eq (eB j').1 0 (g r)
        rw [frameIter_zero_idx, zero_add] at h1
        rw [← h1]; rfl
      simp_rw [hterm]
      have hmat := congrFun (congrFun hmul_inv j) j'
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmat
  obtain ⟨h, hh0, hh1⟩ := hex_h
  have hmon : ∀ α : Fin k →₀ ℕ,
      let z : Localization.AtPrime Z := ∏ j : Fin k, h j ^ α j
      (∀ β : Fin k →₀ ℕ, (∑ j : Fin k, β j) < (∑ j : Fin k, α j) → MvPowerSeries.coeff β (Φ z) = 0) ∧
      (∀ β : Fin k →₀ ℕ, (∑ j : Fin k, β j) = (∑ j : Fin k, α j) →
        MvPowerSeries.coeff β (Φ z) = if β = α then 1 else 0) := by
    intro α
    suffices h_ind : ∀ n : ℕ, ∀ α : Fin k →₀ ℕ, (∑ j : Fin k, α j) = n →
        (∀ β : Fin k →₀ ℕ, (∑ j : Fin k, β j) < n → MvPowerSeries.coeff β (Φ (∏ j : Fin k, h j ^ α j)) = 0) ∧
        (∀ β : Fin k →₀ ℕ, (∑ j : Fin k, β j) = n →
          MvPowerSeries.coeff β (Φ (∏ j : Fin k, h j ^ α j)) = if β = α then 1 else 0) from
      h_ind _ α rfl
    intro n
    induction n with
    | zero =>
      intro α h0
      have hα0 : α = 0 := by
        ext j; have := Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      subst hα0
      refine ⟨fun β hβ => absurd hβ (Nat.not_lt_zero _), fun β hβ => ?_⟩
      have hβ0 : β = 0 := by
        ext j; have := Finset.single_le_sum (f := fun i => β i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      subst hβ0; simp [map_one]
    | succ n ih =>
      intro α hsum
      have hex : ∃ j0 : Fin k, 1 ≤ α j0 := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin k, α j = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
        omega
      obtain ⟨j0, hj0⟩ := hex
      let α' : Fin k →₀ ℕ := α - Finsupp.single j0 1
      have hα_eq : α = α' + Finsupp.single j0 1 := by
        ext i; simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hij : i = j0
        · subst hij; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hij]
      have hsum' : ∑ j : Fin k, α' j = n := by
        have h1 : ∑ j : Fin k, α j = (∑ j : Fin k, α' j) + 1 := by
          rw [hα_eq]; simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single j0]; · simp
          · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
          · intro h; exact absurd (Finset.mem_univ j0) h
        omega
      have hprod_eq : (∏ j : Fin k, h j ^ α j) = (∏ j : Fin k, h j ^ α' j) * h j0 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
        have h1 : α j0 = α' j0 + 1 := by
          have := congrArg (fun x : Fin k →₀ ℕ => x j0) hα_eq; simpa using this
        have h2 : ∏ j ∈ Finset.univ.erase j0, h j ^ α j = ∏ j ∈ Finset.univ.erase j0, h j ^ α' j := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjj : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have : α j = α' j := by
            have := congrArg (fun x : Fin k →₀ ℕ => x j) hα_eq
            simpa [Finsupp.single_eq_of_ne hjj] using this
          rw [this]
        rw [h1, pow_succ, h2]; ring
      obtain ⟨ih_lt, ih_eq⟩ := ih α' hsum'
      rw [hprod_eq, map_mul]
      constructor
      · intro β hβ
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        have huv_sum : (∑ j, uv.1 j) + (∑ j, uv.2 j) = ∑ j, β j := by
          rw [← Finset.sum_add_distrib, ← Finset.HasAntidiagonal.mem_antidiagonal.mp huv]; rfl
        by_cases hu : ∑ j, uv.1 j < n
        · rw [ih_lt uv.1 hu, zero_mul]
        · have hv0 : ∑ j, uv.2 j = 0 := by omega
          have huv2 : uv.2 = 0 := by
            ext j; have := Finset.single_le_sum (f := fun i => uv.2 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          rw [huv2, MvPowerSeries.coeff_zero_eq_constantCoeff, hh0 j0, mul_zero]
      · intro β hβ
        rw [MvPowerSeries.coeff_mul]
        have hterm0 : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal β,
            uv ≠ (α', Finsupp.single j0 1) →
            MvPowerSeries.coeff uv.1 (Φ (∏ j : Fin k, h j ^ α' j)) * MvPowerSeries.coeff uv.2 (Φ (h j0)) = 0 := by
          intro uv huv hne
          have huv_sum : (∑ j, uv.1 j) + (∑ j, uv.2 j) = n + 1 := by
            rw [← Finset.sum_add_distrib, ← hβ]
            exact Finset.sum_congr rfl fun j _ => congrArg (fun x : Fin k →₀ ℕ => x j) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
          by_cases hu_lt : ∑ j, uv.1 j < n
          · rw [ih_lt uv.1 hu_lt, zero_mul]
          · by_cases hv0 : ∑ j, uv.2 j = 0
            · have huv2 : uv.2 = 0 := by
                ext j; have := Finset.single_le_sum (f := fun i => uv.2 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
              rw [huv2, MvPowerSeries.coeff_zero_eq_constantCoeff, hh0 j0, mul_zero]
            · have hu_eq : ∑ j, uv.1 j = n := by omega
              have hv_eq : ∑ j, uv.2 j = 1 := by omega
              rw [ih_eq uv.1 hu_eq]
              by_cases huα : uv.1 = α'
              · have hex2 : ∃ j' : Fin k, uv.2 = Finsupp.single j' 1 := by
                  have hex1 : ∃ j' : Fin k, 1 ≤ uv.2 j' := by
                    by_contra hall; push Not at hall
                    have : ∑ j, uv.2 j = 0 := Finset.sum_eq_zero fun j _ => by have := hall j; omega
                    omega
                  obtain ⟨j', hj'⟩ := hex1
                  refine ⟨j', ?_⟩
                  ext i
                  by_cases hij : i = j'
                  · subst hij
                    have hle : uv.2 i ≤ 1 := by
                      rw [← hv_eq]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    simp only [Finsupp.single_eq_same]; omega
                  · have hle : uv.2 i + uv.2 j' ≤ 1 := by
                      rw [← hv_eq]
                      have hpair : ({i, j'} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                      calc uv.2 i + uv.2 j' = ∑ x ∈ ({i, j'} : Finset (Fin k)), uv.2 x := (Finset.sum_pair hij).symm
                        _ ≤ ∑ x : Fin k, uv.2 x := Finset.sum_le_sum_of_subset hpair
                    simp only [Finsupp.single_eq_of_ne hij]; omega
                obtain ⟨j', hj'⟩ := hex2
                have hj'_ne : j0 ≠ j' := fun h => hne (Prod.ext huα (by rw [hj', h]))
                rw [hj', hh1 j0 j']; simp [hj'_ne]
              · simp [huα]
        by_cases hβα : β = α
        · subst hβα
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (α', Finsupp.single j0 1)]
          · rw [ih_eq α' hsum', hh1 j0 j0]; simp
          · intro uv huv hne; exact hterm0 uv huv hne
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hα_eq.symm) hnot
        · simp only [hβα, ↓reduceIte]
          refine Finset.sum_eq_zero fun uv huv => hterm0 uv huv fun heq => hβα ?_
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
          rw [heq] at this
          exact this.symm.trans hα_eq.symm
  intro M
  induction M with
  | zero => intro p; exact ⟨0, fun α hα => absurd hα (Nat.not_lt_zero _)⟩
  | succ M ih =>
    intro p
    obtain ⟨x₀, hx₀⟩ := ih p
    let degM : Finset (Fin k →₀ ℕ) :=
      (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).image
        (fun a => Finsupp.equivFunOnFinite.symm a) |>.filter (fun α => ∑ j : Fin k, α j = M)
    have hmem_degM : ∀ α : Fin k →₀ ℕ, α ∈ degM ↔ ∑ j : Fin k, α j = M := by
      intro α
      simp only [degM, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro hsum
        refine ⟨⟨(α : Fin k → ℕ), fun j => ?_, by ext j; rfl⟩, hsum⟩
        have hle : α j ≤ M := by
          rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
    have hlift_c : ∀ α : Fin k →₀ ℕ, ∃ u : Localization.AtPrime Z,
        MvPowerSeries.constantCoeff (Φ u) = MvPowerSeries.coeff α (p - Φ x₀) := fun α =>
      exists_loc_constantCoeff_eq Z B_set eB _
    choose u_c hu_c using hlift_c
    let dx : Localization.AtPrime Z := ∑ α ∈ degM, u_c α * ∏ j : Fin k, h j ^ α j
    refine ⟨x₀ + dx, fun β hβ => ?_⟩
    rw [map_add, map_add]
    have hdx_coeff : MvPowerSeries.coeff β (Φ dx) =
        if ∑ j : Fin k, β j = M then MvPowerSeries.coeff β (p - Φ x₀) else 0 := by
      simp only [dx, map_sum, map_mul]
      have hterm : ∀ α ∈ degM,
          MvPowerSeries.coeff β (Φ (u_c α) * Φ (∏ j : Fin k, h j ^ α j)) =
          if β = α then MvPowerSeries.coeff α (p - Φ x₀) else 0 := by
        intro α hα
        have hαM : ∑ j : Fin k, α j = M := (hmem_degM α).mp hα
        obtain ⟨hmlt, hmeq⟩ := hmon α
        rw [hαM] at hmlt hmeq
        rw [MvPowerSeries.coeff_mul]
        by_cases hβlt : ∑ j : Fin k, β j < M
        · have hβα : β ≠ α := fun h => by rw [h, hαM] at hβlt; exact lt_irrefl _ hβlt
          simp only [hβα, ↓reduceIte]
          refine Finset.sum_eq_zero fun uv huv => ?_
          have huv_sum : (∑ j, uv.1 j) + (∑ j, uv.2 j) = ∑ j, β j := by
            rw [← Finset.sum_add_distrib, ← Finset.HasAntidiagonal.mem_antidiagonal.mp huv]; rfl
          rw [hmlt uv.2 (by omega), mul_zero]
        · have hβM : ∑ j : Fin k, β j = M := by omega
          rw [Finset.sum_eq_single (0, β)]
          · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hu_c α, hmeq β hβM]
            split_ifs <;> simp
          · intro uv huv hne
            have huv_sum : (∑ j, uv.1 j) + (∑ j, uv.2 j) = M := by
              rw [← Finset.sum_add_distrib, ← hβM]
              exact Finset.sum_congr rfl fun j _ => congrArg (fun x : Fin k →₀ ℕ => x j) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
            have hu_ne : uv.1 ≠ 0 := fun hu0 => hne (Prod.ext hu0 (by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp huv; rwa [hu0, zero_add] at this))
            have hu_pos : 0 < ∑ j, uv.1 j := by
              by_contra h0
              apply hu_ne; ext j
              have := Finset.single_le_sum (f := fun i => uv.1 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
            rw [hmlt uv.2 (by omega), mul_zero]
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add β)) hnot
      rw [Finset.sum_congr rfl hterm]
      by_cases hβM : ∑ j : Fin k, β j = M
      · simp only [hβM, ↓reduceIte]
        rw [Finset.sum_eq_single β]
        · simp
        · intro α _ hαβ; simp [Ne.symm hαβ]
        · intro hnot; exact absurd ((hmem_degM β).mpr hβM) hnot
      · simp only [hβM, ↓reduceIte]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hαM : ∑ j : Fin k, α j = M := (hmem_degM α).mp hα
        have hβα : β ≠ α := fun h => hβM (h ▸ hαM)
        simp [hβα]
    rw [hdx_coeff]
    by_cases hβM : ∑ j : Fin k, β j = M
    · simp only [hβM, ↓reduceIte, map_sub]; ring
    · simp only [hβM, ↓reduceIte, add_zero]; exact hx₀ β (by omega)

set_option maxHeartbeats 400000 in
/-- **Multiplicity Lower Bound in `Localization.AtPrime Z` via `taylorFrameMapLoc`:** -/
theorem length_atPrime_ge_strictWeightedSimplex {k' : ℕ}
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (B_set : Finset (Fin (m + 1))) (eB : Fin (k' + 1) ≃ B_set)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 < vFull a)
    {M₀ : ℝ} (_hM₀ : 0 ≤ M₀)
    {I : Ideal (EllipticAffineRing ℂ A B m)} (_hI_le : I ≤ Z)
    (hI_van : ∀ f ∈ I, ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β f ∈ Z)
    (g : Fin (k' + 1) → EllipticAffineRing ℂ A B m) (hg_mem : ∀ r, g r ∈ Z)
    (hdet : (Matrix.of fun r j : Fin (k' + 1) =>
      ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
        (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z))
        (frameD (eB j).1 (g r))).det ≠ 0)
    (n : ℕ) :
    let R_Z := Localization.AtPrime Z
    let I_loc : Ideal R_Z := Ideal.map (algebraMap (EllipticAffineRing ℂ A B m) R_Z) I
    let vB : Fin (k' + 1) → ℝ := fun j => vFull (eB j).1
    ((strictWeightedSimplex vB (fun j => hv (eB j).1) ((n : ℝ) * M₀)).card : ℕ∞) ≤
      Module.length R_Z (R_Z ⧸ I_loc ^ n) := by
  intro R_Z I_loc vB
  let R := EllipticAffineRing ℂ A B m
  let K_Z := FractionRing (R ⧸ Z)
  let Φ := taylorFrameMapLoc Z B_set eB
  have hvB : ∀ j : Fin (k' + 1), 0 < vB j := fun j => hv (eB j).1
  have hvB_nn : ∀ j : Fin (k' + 1), 0 ≤ vB j := fun j => (hvB j).le
  have hΦ_I : ∀ x ∈ I_loc, Φ x ∈ weightGeIdeal vB hvB_nn M₀ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, rfl⟩
      rw [taylorFrameMapLoc_algebraMap]
      intro α hα
      rw [coeff_taylorFrameMap]
      have hcost : jetCost vFull (embedB eB α) ≤ M₀ := by
        rw [jetCost_embedB]; exact hα.le
      have hmemZ : frameIter (embedB eB α) f ∈ Z := hI_van f hf (embedB eB α) hcost
      have h0 : ((IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z))
          (frameIter (embedB eB α) f) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemZ, map_zero]
      rw [h0, mul_zero]
    · rw [map_zero]; exact (weightGeIdeal vB hvB_nn M₀).zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact (weightGeIdeal vB hvB_nn M₀).add_mem ha hb
    · intro r a _ ha; rw [smul_eq_mul, map_mul]; exact (weightGeIdeal vB hvB_nn M₀).mul_mem_left _ ha
  have hW_mul : ∀ {M₁ M₂ : ℝ} {p q : MvPowerSeries (Fin (k' + 1)) K_Z},
      p ∈ weightGeIdeal vB hvB_nn M₁ → q ∈ weightGeIdeal vB hvB_nn M₂ →
      p * q ∈ weightGeIdeal vB hvB_nn (M₁ + M₂) := by
    intro M₁ M₂ p q hp hq α hα
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hadd : vWeight vB uv.1 + vWeight vB uv.2 = vWeight vB α := by
      unfold vWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : uv.1 j + uv.2 j = α j := by
        have := congrArg (fun x : Fin (k' + 1) →₀ ℕ => x j) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv); simpa using this
      rw [← hj, Nat.cast_add]; ring
    by_cases h1 : vWeight vB uv.1 < M₁
    · rw [hp uv.1 h1, zero_mul]
    · have h2 : vWeight vB uv.2 < M₂ := by linarith
      rw [hq uv.2 h2, mul_zero]
  have hΦ_pow : ∀ t : ℕ, ∀ x ∈ I_loc ^ t, Φ x ∈ weightGeIdeal vB hvB_nn ((t : ℝ) * M₀) := by
    intro t
    induction t with
    | zero =>
      intro x _ α hα
      exfalso
      have hnn : 0 ≤ vWeight vB α := Finset.sum_nonneg fun j _ => mul_nonneg (hvB_nn j) (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, zero_mul] at hα; linarith
    | succ t ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [map_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact hW_mul (ih a ha) (hΦ_I b hb)
      · intro a b ha hb
        rw [map_add]; exact (weightGeIdeal vB hvB_nn _).add_mem ha hb
  let W_n : Ideal (MvPowerSeries (Fin (k' + 1)) K_Z) := weightGeIdeal vB hvB_nn ((n : ℝ) * M₀)
  let Q_pow := MvPowerSeries (Fin (k' + 1)) K_Z ⧸ W_n
  let _ : Algebra R_Z Q_pow := ((Ideal.Quotient.mk W_n).comp Φ).toAlgebra
  let ψ_ring : R_Z ⧸ I_loc ^ n →+* Q_pow :=
    Ideal.Quotient.lift (I_loc ^ n) ((Ideal.Quotient.mk W_n).comp Φ) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hΦ_pow n x hx)
  let ψ : (R_Z ⧸ I_loc ^ n) →ₗ[R_Z] Q_pow :=
    { toFun := ψ_ring
      map_add' := ψ_ring.map_add
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change ψ_ring (Ideal.Quotient.mk (I_loc ^ n) (r * a)) =
          ((Ideal.Quotient.mk W_n).comp Φ) r * ψ_ring (Ideal.Quotient.mk (I_loc ^ n) a)
        rw [map_mul, map_mul]; rfl }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hne : (Finset.univ : Finset (Fin (k' + 1))).Nonempty := Finset.univ_nonempty
    let v_min : ℝ := Finset.univ.inf' hne vB
    have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff hne).mpr fun j _ => hvB j
    let M : ℕ := Nat.ceil (((n : ℝ) * M₀) / v_min) + 1
    obtain ⟨x, hx⟩ := taylorFrameMapLoc_surj_mod_degree Z B_set eB g hg_mem hdet M p
    refine ⟨Ideal.Quotient.mk (I_loc ^ n) x, ?_⟩
    change Ideal.Quotient.mk W_n (Φ x) = Ideal.Quotient.mk W_n p
    rw [Ideal.Quotient.eq]
    intro α hα
    have hdeg_lt : ∑ j : Fin (k' + 1), α j < M := by
      have hle : v_min * ((∑ j : Fin (k' + 1), α j : ℕ) : ℝ) ≤ vWeight vB α := by
        unfold vWeight
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hjm : v_min ≤ vB j := Finset.inf'_le vB (Finset.mem_univ j)
        exact mul_le_mul_of_nonneg_right hjm (Nat.cast_nonneg _)
      have hlt1 : ((∑ j : Fin (k' + 1), α j : ℕ) : ℝ) < ((n : ℝ) * M₀) / v_min := by
        rw [lt_div_iff₀ hv_min_pos]; linarith
      have hceil : ((n : ℝ) * M₀) / v_min ≤ (Nat.ceil (((n : ℝ) * M₀) / v_min) : ℝ) := Nat.le_ceil _
      have hlt2 : ((∑ j : Fin (k' + 1), α j : ℕ) : ℝ) < (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]; linarith
      exact_mod_cast hlt2
    rw [map_sub, hx α hdeg_lt, sub_self]
  let S_simp := strictWeightedSimplex vB hvB ((n : ℝ) * M₀)
  let L_list : List (Fin (k' + 1) → ℕ) :=
    S_simp.toList.mergeSort (fun a b => (∑ j : Fin (k' + 1), b j) ≤ (∑ j : Fin (k' + 1), a j))
  have hL_perm : L_list.Perm S_simp.toList := List.mergeSort_perm _ _
  have hL_len : L_list.length = S_simp.card := by
    rw [hL_perm.length_eq, Finset.length_toList]
  have hL_nodup : L_list.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList S_simp)
  have hL_sorted : L_list.Pairwise (fun a b => (∑ j : Fin (k' + 1), b j) ≤ (∑ j : Fin (k' + 1), a j)) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : Fin (k' + 1) → ℕ => decide ((∑ j, b j) ≤ (∑ j, a j)))
      (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
      (fun a b => by rcases le_total (∑ j, b j) (∑ j, a j) with h | h <;> simp [h])
      S_simp.toList
    exact h1.imp fun h => of_decide_eq_true h
  let mon : (Fin (k' + 1) → ℕ) → Q_pow := fun a =>
    Ideal.Quotient.mk W_n (MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm a) (1 : K_Z))
  have hN_sub : ∀ (t : ℕ) (ht : t ≤ L_list.length), ∃ N : Submodule R_Z Q_pow,
      ∀ y : Q_pow, y ∈ N ↔ ∃ c : Fin t → K_Z,
        y = ∑ i : Fin t, Ideal.Quotient.mk W_n (MvPowerSeries.C (c i)) * mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩) := by
    intro t ht
    let S_set : Set Q_pow := {y | ∃ c : Fin t → K_Z,
      y = ∑ i : Fin t, Ideal.Quotient.mk W_n (MvPowerSeries.C (c i)) * mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)}
    have hmul_mon : ∀ (i : Fin t) (r : R_Z),
        r • mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩) ∈ S_set := by
      intro i r
      let α₀ : Fin (k' + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)
      let q_pow : MvPowerSeries (Fin (k' + 1)) K_Z := Φ r * MvPowerSeries.monomial α₀ (1 : K_Z)
      have hdiff : q_pow - ∑ i' : Fin t,
          MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) q_pow) *
            MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) (1 : K_Z) ∈ W_n := by
        intro β hβ
        rw [map_sub, map_sum]
        have hβ_in_S : (β : Fin (k' + 1) → ℕ) ∈ S_simp := (mem_strictWeightedSimplex (β : Fin (k' + 1) → ℕ)).mpr hβ
        have hβ_in_L : (β : Fin (k' + 1) → ℕ) ∈ L_list := hL_perm.mem_iff.mpr (Finset.mem_toList.mpr hβ_in_S)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hβ_in_L
        by_cases hidx_t : idx < t
        · let i_idx : Fin t := ⟨idx, hidx_t⟩
          have hsum_eq : ∑ i' : Fin t, MvPowerSeries.coeff β
              (MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) q_pow) *
                MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) (1 : K_Z)) =
              MvPowerSeries.coeff β q_pow := by
            rw [Finset.sum_eq_single i_idx]
            · have heq_f : Finsupp.equivFunOnFinite.symm (L_list.get ⟨i_idx.val, by omega⟩) = β := by
                ext j; exact congrFun hidx_eq j
              rw [heq_f, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]; simp
            · intro i' _ hi'
              have hne_f : Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩) ≠ β := by
                intro heq
                have hget : L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩ = L_list.get ⟨idx, hidx_lt⟩ := by
                  change L_list[i'.val]'(lt_of_lt_of_le i'.isLt ht) = L_list[idx]'hidx_lt
                  rw [hidx_eq]; ext j; exact congrArg (fun x : Fin (k' + 1) →₀ ℕ => x j) heq
                have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) hget)
                exact hi' (Fin.ext this)
              rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hne_f), mul_zero]
            · intro h; exact absurd (Finset.mem_univ i_idx) h
          rw [hsum_eq, sub_self]
        · have hi_lt_idx : i.val < idx := by omega
          have hdeg_le : ∑ j : Fin (k' + 1), β j ≤ ∑ j : Fin (k' + 1), α₀ j := by
            have hp := List.pairwise_iff_getElem.mp hL_sorted i.val idx (by omega) hidx_lt hi_lt_idx
            simpa [α₀, hidx_eq] using hp
          have hβ_ne_α₀ : β ≠ α₀ := fun h => by
            have hget : L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩ = L_list.get ⟨idx, hidx_lt⟩ := by
              change L_list[i.val]'(lt_of_lt_of_le i.isLt ht) = L_list[idx]'hidx_lt
              rw [hidx_eq]; ext j; exact congrArg (fun x : Fin (k' + 1) →₀ ℕ => x j) h.symm
            have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) hget)
            dsimp only at this; omega
          have hnot_le : ¬ (α₀ ≤ β) := by
            intro hle
            have hlt_ex : ∃ j : Fin (k' + 1), α₀ j < β j := by
              by_contra hall; push Not at hall
              apply hβ_ne_α₀; ext j; exact le_antisymm (hall j) (hle j)
            obtain ⟨j, hj⟩ := hlt_ex
            have hsum_lt : ∑ x : Fin (k' + 1), α₀ x < ∑ x : Fin (k' + 1), β x :=
              Finset.sum_lt_sum (fun x _ => hle x) ⟨j, Finset.mem_univ j, hj⟩
            omega
          have hq0 : MvPowerSeries.coeff β q_pow = 0 := by
            simp only [q_pow, MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun uv huv => ?_
            by_cases hv : uv.2 = α₀
            · exfalso; apply hnot_le
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
              rw [← this, hv]; exact le_add_self
            · rw [MvPowerSeries.coeff_monomial]; simp [hv]
          have hsum0 : ∑ i' : Fin t, MvPowerSeries.coeff β
              (MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) q_pow) *
                MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) (1 : K_Z)) = 0 := by
            refine Finset.sum_eq_zero fun i' _ => ?_
            have hne_f : Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩) ≠ β := by
              intro heq
              have hget : L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩ = L_list.get ⟨idx, hidx_lt⟩ := by
                change L_list[i'.val]'(lt_of_lt_of_le i'.isLt ht) = L_list[idx]'hidx_lt
                rw [hidx_eq]; ext j; exact congrArg (fun x : Fin (k' + 1) →₀ ℕ => x j) heq
              have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) hget)
              dsimp only at this; omega
            rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hne_f), mul_zero]
          rw [hq0, hsum0, sub_zero]
      refine ⟨fun i' => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i'.val, lt_of_lt_of_le i'.isLt ht⟩)) q_pow, ?_⟩
      have heq := Ideal.Quotient.eq.mpr hdiff
      rw [Algebra.smul_def]
      have hsm : algebraMap R_Z Q_pow r = Ideal.Quotient.mk W_n (Φ r) := rfl
      rw [hsm]
      simpa only [q_pow, mon, α₀, map_sum, map_mul] using heq
    refine ⟨{
      carrier := S_set
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [map_add, add_mul]
      smul_mem' := by
        rintro r _ ⟨c, rfl⟩
        rw [Finset.smul_sum]
        have hmem_term : ∀ i : Fin t,
            r • (Ideal.Quotient.mk W_n (MvPowerSeries.C (c i)) * mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)) ∈ S_set := by
          intro i
          obtain ⟨d, hd⟩ := hmul_mon i r
          refine ⟨fun i' => c i * d i', ?_⟩
          have hcomm : r • (Ideal.Quotient.mk W_n (MvPowerSeries.C (c i)) * mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)) =
              Ideal.Quotient.mk W_n (MvPowerSeries.C (c i)) * (r • mon (L_list.get ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)) := by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          rw [hcomm, hd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => by simp [map_mul, mul_assoc]
        have hsum_mem : ∀ (s : Finset (Fin t)) (f : Fin t → Q_pow),
            (∀ i ∈ s, f i ∈ S_set) → (∑ i ∈ s, f i) ∈ S_set := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => exact ⟨0, by simp⟩
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            obtain ⟨c₁, hc₁⟩ := hf a (Finset.mem_insert_self a s)
            obtain ⟨c₂, hc₂⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            rw [hc₁, hc₂]
            refine ⟨c₁ + c₂, ?_⟩
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by simp [map_add, add_mul]
        exact hsum_mem Finset.univ _ (fun i _ => hmem_term i)
    }, fun y => Iff.rfl⟩
  choose N hN_mem using hN_sub
  have hN_strict : ∀ t : Fin L_list.length, N t.val (by omega) < N (t.val + 1) (by omega) := by
    intro t
    refine lt_of_le_of_ne ?_ ?_
    · intro y hy
      obtain ⟨c, rfl⟩ := (hN_mem t.val (by omega) y).mp hy
      rw [hN_mem (t.val + 1) (by omega)]
      refine ⟨fun i : Fin (t.val + 1) => if h : i.val < t.val then c ⟨i.val, h⟩ else 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
        map_zero, zero_mul, add_zero]
    · intro heq
      have hmem : mon (L_list.get t) ∈ N (t.val + 1) (by omega) := by
        rw [hN_mem (t.val + 1) (by omega)]
        refine ⟨fun i : Fin (t.val + 1) => if i.val = t.val then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (Fin.last t.val)]
        · simp
        · intro i _ hi
          have hne : i.val ≠ t.val := fun h => hi (Fin.ext (by simpa using h))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← heq, hN_mem t.val (by omega)] at hmem
      obtain ⟨c, hc⟩ := hmem
      let α_t : Fin (k' + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (L_list.get t)
      have hαt_in : (α_t : Fin (k' + 1) → ℕ) ∈ S_simp :=
        Finset.mem_toList.mp (hL_perm.mem_iff.mp (List.get_mem L_list t))
      have hαt_lt : vWeight vB α_t < (n : ℝ) * M₀ :=
        (mem_strictWeightedSimplex (α_t : Fin (k' + 1) → ℕ)).mp hαt_in
      have hdiff_in : MvPowerSeries.monomial α_t (1 : K_Z) -
          ∑ i : Fin t.val, MvPowerSeries.C (c i) *
            MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i.val, lt_trans i.isLt t.isLt⟩)) (1 : K_Z) ∈ W_n := by
        rw [← Ideal.Quotient.eq]
        simpa only [mon, α_t, map_sum, map_mul] using hc
      have h0 := hdiff_in α_t hαt_lt
      rw [map_sub, MvPowerSeries.coeff_monomial, map_sum] at h0
      simp only [↓reduceIte] at h0
      have hsum0 : ∑ i : Fin t.val, MvPowerSeries.coeff α_t
          (MvPowerSeries.C (c i) *
            MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (L_list.get ⟨i.val, lt_trans i.isLt t.isLt⟩)) (1 : K_Z)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : Finsupp.equivFunOnFinite.symm (L_list.get ⟨i.val, lt_trans i.isLt t.isLt⟩) ≠ α_t := by
          intro heq'
          have hget : L_list.get ⟨i.val, lt_trans i.isLt t.isLt⟩ = L_list.get t := by
            change L_list[i.val]'(lt_trans i.isLt t.isLt) = L_list[t.val]'t.isLt
            ext j; exact congrArg (fun x : Fin (k' + 1) →₀ ℕ => x j) heq'
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hL_nodup) hget)
          dsimp only at this; omega
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h.symm hne), mul_zero]
      rw [hsum0, sub_zero] at h0
      exact one_ne_zero h0
  let chain : LTSeries (Submodule R_Z Q_pow) :=
    { length := L_list.length
      toFun := fun i => N i.val (Nat.le_of_lt_succ i.isLt)
      step := fun i => hN_strict i }
  have hlen_Q : (S_simp.card : ℕ∞) ≤ Module.length R_Z Q_pow := by
    rw [← hL_len, Module.length_eq_height]
    rw [Order.height]
    exact le_iSup₂_of_le chain (le_top : chain.last ≤ ⊤) le_rfl
  exact hlen_Q.trans (Module.length_le_of_surjective ψ hψ_surj)

end FormalFrameTaylorMap

/-! ### Section 4a: Macaulay Monomial Hilbert Polynomial for Homogeneous Ideals -/

section MacaulayHilbertPoly

variable {K : Type*} [Field K] {k : ℕ}

/-- The finite set of exponent tuples `α : Fin (k + 1) → ℕ` with `∑ i, α i = d`. -/
def degSimplex (k d : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (d + 1))).filter
    (fun a => ∑ i : Fin (k + 1), a i = d)

lemma mem_degSimplex (k d : ℕ) (a : Fin (k + 1) → ℕ) :
    a ∈ degSimplex k d ↔ ∑ i : Fin (k + 1), a i = d := by
  unfold degSimplex
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    rw [Finset.mem_range]
    have hle : a i ≤ d := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Exact stars-and-bars count: `|(degSimplex k d)| = Nat.choose (d + k) k`. -/
lemma card_degSimplex (k d : ℕ) : (degSimplex k d).card = Nat.choose (d + k) k := by
  induction k generalizing d with
  | zero =>
    have h1 : degSimplex 0 d = {fun _ => d} := by
      ext a; rw [mem_degSimplex, Finset.mem_singleton]
      constructor
      · intro h; ext i; fin_cases i; simpa using h
      · rintro rfl; simp
    rw [h1]; simp
  | succ k ih =>
    -- Partition `degSimplex (k + 1) d` by the value `j = a 0 ∈ Finset.range (d + 1)`.
    have hpart : (degSimplex (k + 1) d).card =
        ∑ j ∈ Finset.range (d + 1), (degSimplex k (d - j)).card := by
      have hbi : degSimplex (k + 1) d =
          (Finset.range (d + 1)).biUnion (fun j =>
            (degSimplex k (d - j)).image (fun b => Fin.cons j b)) := by
        ext a
        rw [mem_degSimplex, Finset.mem_biUnion]
        constructor
        · intro hsum
          have ha0 : a 0 ≤ d := by
            rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          refine ⟨a 0, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
          refine ⟨fun i => a i.succ, ?_, ?_⟩
          · rw [mem_degSimplex]
            rw [Fin.sum_univ_succ] at hsum; omega
          · ext i; refine Fin.cases rfl (fun _ => rfl) i
        · rintro ⟨j, hj, ha⟩
          rw [Finset.mem_range] at hj
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [mem_degSimplex] at hb
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          omega
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ ?_
        intro b₁ b₂ heq; ext i
        have := congrFun heq i.succ; simpa using this
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp ha₂
        have := congrFun heq 0; simp at this; exact hne this.symm
    rw [hpart]
    simp_rw [ih]
    -- `∑_{j=0}^d choose (d - j + k) k = ∑_{r=0}^d choose (r + k) k = choose (d + k + 1) (k + 1)`.
    have hrev : ∑ j ∈ Finset.range (d + 1), Nat.choose (d - j + k) k =
        ∑ r ∈ Finset.range (d + 1), Nat.choose (r + k) k := by
      refine Finset.sum_nbij (fun j => d - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨d - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro j _; rfl
    rw [hrev]
    -- Hockey-stick identity by induction on `d`!
    clear hpart hrev
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, ihd]
      have h1 : d + 1 + (k + 1) = (d + k + 1) + 1 := by omega
      have h2 : d + 1 + k = d + k + 1 := by omega
      have h3 : d + (k + 1) = d + k + 1 := by omega
      rw [h1, h2, h3]; rw [Nat.choose_succ_succ (d + k + 1) k, add_comm]

/-- Shifted simplex count: `|{α ∈ degSimplex k d | γ ≤ α}| = choose (d - ∑ γ + k) k` for `∑ γ ≤ d`. -/
lemma card_degSimplex_ge (k d : ℕ) (γ : Fin (k + 1) → ℕ) (hγ : ∑ i : Fin (k + 1), γ i ≤ d) :
    ((degSimplex k d).filter (fun a => ∀ i : Fin (k + 1), γ i ≤ a i)).card =
      Nat.choose (d - ∑ i : Fin (k + 1), γ i + k) k := by
  rw [← card_degSimplex k (d - ∑ i : Fin (k + 1), γ i)]
  refine Finset.card_bij (fun a _ => fun i => a i - γ i) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, mem_degSimplex] at ha
    rw [mem_degSimplex]
    have hadd : (∑ i : Fin (k + 1), (a i - γ i)) + (∑ i : Fin (k + 1), γ i) = d := by
      rw [← Finset.sum_add_distrib, ← ha.1]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ha.2 i)
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter] at ha₁ ha₂
    ext i
    have hi := congrFun heq i
    have h1 := ha₁.2 i; have h2 := ha₂.2 i
    omega
  · intro b hb
    rw [mem_degSimplex] at hb
    refine ⟨fun i => b i + γ i, ?_, by ext i; simp⟩
    rw [Finset.mem_filter, mem_degSimplex]
    refine ⟨?_, fun i => Nat.le_add_left _ _⟩
    rw [Finset.sum_add_distrib, hb]; omega

/-- Rational binomial polynomial `P(t) = ∏_{j=1}^k (t - c + j) / k!` such that
`P.eval (d : ℚ) = Nat.choose (d - c + k) k` for all `d ≥ c`. -/
def shiftedChoosePoly (k c : ℕ) : Polynomial ℚ :=
  ((k.factorial : ℚ)⁻¹) • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ))

lemma natDegree_shiftedChoosePoly (k c : ℕ) : (shiftedChoosePoly k c).natDegree = k := by
  unfold shiftedChoosePoly
  have hfact_ne : ((k.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hfact_ne]
  have hmon : (∏ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ))).Monic := by
    refine Polynomial.monic_prod_of_monic _ _ fun j _ => ?_
    have heq : Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℚ) - (c : ℚ)) := by
      rw [map_sub]; ring
    rw [heq]; exact Polynomial.monic_X_add_C _
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => by
    have heq : Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℚ) - (c : ℚ)) := by rw [map_sub]; ring
    rw [heq]; exact Polynomial.monic_X_add_C _)]
  have hdeg1 : ∀ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ)).natDegree = 1 := fun j _ => by
    have heq : Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℚ) - (c : ℚ)) := by rw [map_sub]; ring
    rw [heq]; exact Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl hdeg1]; simp

lemma coeff_shiftedChoosePoly_self (k c : ℕ) :
    (shiftedChoosePoly k c).coeff k = (k.factorial : ℚ)⁻¹ := by
  unfold shiftedChoosePoly
  rw [Polynomial.coeff_smul, smul_eq_mul]
  set Q : Polynomial ℚ := ∏ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ))
  have hmon : Q.Monic := by
    refine Polynomial.monic_prod_of_monic _ _ fun j _ => ?_
    have heq : Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ) =
        Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℚ) - (c : ℚ)) := by rw [map_sub]; ring
    rw [heq]; exact Polynomial.monic_X_add_C _
  have hdeg : Q.natDegree = k := by
    have h1 := natDegree_shiftedChoosePoly k c
    unfold shiftedChoosePoly at h1
    have hfact_ne : ((k.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rwa [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hfact_ne] at h1
  have hcoeff : Q.coeff k = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  rw [hcoeff, mul_one]

lemma eval_shiftedChoosePoly (k c d : ℕ) (hd : c ≤ d) :
    (shiftedChoosePoly k c).eval (d : ℚ) = (Nat.choose (d - c + k) k : ℚ) := by
  unfold shiftedChoosePoly
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  have hprod : ∏ j ∈ Finset.range k,
      (Polynomial.X - Polynomial.C (c : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ)).eval (d : ℚ) =
      ∏ j ∈ Finset.range k, (((d - c) + (j + 1) : ℕ) : ℚ) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast [hd]; ring
  rw [hprod]
  -- `∏_{j=0}^{k-1} (n + j + 1) = k! * choose (n + k) k` (induction on `k`!).
  set n : ℕ := d - c
  have hnat : ∏ j ∈ Finset.range k, (n + (j + 1)) = k.factorial * Nat.choose (n + k) k := by
    clear hprod
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      have hrec : (n + (k + 1)) * Nat.choose (n + k) k = (k + 1) * Nat.choose (n + (k + 1)) (k + 1) := by
        have h := Nat.add_one_mul_choose_eq (n + k) k
        have heq1 : n + k + 1 = n + (k + 1) := by omega
        rw [heq1] at h
        linarith
      calc k.factorial * Nat.choose (n + k) k * (n + (k + 1))
          = k.factorial * ((n + (k + 1)) * Nat.choose (n + k) k) := by ring
        _ = k.factorial * ((k + 1) * Nat.choose (n + (k + 1)) (k + 1)) := by rw [hrec]
        _ = (k + 1) * k.factorial * Nat.choose (n + (k + 1)) (k + 1) := by ring
  have hq : (∏ j ∈ Finset.range k, ((n + (j + 1) : ℕ) : ℚ)) =
      (k.factorial : ℚ) * (Nat.choose (n + k) k : ℚ) := by
    rw [← Nat.cast_prod, hnat, Nat.cast_mul]
  rw [hq]
  have hfact_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfact_ne]

/-- The `d`-th homogeneous Hilbert function `dim_K (S_d ⧸ (J ∩ S_d))` of an ideal `J` in
`MvPolynomial (Fin (k + 1)) K`. -/
def homogHilbFun (J : Ideal (MvPolynomial (Fin (k + 1)) K)) (d : ℕ) : ℕ :=
  let S_d := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d
  Module.finrank K (S_d ⧸ ((J.restrictScalars K).comap S_d.subtype))

/-- A homogeneous ideal `J ⊆ MvPolynomial (Fin (k + 1)) K` (closed under taking homogeneous components). -/
def IsHomogIdeal (J : Ideal (MvPolynomial (Fin (k + 1)) K)) : Prop :=
  ∀ f ∈ J, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ J

/-- Strict lex order on `Fin (k + 1) → ℕ`: `a < b` iff at the first index where `a i ≠ b i`, `a i < b i`. -/
def lexLt (a b : Fin (k + 1) → ℕ) : Prop :=
  toLex a < toLex b

/-- **Macaulay's Initial-Monomial Basis Theorem:**
For any homogeneous ideal `J` in `S = MvPolynomial (Fin (k + 1)) K`, let `LM(J)` be the set of
lex-leading exponent tuples of nonzero homogeneous elements of `J`. Then for every `d : ℕ`,
`homogHilbFun J d = |(degSimplex k d).filter (fun a => a ∉ LM(J))|`. -/
theorem homogHilbFun_eq_card_standard_monomials
    (J : Ideal (MvPolynomial (Fin (k + 1)) K)) :
    let LM : Set (Fin (k + 1) → ℕ) :=
      {a | ∃ f ∈ J, f ≠ 0 ∧ f.IsHomogeneous (∑ i, a i) ∧
        Finsupp.equivFunOnFinite.symm a ∈ f.support ∧
        ∀ β ∈ f.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a}
    ∀ d : ℕ, homogHilbFun J d = ((degSimplex k d).filter (fun a => a ∉ LM)).card := by
  intro LM d
  let S := MvPolynomial (Fin (k + 1)) K
  let S_d := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d
  let J_d : Submodule K S_d := (J.restrictScalars K).comap S_d.subtype
  let std : Finset (Fin (k + 1) → ℕ) := (degSimplex k d).filter (fun a => a ∉ LM)
  -- For any `a ∈ degSimplex k d`, the monomial `X^a` lies in `S_d`.
  let mkMon : {a : Fin (k + 1) → ℕ // a ∈ degSimplex k d} → S_d := fun a =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (1 : K), by
      have hsum : ∑ i : Fin (k + 1), a.1 i = d := (mem_degSimplex k d a.1).mp a.2
      rw [MvPolynomial.mem_homogeneousSubmodule]
      intro β hβ
      have hβα : β = Finsupp.equivFunOnFinite.symm a.1 := by
        rw [MvPolynomial.coeff_monomial] at hβ
        by_contra hne; simp [Ne.symm hne] at hβ
      subst hβα
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum⟩
  let v : std → (S_d ⧸ J_d) := fun a =>
    Submodule.Quotient.mk (mkMon ⟨a.1, (Finset.mem_filter.mp a.2).1⟩)
  -- 1. `v` is `K`-linearly independent!
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ a : std, c a ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    -- Lift `∑ a, c a • mkMon a` to `f ∈ S_d ∩ J`!
    let f_sub : S_d := ∑ a : std, c a • mkMon ⟨a.1, (Finset.mem_filter.mp a.2).1⟩
    have hf_in_J : f_sub.1 ∈ J := by
      have hmk0 : Submodule.Quotient.mk (p := J_d) f_sub = 0 := by
        change J_d.mkQ f_sub = 0
        simp only [f_sub, map_sum, map_smul]; exact hc
      exact (Submodule.Quotient.mk_eq_zero J_d).mp hmk0
    have hf_coeff : ∀ β : Fin (k + 1) →₀ ℕ,
        f_sub.1.coeff β = if h : (β : Fin (k + 1) → ℕ) ∈ std then c ⟨(β : Fin (k + 1) → ℕ), h⟩ else 0 := by
      intro β
      have hval : f_sub.1 = ∑ a : std, c a • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (1 : K) := by
        simp [f_sub, mkMon, Submodule.coe_sum, Submodule.coe_smul]
      rw [hval, MvPolynomial.coeff_sum]
      by_cases hβ : (β : Fin (k + 1) → ℕ) ∈ std
      · rw [dif_pos hβ, Finset.sum_eq_single (⟨(β : Fin (k + 1) → ℕ), hβ⟩ : std)]
        · have heq : Finsupp.equivFunOnFinite.symm (β : Fin (k + 1) → ℕ) = β := by ext i; rfl
          rw [MvPolynomial.coeff_smul, heq, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
        · intro a _ ha
          have hne_β : Finsupp.equivFunOnFinite.symm a.1 ≠ β := fun h => ha (Subtype.ext (by ext i; exact congrArg (fun x : Fin (k + 1) →₀ ℕ => x i) h))
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg hne_β, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hβ]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne_β : Finsupp.equivFunOnFinite.symm a.1 ≠ β := fun h => hβ (by
          have : (β : Fin (k + 1) → ℕ) = a.1 := by ext i; exact (congrArg (fun x : Fin (k + 1) →₀ ℕ => x i) h).symm
          rw [this]; exact a.2)
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg hne_β, smul_zero]
    have hf_ne : f_sub.1 ≠ 0 := by
      obtain ⟨a0, ha0⟩ := hex
      intro h0
      have := congrArg (fun p : S => p.coeff (Finsupp.equivFunOnFinite.symm a0.1)) h0
      rw [MvPolynomial.coeff_zero, hf_coeff] at this
      have hmem : ((Finsupp.equivFunOnFinite.symm a0.1 : Fin (k + 1) →₀ ℕ) : Fin (k + 1) → ℕ) ∈ std := a0.2
      rw [dif_pos hmem] at this
      exact ha0 this
    -- Take the lex-maximum `a_max` of `f_sub.1.support`!
    let supp_lex : Finset (Lex (Fin (k + 1) → ℕ)) :=
      f_sub.1.support.image (fun β : Fin (k + 1) →₀ ℕ => toLex (β : Fin (k + 1) → ℕ))
    have hsupp_ne : supp_lex.Nonempty := (MvPolynomial.support_nonempty.mpr hf_ne).image _
    let a_max : Fin (k + 1) → ℕ := ofLex (supp_lex.max' hsupp_ne)
    have ha_max_mem : toLex a_max ∈ supp_lex := Finset.max'_mem supp_lex hsupp_ne
    obtain ⟨β_max, hβ_supp, hβ_eq⟩ := Finset.mem_image.mp ha_max_mem
    have hβ_eq' : Finsupp.equivFunOnFinite.symm a_max = β_max := by
      ext i; exact (congrFun (congrArg ofLex hβ_eq) i).symm
    have ha_in_std : a_max ∈ std := by
      by_contra hnot
      have h0 : f_sub.1.coeff β_max = 0 := by
        rw [hf_coeff]
        have hnot' : (β_max : Fin (k + 1) → ℕ) ∉ std := by
          have : (β_max : Fin (k + 1) → ℕ) = a_max := congrArg ofLex hβ_eq
          rwa [this]
        rw [dif_neg hnot']
      exact (MvPolynomial.mem_support_iff.mp hβ_supp) h0
    have ha_in_LM : a_max ∈ LM := by
      refine ⟨f_sub.1, hf_in_J, hf_ne, ?_, hβ_eq' ▸ hβ_supp, ?_⟩
      · have hd_eq : ∑ i, a_max i = d := (mem_degSimplex k d a_max).mp (Finset.mem_filter.mp ha_in_std).1
        rw [hd_eq]; exact (MvPolynomial.mem_homogeneousSubmodule d f_sub.1).mp f_sub.2
      · intro β hβ
        exact Finset.le_max' supp_lex (toLex (β : Fin (k + 1) → ℕ)) (Finset.mem_image_of_mem _ hβ)
    exact (Finset.mem_filter.mp ha_in_std).2 ha_in_LM
  -- 2. `v` spans `S_d ⧸ J_d`!
  have hv_span : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective J_d x
    -- Strong induction on the number of elements `≤_lex` the lex-max of `f.1.support` in `degSimplex k d`!
    suffices h_ind : ∀ n : ℕ, ∀ f : S_d,
        ((degSimplex k d).filter (fun a => ∃ β ∈ f.1.support, toLex a ≤ toLex (β : Fin (k + 1) → ℕ))).card ≤ n →
        Submodule.Quotient.mk (p := J_d) f ∈ Submodule.span K (Set.range v) from
      h_ind (degSimplex k d).card f (Finset.card_le_card (Finset.filter_subset _ _))
    intro n
    induction n with
    | zero =>
      intro f hle
      have hf0 : f = 0 := by
        apply Subtype.ext
        by_contra hne
        obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hne
        have hβ_deg : (β : Fin (k + 1) → ℕ) ∈ degSimplex k d := by
          rw [mem_degSimplex]
          have hh := ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2) (MvPolynomial.mem_support_iff.mp hβ)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh
        have hmem : (β : Fin (k + 1) → ℕ) ∈
            (degSimplex k d).filter (fun a => ∃ β' ∈ f.1.support, toLex a ≤ toLex (β' : Fin (k + 1) → ℕ)) :=
          Finset.mem_filter.mpr ⟨hβ_deg, β, hβ, le_rfl⟩
        have hpos : 0 < ((degSimplex k d).filter (fun a => ∃ β' ∈ f.1.support, toLex a ≤ toLex (β' : Fin (k + 1) → ℕ))).card :=
          Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      rw [hf0, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
    | succ n ih =>
      intro f hle
      by_cases hf0 : f.1 = 0
      · have : f = 0 := Subtype.ext hf0
        rw [this, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
      · let supp_lex : Finset (Lex (Fin (k + 1) → ℕ)) :=
          f.1.support.image (fun β : Fin (k + 1) →₀ ℕ => toLex (β : Fin (k + 1) → ℕ))
        have hsupp_ne : supp_lex.Nonempty := (MvPolynomial.support_nonempty.mpr hf0).image _
        let a_max : Fin (k + 1) → ℕ := ofLex (supp_lex.max' hsupp_ne)
        have ha_max_mem : toLex a_max ∈ supp_lex := Finset.max'_mem supp_lex hsupp_ne
        obtain ⟨β_max, hβ_supp, hβ_eq⟩ := Finset.mem_image.mp ha_max_mem
        have hβ_eq' : Finsupp.equivFunOnFinite.symm a_max = β_max := by
          ext i; exact (congrFun (congrArg ofLex hβ_eq) i).symm
        have ha_deg : a_max ∈ degSimplex k d := by
          rw [mem_degSimplex]
          have hh := ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2) (MvPolynomial.mem_support_iff.mp hβ_supp)
          have : (β_max : Fin (k + 1) → ℕ) = a_max := congrArg ofLex hβ_eq
          rw [← this]; simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh
        -- Helper: subtracting a homogeneous element `h_sub : S_d` with `β_max` leading term strictly lowers the filter card!
        have hreduce : ∀ h_sub : S_d,
            h_sub.1.coeff β_max = f.1.coeff β_max →
            (∀ β ∈ h_sub.1.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a_max) →
            ((degSimplex k d).filter (fun a => ∃ β ∈ (f - h_sub).1.support, toLex a ≤ toLex (β : Fin (k + 1) → ℕ))).card ≤ n := by
          intro h_sub hcoeff_eq hle_max
          have hssub : (degSimplex k d).filter (fun a => ∃ β ∈ (f - h_sub).1.support, toLex a ≤ toLex (β : Fin (k + 1) → ℕ)) ⊂
              (degSimplex k d).filter (fun a => ∃ β ∈ f.1.support, toLex a ≤ toLex (β : Fin (k + 1) → ℕ)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun a ha => ?_, fun heq => ?_⟩
            · rw [Finset.mem_filter] at ha ⊢
              obtain ⟨β, hβ, haβ⟩ := ha.2
              have hβ_le : toLex (β : Fin (k + 1) → ℕ) ≤ toLex a_max := by
                rw [MvPolynomial.mem_support_iff, Submodule.coe_sub, MvPolynomial.coeff_sub] at hβ
                by_cases hfβ : f.1.coeff β ≠ 0
                · exact Finset.le_max' supp_lex (toLex (β : Fin (k + 1) → ℕ))
                    (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hfβ))
                · push Not at hfβ
                  have hhβ : h_sub.1.coeff β ≠ 0 := fun h => hβ (by rw [hfβ, h, sub_zero])
                  exact hle_max β (MvPolynomial.mem_support_iff.mpr hhβ)
              exact ⟨ha.1, β_max, hβ_supp, haβ.trans (hβ_le.trans (by rw [← hβ_eq]))⟩
            · have ha_in : a_max ∈ (degSimplex k d).filter (fun a => ∃ β ∈ f.1.support, toLex a ≤ toLex (β : Fin (k + 1) → ℕ)) :=
                Finset.mem_filter.mpr ⟨ha_deg, β_max, hβ_supp, by rw [← hβ_eq]⟩
              rw [← heq, Finset.mem_filter] at ha_in
              obtain ⟨β, hβ, haβ⟩ := ha_in.2
              have hβ_le : toLex (β : Fin (k + 1) → ℕ) ≤ toLex a_max := by
                rw [MvPolynomial.mem_support_iff, Submodule.coe_sub, MvPolynomial.coeff_sub] at hβ
                by_cases hfβ : f.1.coeff β ≠ 0
                · exact Finset.le_max' supp_lex (toLex (β : Fin (k + 1) → ℕ))
                    (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hfβ))
                · push Not at hfβ
                  have hhβ : h_sub.1.coeff β ≠ 0 := fun h => hβ (by rw [hfβ, h, sub_zero])
                  exact hle_max β (MvPolynomial.mem_support_iff.mpr hhβ)
              have hβ_eq_a : β = β_max := by
                have h1 : toLex (β : Fin (k + 1) → ℕ) = toLex a_max := le_antisymm hβ_le haβ
                rw [← hβ_eq']
                ext i; exact congrFun (congrArg ofLex h1) i
              rw [hβ_eq_a, MvPolynomial.mem_support_iff, Submodule.coe_sub, MvPolynomial.coeff_sub,
                hcoeff_eq, sub_self] at hβ
              exact hβ rfl
          have hlt := Finset.card_lt_card hssub
          omega
        by_cases hLM : a_max ∈ LM
        · obtain ⟨g, hgJ, _, hg_hom, hg_supp, hg_max⟩ := hLM
          have hgd : g ∈ S_d := by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            have hd_eq : ∑ i, a_max i = d := (mem_degSimplex k d a_max).mp ha_deg
            rwa [hd_eq] at hg_hom
          have hgc_ne : g.coeff β_max ≠ 0 := MvPolynomial.mem_support_iff.mp (hβ_eq' ▸ hg_supp)
          let c_sc : K := f.1.coeff β_max / g.coeff β_max
          let h_sub : S_d := c_sc • ⟨g, hgd⟩
          have hcoeff_eq : h_sub.1.coeff β_max = f.1.coeff β_max := by
            simp only [h_sub, Submodule.coe_smul, MvPolynomial.coeff_smul, smul_eq_mul, c_sc]
            exact div_mul_cancel₀ _ hgc_ne
          have hle_max : ∀ β ∈ h_sub.1.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a_max := by
            intro β hβ
            rw [MvPolynomial.mem_support_iff, Submodule.coe_smul, MvPolynomial.coeff_smul, smul_eq_mul] at hβ
            exact hg_max β (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hβ))
          have hih := ih (f - h_sub) (hreduce h_sub hcoeff_eq hle_max)
          have hmk_eq : Submodule.Quotient.mk (p := J_d) f = Submodule.Quotient.mk (p := J_d) (f - h_sub) := by
            change J_d.mkQ f = J_d.mkQ (f - h_sub)
            rw [map_sub, eq_sub_iff_add_eq, add_eq_left]
            exact (Submodule.Quotient.mk_eq_zero J_d).mpr (by change c_sc • g ∈ J; rw [← MvPolynomial.C_mul']; exact J.mul_mem_left _ hgJ)
          rw [hmk_eq]; exact hih
        · have ha_std : a_max ∈ std := Finset.mem_filter.mpr ⟨ha_deg, hLM⟩
          let h_sub : S_d := (f.1.coeff β_max) • mkMon ⟨a_max, ha_deg⟩
          have hcoeff_eq : h_sub.1.coeff β_max = f.1.coeff β_max := by
            simp only [h_sub, mkMon, Submodule.coe_smul, MvPolynomial.coeff_smul, hβ_eq',
              MvPolynomial.coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one]
          have hle_max : ∀ β ∈ h_sub.1.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a_max := by
            intro β hβ
            rw [MvPolynomial.mem_support_iff] at hβ
            simp only [h_sub, mkMon, Submodule.coe_smul, MvPolynomial.coeff_smul,
              hβ_eq', MvPolynomial.coeff_monomial, smul_eq_mul] at hβ
            have hβα : β = β_max := by by_contra hne; simp [Ne.symm hne] at hβ
            rw [hβα, hβ_eq]
          have hih := ih (f - h_sub) (hreduce h_sub hcoeff_eq hle_max)
          have hsplit : Submodule.Quotient.mk (p := J_d) f =
              Submodule.Quotient.mk (p := J_d) (f - h_sub) + (f.1.coeff β_max) • v ⟨a_max, ha_std⟩ := by
            change J_d.mkQ f = J_d.mkQ (f - h_sub) + (f.1.coeff β_max) • J_d.mkQ (mkMon ⟨a_max, ha_deg⟩)
            rw [map_sub, ← map_smul, sub_add_cancel]
          rw [hsplit]
          exact Submodule.add_mem _ hih (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a_max, ha_std⟩, rfl⟩))
  -- Combine linear independence and spanning!
  have hfr := finrank_span_eq_card hv_li
  rw [hv_span, finrank_top, Fintype.card_coe] at hfr
  exact hfr

/-- **Hilbert-Serre Polynomial Existence (`exists_hilbertPoly_homog`):**
For EVERY homogeneous ideal `J` in `S = MvPolynomial (Fin (k + 1)) K`, there exist a rational
polynomial `P : Polynomial ℚ` with `P.natDegree ≤ k` and a threshold `d₀ : ℕ` such that
`(homogHilbFun J d : ℚ) = P.eval (d : ℚ)` for all `d ≥ d₀`. -/
theorem exists_hilbertPoly_homog
    (J : Ideal (MvPolynomial (Fin (k + 1)) K)) :
    ∃ (P : Polynomial ℚ) (d₀ : ℕ), P.natDegree ≤ k ∧
      ∀ d ≥ d₀, (homogHilbFun J d : ℚ) = P.eval (d : ℚ) := by
  let S := MvPolynomial (Fin (k + 1)) K
  let LM : Set (Fin (k + 1) → ℕ) :=
    {a | ∃ f ∈ J, f ≠ 0 ∧ f.IsHomogeneous (∑ i, a i) ∧
      Finsupp.equivFunOnFinite.symm a ∈ f.support ∧
      ∀ β ∈ f.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a}
  -- `LM` is upward-closed!
  have hLM_up : ∀ a ∈ LM, ∀ b : Fin (k + 1) → ℕ, (∀ i, a i ≤ b i) → b ∈ LM := by
    rintro a ⟨f, hfJ, hfne, hfhom, hfsupp, hfmax⟩ b hab
    let γ : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => b i - a i
    let g : S := f * MvPolynomial.monomial γ (1 : K)
    have hcoeff_g : ∀ β : Fin (k + 1) →₀ ℕ,
        g.coeff β = if γ ≤ β then f.coeff (β - γ) else 0 := by
      intro β
      simp only [g, MvPolynomial.coeff_mul_monomial', mul_one]
    have hadd_ab : Finsupp.equivFunOnFinite.symm a + γ = Finsupp.equivFunOnFinite.symm b := by
      ext i; simp only [γ, Finsupp.coe_add, Pi.add_apply]; exact Nat.add_sub_of_le (hab i)
    have hg_supp : Finsupp.equivFunOnFinite.symm b ∈ g.support := by
      rw [MvPolynomial.mem_support_iff, ← hadd_ab]
      simpa [g, MvPolynomial.coeff_mul_monomial] using MvPolynomial.mem_support_iff.mp hfsupp
    refine ⟨g, J.mul_mem_right _ hfJ, fun h0 => by rw [h0] at hg_supp; simp at hg_supp, ?_, hg_supp, ?_⟩
    · have hmon_hom : (MvPolynomial.monomial γ (1 : K)).IsHomogeneous (∑ i, (b i - a i)) := by
        intro β hβ
        have hβγ : β = γ := by
          rw [MvPolynomial.coeff_monomial] at hβ
          by_contra hne; simp [Ne.symm hne] at hβ
        subst hβγ; simp [γ, Finsupp.weight_apply, Finsupp.sum_fintype]
      have hsum_eq : (∑ i, a i) + (∑ i, (b i - a i)) = ∑ i, b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hab i)
      rw [← hsum_eq]
      exact hfhom.mul hmon_hom
    · intro β hβ
      rw [MvPolynomial.mem_support_iff, hcoeff_g] at hβ
      have hγβ : γ ≤ β := by by_contra hnot; exact hβ (if_neg hnot)
      rw [if_pos hγβ] at hβ
      have hle_a := hfmax (β - γ) (MvPolynomial.mem_support_iff.mpr hβ)
      -- Adding `γ` preserves `toLex` order!
      have hβ_eq : (β : Fin (k + 1) → ℕ) = ((β - γ : Fin (k + 1) →₀ ℕ) : Fin (k + 1) → ℕ) + (γ : Fin (k + 1) → ℕ) := by
        ext i; simp only [Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply]; exact (Nat.sub_add_cancel (hγβ i)).symm
      have hb_eq : b = a + (γ : Fin (k + 1) → ℕ) := by
        ext i; simp only [Pi.add_apply, γ]; exact (Nat.add_sub_of_le (hab i)).symm
      rw [hβ_eq, hb_eq]
      rcases eq_or_lt_of_le hle_a with heq | hlt
      · have : ((β - γ : Fin (k + 1) →₀ ℕ) : Fin (k + 1) → ℕ) = a := congrArg ofLex heq
        rw [this]
      · refine le_of_lt ?_
        obtain ⟨i, hi_eq, hi_lt⟩ := hlt
        refine ⟨i, fun j hj => ?_, ?_⟩
        · change ((β - γ : Fin (k + 1) →₀ ℕ) j + γ j) = (a j + γ j)
          exact congrArg (· + γ j) (hi_eq j hj)
        · change ((β - γ : Fin (k + 1) →₀ ℕ) i + γ i) < (a i + γ i)
          exact Nat.add_lt_add_right hi_lt _
  -- By Noetherianity of `S`, the monomial ideal `M = span {X^a | a ∈ LM}` is finitely generated by `B ⊆ LM`!
  let S_set : Set S := {p | ∃ a ∈ LM, p = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : K)}
  let M_id : Ideal S := Ideal.span S_set
  obtain ⟨T0, hT0_span⟩ := IsNoetherian.noetherian M_id
  have hT0_fin : ∀ g ∈ T0, ∃ F : Finset S, (↑F : Set S) ⊆ S_set ∧ g ∈ Ideal.span (↑F : Set S) := fun g hg =>
    Submodule.mem_span_finite_of_mem_span (by change g ∈ M_id; rw [← hT0_span]; exact Submodule.subset_span hg)
  choose F_fin hF_sub hF_mem using hT0_fin
  let T_gen : Finset S := T0.attach.biUnion fun g => F_fin g.1 g.2
  have hT_sub : (↑T_gen : Set S) ⊆ S_set := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨g, _, hpg⟩ := hp
    exact hF_sub g.1 g.2 hpg
  have hT_span : Ideal.span (↑T_gen : Set S) = M_id := by
    apply le_antisymm
    · exact Ideal.span_mono hT_sub
    · rw [← hT0_span, Ideal.span_le]
      intro g hg
      exact Ideal.span_mono (by
        intro p hp
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hp⟩)) (hF_mem g hg)
  have hT_ex : ∀ p ∈ T_gen, ∃ a ∈ LM, p = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : K) :=
    fun p hp => hT_sub hp
  choose genA hgenA_LM hgenA_eq using hT_ex
  let B_fin : Finset (Fin (k + 1) → ℕ) := T_gen.attach.image fun p => genA p.1 p.2
  have hB_iff : ∀ a : Fin (k + 1) → ℕ, a ∈ LM ↔ ∃ b ∈ B_fin, ∀ i, b i ≤ a i := by
    intro a
    constructor
    · intro ha
      have hmem : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : K) ∈ M_id :=
        Ideal.subset_span ⟨a, ha, rfl⟩
      rw [← hT_span] at hmem
      obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hmem
      have h1 := congrArg (fun p : S => p.coeff (Finsupp.equivFunOnFinite.symm a)) hc.symm
      rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_sum] at h1
      simp only [smul_eq_mul] at h1
      have hex_p : ∃ p ∈ T_gen, (c p * p).coeff (Finsupp.equivFunOnFinite.symm a) ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finset.sum_eq_zero hall] at h1; exact one_ne_zero h1
      obtain ⟨p, hp, hcp⟩ := hex_p
      rw [hgenA_eq p hp, MvPolynomial.coeff_mul_monomial'] at hcp
      have hle : Finsupp.equivFunOnFinite.symm (genA p hp) ≤ Finsupp.equivFunOnFinite.symm a := by
        by_contra hnot; exact hcp (if_neg hnot)
      exact ⟨genA p hp, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, fun i => hle i⟩
    · rintro ⟨b, hb, hba⟩
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hb
      exact hLM_up _ (hgenA_LM p hp) a hba
  -- Inclusion-exclusion over `U ⊆ B_fin`!
  let supU : Finset (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) := fun U i =>
    U.sup fun b => b i
  let d₀ : ℕ := B_fin.powerset.sup fun U => ∑ i : Fin (k + 1), supU U i
  let P : Polynomial ℚ :=
    ∑ U ∈ B_fin.powerset, ((-1 : ℚ) ^ U.card) • shiftedChoosePoly k (∑ i : Fin (k + 1), supU U i)
  refine ⟨P, d₀, ?_, ?_⟩
  · -- `P.natDegree ≤ k`.
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun U _ => ?_⟩
    exact (Polynomial.natDegree_smul_le _ _).trans (natDegree_shiftedChoosePoly k _).le
  · -- For all `d ≥ d₀`, `(homogHilbFun J d : ℚ) = P.eval (d : ℚ)` by inclusion-exclusion!
    intro d hd
    rw [homogHilbFun_eq_card_standard_monomials J d]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_smul, smul_eq_mul]
    have heval : ∀ U ∈ B_fin.powerset,
        (shiftedChoosePoly k (∑ i : Fin (k + 1), supU U i)).eval (d : ℚ) =
        (((degSimplex k d).filter (fun a => ∀ b ∈ U, ∀ i, b i ≤ a i)).card : ℚ) := by
      intro U hU
      have hle_d : ∑ i : Fin (k + 1), supU U i ≤ d :=
        (Finset.le_sup (f := fun U => ∑ i : Fin (k + 1), supU U i) hU).trans hd
      rw [eval_shiftedChoosePoly k _ d hle_d, ← card_degSimplex_ge k d (supU U) hle_d]
      congr 2
      ext a
      simp only [Finset.mem_filter, supU, Finset.sup_le_iff]
      exact ⟨fun ⟨ha, h⟩ => ⟨ha, fun b hb i => h i b hb⟩, fun ⟨ha, h⟩ => ⟨ha, fun i b hb => h b hb i⟩⟩
    rw [Finset.sum_congr rfl fun U hU => by rw [heval U hU]]
    -- Now prove the finite inclusion-exclusion identity on `degSimplex k d`!
    have hie : (((degSimplex k d).filter (fun a => a ∉ LM)).card : ℚ) =
        ∑ a ∈ degSimplex k d, ∑ U ∈ B_fin.powerset,
          if (∀ b ∈ U, ∀ i, b i ≤ a i) then (-1 : ℚ) ^ U.card else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      let hit : Finset (Fin (k + 1) → ℕ) := B_fin.filter (fun b => ∀ i, b i ≤ a i)
      have hsum_hit : ∑ U ∈ B_fin.powerset, (if (∀ b ∈ U, ∀ i, b i ≤ a i) then (-1 : ℚ) ^ U.card else 0) =
          ∑ U ∈ hit.powerset, (-1 : ℚ) ^ U.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, hit, Finset.subset_iff]
        exact ⟨fun ⟨h1, h2⟩ b hb => ⟨h1 hb, h2 b hb⟩,
               fun h => ⟨fun b hb => (h hb).1, fun b hb => (h hb).2⟩⟩
      rw [hsum_hit]
      -- `∑_{U ⊆ hit} (-1)^|U| = if hit = ∅ then 1 else 0`!
      have hpow_sum : ∑ U ∈ hit.powerset, (-1 : ℚ) ^ U.card = if hit = ∅ then 1 else 0 := by
        by_cases he : hit = ∅
        · rw [he]; simp
        · rw [if_neg he]
          obtain ⟨b0, hb0⟩ := Finset.nonempty_iff_ne_empty.mpr he
          let s := hit.erase b0
          have hhit : hit = insert b0 s := (Finset.insert_erase hb0).symm
          have hb0s : b0 ∉ s := Finset.notMem_erase b0 hit
          rw [hhit, Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
              have h1 : b0 ∉ U₁ := fun h => hb0s (Finset.mem_powerset.mp hU₁ h)
              have h2 : b0 ∉ U₂ := fun h => hb0s (Finset.mem_powerset.mp hU₂ h)
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun T => T.erase b0) heq)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun U hU => ?_
            have hb0U : b0 ∉ U := fun h => hb0s (Finset.mem_powerset.mp hU h)
            rw [Finset.card_insert_of_notMem hb0U, pow_succ]; ring
          · rw [Finset.disjoint_left]
            intro T hT1 hT2
            obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
            exact hb0s (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self b0 U))
      rw [hpow_sum]
      have hiff : a ∉ LM ↔ hit = ∅ := by
        rw [hB_iff a, Finset.eq_empty_iff_forall_notMem]
        simp [hit]
      by_cases h : a ∈ LM
      · have hne : hit ≠ ∅ := mt hiff.mpr (not_not.mpr h)
        simp [h, hne]
      · have he : hit = ∅ := hiff.mp h
        simp [h, he]
    rw [hie, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

end MacaulayHilbertPoly

/-! ### Section 4b: Hilbert Polynomial Algebra, Homogenization, Saturation & Unweighted Bézout -/

section UnweightedBezout

open scoped Pointwise

variable {K : Type*} [Field K]

/-- Two rational polynomials agreeing at all sufficiently large natural numbers are equal. -/
lemma poly_eq_of_eventually_eval_eq (P₁ P₂ : Polynomial ℚ) (d₀ : ℕ)
    (h : ∀ d ≥ d₀, P₁.eval (d : ℚ) = P₂.eval (d : ℚ)) : P₁ = P₂ := by
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range ((P₁ - P₂).natDegree + 1)).image fun i => ((d₀ + i : ℕ) : ℚ)
  have hS_sub : ∀ x ∈ S, x ∈ (P₁ - P₂).roots := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      h (d₀ + i) (Nat.le_add_right _ _), sub_self]
  have hcard_le : S.card ≤ (P₁ - P₂).roots.card := by
    have hnd : S.val.Nodup := S.nodup
    have hsub_val : S.val ⊆ (P₁ - P₂).roots := fun x hx => hS_sub x hx
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub_val)
  have hcard_S : S.card = (P₁ - P₂).natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro i j hij
      have : d₀ + i = d₀ + j := Nat.cast_injective hij
      omega
  have hroots_le := Polynomial.card_roots' (P₁ - P₂)
  omega

/-- If `P : Polynomial ℚ` has `natDegree ≤ r` and `0 ≤ P.eval d` for all `d ≥ d₀`, then `0 ≤ P.coeff r`. -/
lemma poly_coeff_nonneg_of_eventually_nonneg (P : Polynomial ℚ) (r d₀ : ℕ)
    (hdeg : P.natDegree ≤ r) (hnn : ∀ d ≥ d₀, 0 ≤ P.eval (d : ℚ)) :
    0 ≤ P.coeff r := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -P.coeff r := neg_pos.mpr hlt
  let B : ℚ := ∑ j ∈ Finset.range r, |P.coeff j|
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (-P.coeff r))
  let d : ℕ := max (max d₀ 1) m
  have hd_ge_d0 : d₀ ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  have hd_ge_1 : 1 ≤ d := (le_max_right _ _).trans (le_max_left _ _)
  have hd_ge_m : m ≤ d := le_max_right _ _
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd_ge_1q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_ge_1
  have heval : P.eval (d : ℚ) = P.coeff r * (d : ℚ) ^ r + ∑ j ∈ Finset.range r, P.coeff j * (d : ℚ) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm]
  have hsum_le : ∑ j ∈ Finset.range r, P.coeff j * (d : ℚ) ^ j ≤ B * (d : ℚ) ^ (r - 1) := by
    rcases r with _ | r'
    · simp [B]
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : P.coeff j * (d : ℚ) ^ j ≤ |P.coeff j| * (d : ℚ) ^ j :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hd_pos.le _)
      have h2 : |P.coeff j| * (d : ℚ) ^ j ≤ |P.coeff j| * (d : ℚ) ^ r' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd_ge_1q hj_le) (abs_nonneg _)
      exact h1.trans h2
  have hneg : P.eval (d : ℚ) < 0 := by
    rw [heval]
    rcases r with _ | r'
    · simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hlt
    · have hpow_pos : (0 : ℚ) < (d : ℚ) ^ r' := pow_pos hd_pos r'
      have hB_lt : B < (-P.coeff (r' + 1)) * (d : ℚ) := by
        have hdm : B / (-P.coeff (r' + 1)) < (d : ℚ) := hm.trans_le (by exact_mod_cast hd_ge_m)
        exact ((div_lt_iff₀ hpos).mp hdm).trans_eq (mul_comm _ _)
      have h1 : P.coeff (r' + 1) * (d : ℚ) ^ (r' + 1) + B * (d : ℚ) ^ r' =
          (B - (-P.coeff (r' + 1)) * (d : ℚ)) * (d : ℚ) ^ r' := by
        rw [pow_succ]; ring
      have h2 : (B - (-P.coeff (r' + 1)) * (d : ℚ)) * (d : ℚ) ^ r' < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hB_lt) hpow_pos
      simp only [Nat.add_sub_cancel] at hsum_le
      linarith
  linarith [hnn d hd_ge_d0]

/-- Finite-difference leading-term identity for `P(t) - P(t - D₀)`. -/
lemma poly_sub_comp_X_sub_C (P : Polynomial ℚ) (r D₀ : ℕ) (hdeg : P.natDegree ≤ r) :
    (∀ j ≥ r, (P - P.comp (Polynomial.X - Polynomial.C (D₀ : ℚ))).coeff j = 0) ∧
    (1 ≤ r → (P - P.comp (Polynomial.X - Polynomial.C (D₀ : ℚ))).coeff (r - 1) =
      (r : ℚ) * (D₀ : ℚ) * P.coeff r) := by
  have hmono : ∀ i : ℕ,
      (∀ j ≥ i, (Polynomial.X ^ i - (Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i).coeff j = 0) ∧
      (1 ≤ i → (Polynomial.X ^ i - (Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i).coeff (i - 1) =
        (i : ℚ) * (D₀ : ℚ)) := by
    intro i
    have hexp : (Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i =
        ∑ m ∈ Finset.range (i + 1),
          Polynomial.C ((i.choose m : ℚ) * (-(D₀ : ℚ)) ^ (i - m)) * Polynomial.X ^ m := by
      have h1 : Polynomial.X - Polynomial.C (D₀ : ℚ) = Polynomial.X + Polynomial.C (-(D₀ : ℚ)) := by
        rw [map_neg]; ring
      rw [h1, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
      ring
    have hcoeff_exp : ∀ j : ℕ, ((Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i).coeff j =
        if j ≤ i then (i.choose j : ℚ) * (-(D₀ : ℚ)) ^ (i - j) else 0 := by
      intro j
      rw [hexp, Polynomial.finset_sum_coeff]
      by_cases hji : j ≤ i
      · rw [if_pos hji, Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro m _ hmj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hmj), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hji)) h
      · rw [if_neg hji]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmj : m ≠ j := by have := Finset.mem_range.mp hm; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hmj), mul_zero]
    constructor
    · intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hcoeff_exp]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · simp
      · have hne : j ≠ i := ne_of_gt hlt
        have hnotle : ¬ j ≤ i := not_le.mpr hlt
        simp [hne, hnotle]
    · intro hi1
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hcoeff_exp]
      have hne : i - 1 ≠ i := by omega
      have hle : i - 1 ≤ i := Nat.sub_le i 1
      have hsub : i - (i - 1) = 1 := by omega
      rw [if_neg hne, if_pos hle, hsub, pow_one]
      have hch : i.choose (i - 1) = i := by
        cases i with
        | zero => omega
        | succ n => simp [Nat.choose_succ_self_right]
      rw [hch]; ring
  have hP : P = ∑ i ∈ Finset.range (r + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  have hdiff : P - P.comp (Polynomial.X - Polynomial.C (D₀ : ℚ)) =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C (P.coeff i) * (Polynomial.X ^ i - (Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i) := by
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro j hj
    rw [hdiff, Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_C_mul]
    have hij : i ≤ j := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
    rw [(hmono i).1 j hij, mul_zero]
  · intro hr1
    rw [hdiff, Polynomial.finset_sum_coeff, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range r,
        (Polynomial.C (P.coeff i) * (Polynomial.X ^ i - (Polynomial.X - Polynomial.C (D₀ : ℚ)) ^ i)).coeff (r - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul]
      have hir : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
      rw [(hmono i).1 (r - 1) hir, mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, (hmono r).2 hr1]
    ring

/-- The unique Hilbert polynomial of a homogeneous ideal `J ⊆ MvPolynomial (Fin (k + 1)) K`. -/
def hilbPoly {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) : Polynomial ℚ :=
  (exists_hilbertPoly_homog J).choose

lemma hilbPoly_natDegree_le {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) :
    (hilbPoly J).natDegree ≤ k :=
  (exists_hilbertPoly_homog J).choose_spec.choose_spec.1

lemma hilbPoly_eventually_eq {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (homogHilbFun J d : ℚ) = (hilbPoly J).eval (d : ℚ) :=
  ⟨(exists_hilbertPoly_homog J).choose_spec.choose,
   (exists_hilbertPoly_homog J).choose_spec.choose_spec.2⟩

lemma hilbPoly_eq_of_eventually_eq {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K))
    (P : Polynomial ℚ) (d₀ : ℕ) (h : ∀ d ≥ d₀, (homogHilbFun J d : ℚ) = P.eval (d : ℚ)) :
    hilbPoly J = P := by
  obtain ⟨d₁, hd₁⟩ := hilbPoly_eventually_eq J
  exact poly_eq_of_eventually_eval_eq (hilbPoly J) P (max d₀ d₁) fun d hd => by
    rw [← hd₁ d ((le_max_right _ _).trans hd), h d ((le_max_left _ _).trans hd)]

/-- For `J = ⊥`, `hilbPoly ⊥ = shiftedChoosePoly k 0`, with `natDegree = k` and `coeff k = 1 / k!`. -/
lemma hilbPoly_bot (k : ℕ) :
    hilbPoly (⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)) = shiftedChoosePoly k 0 := by
  refine hilbPoly_eq_of_eventually_eq ⊥ (shiftedChoosePoly k 0) 0 fun d _ => ?_
  rw [homogHilbFun_eq_card_standard_monomials, eval_shiftedChoosePoly k 0 d (Nat.zero_le d)]
  have hfilt : (degSimplex k d).filter (fun a => a ∉ {a | ∃ f ∈ (⊥ : Ideal (MvPolynomial (Fin (k + 1)) K)),
      f ≠ 0 ∧ f.IsHomogeneous (∑ i, a i) ∧
      Finsupp.equivFunOnFinite.symm a ∈ f.support ∧
      ∀ β ∈ f.support, toLex (β : Fin (k + 1) → ℕ) ≤ toLex a}) = degSimplex k d := by
    rw [Finset.filter_true_of_mem]
    rintro a _ ⟨f, hf, hne, _⟩
    exact hne (Ideal.mem_bot.mp hf)
  rw [hfilt, card_degSimplex]
  simp

/-- Monotonicity of `homogHilbFun` under ideal inclusion (3-line proof via Macaulay standard monomials). -/
lemma homogHilbFun_le_of_le {k : ℕ} {J₁ J₂ : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (hle : J₁ ≤ J₂) (d : ℕ) :
    homogHilbFun J₂ d ≤ homogHilbFun J₁ d := by
  rw [homogHilbFun_eq_card_standard_monomials J₂ d, homogHilbFun_eq_card_standard_monomials J₁ d]
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun h1 => ha.2 ?_⟩
  obtain ⟨f, hf1, hrest⟩ := h1
  exact ⟨f, hle hf1, hrest⟩

/-- Monotonicity of Hilbert polynomial degree and leading coefficient under ideal inclusion. -/
lemma hilbPoly_le_of_le {k r : ℕ} {J₁ J₂ : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (hle : J₁ ≤ J₂) (hdeg₁ : (hilbPoly J₁).natDegree ≤ r) :
    (hilbPoly J₂).natDegree ≤ r ∧ (hilbPoly J₂).coeff r ≤ (hilbPoly J₁).coeff r := by
  obtain ⟨d₁, hd₁⟩ := hilbPoly_eventually_eq J₁
  obtain ⟨d₂, hd₂⟩ := hilbPoly_eventually_eq J₂
  have hdiff_nn : ∀ d ≥ max d₁ d₂, 0 ≤ (hilbPoly J₁ - hilbPoly J₂).eval (d : ℚ) := by
    intro d hd
    rw [Polynomial.eval_sub, ← hd₁ d ((le_max_left _ _).trans hd), ← hd₂ d ((le_max_right _ _).trans hd)]
    have hle_d : homogHilbFun J₂ d ≤ homogHilbFun J₁ d := homogHilbFun_le_of_le hle d
    have : (homogHilbFun J₂ d : ℚ) ≤ (homogHilbFun J₁ d : ℚ) := by exact_mod_cast hle_d
    linarith
  have hJ2_nn : ∀ d ≥ d₂, 0 ≤ (hilbPoly J₂).eval (d : ℚ) := by
    intro d hd
    rw [← hd₂ d hd]; exact Nat.cast_nonneg _
  have hdeg₂ : (hilbPoly J₂).natDegree ≤ r := by
    by_contra hgt
    push Not at hgt
    set s := (hilbPoly J₂).natDegree
    have hs_gt : r < s := hgt
    have hdeg_diff : (hilbPoly J₁ - hilbPoly J₂).natDegree ≤ s :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg₁.trans hs_gt.le) le_rfl)
    have hcoeff_diff_nn : 0 ≤ (hilbPoly J₁ - hilbPoly J₂).coeff s :=
      poly_coeff_nonneg_of_eventually_nonneg _ s (max d₁ d₂) hdeg_diff hdiff_nn
    have hcoeff1_zero : (hilbPoly J₁).coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg₁.trans_lt hs_gt)
    have hcoeff2_nn : 0 ≤ (hilbPoly J₂).coeff s :=
      poly_coeff_nonneg_of_eventually_nonneg _ s d₂ le_rfl hJ2_nn
    rw [Polynomial.coeff_sub, hcoeff1_zero, zero_sub] at hcoeff_diff_nn
    have hcoeff2_zero : (hilbPoly J₂).coeff s = 0 := by linarith
    have hJ2_ne : hilbPoly J₂ ≠ 0 := by
      intro h0
      have hs0 : s = 0 := by dsimp only [s]; rw [h0, Polynomial.natDegree_zero]
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hJ2_ne hcoeff2_zero
  refine ⟨hdeg₂, ?_⟩
  have hdeg_diff : (hilbPoly J₁ - hilbPoly J₂).natDegree ≤ r :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg₁ hdeg₂)
  have hcoeff_nn := poly_coeff_nonneg_of_eventually_nonneg _ r (max d₁ d₂) hdeg_diff hdiff_nn
  rw [Polynomial.coeff_sub] at hcoeff_nn
  linarith

/-- `MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d` is finite-dimensional over `K`. -/
lemma finite_homogeneousSubmodule (k d : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d) := by
  let S_d := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d
  rw [Module.finite_def]
  let mkM : {a : Fin (k + 1) → ℕ // a ∈ degSimplex k d} → S_d := fun a =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (1 : K), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      intro β hβ
      have hβα : β = Finsupp.equivFunOnFinite.symm a.1 := by
        rw [MvPolynomial.coeff_monomial] at hβ; by_contra hne; simp [Ne.symm hne] at hβ
      subst hβα
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using (mem_degSimplex k d a.1).mp a.2⟩
  refine ⟨(degSimplex k d).attach.image mkM, ?_⟩
  rw [eq_top_iff]
  intro f _
  have hf_sum : f = ∑ β ∈ f.1.support.attach,
      (f.1.coeff β.1) • mkM ⟨(β.1 : Fin (k + 1) → ℕ), by
        rw [mem_degSimplex]
        have hh := ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2) (MvPolynomial.mem_support_iff.mp β.2)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [f.1.as_sum]
    rw [← Finset.sum_attach f.1.support]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [mkM, Submodule.coe_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    congr 2; ext i; rfl
  rw [hf_sum]
  refine Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩)


/-- Helper: `homogeneousComponent d (G * q) = G * homogeneousComponent (d - D₀) q` when `G` is
homogeneous of degree `D₀` and `D₀ ≤ d` (and `0` when `d < D₀`). -/
lemma homogeneousComponent_mul_of_isHomogeneous {k D₀ d : ℕ}
    {G q : MvPolynomial (Fin (k + 1)) K} (hG : G.IsHomogeneous D₀) :
    MvPolynomial.homogeneousComponent d (G * q) =
      if D₀ ≤ d then G * MvPolynomial.homogeneousComponent (d - D₀) q else 0 := by
  have hdeg_eq : ∀ γ : Fin (k + 1) →₀ ℕ,
      (Finsupp.degree γ : ℕ) = ∑ i : Fin (k + 1), γ i := fun γ => by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => Finsupp.notMem_support_iff.mp hx
  by_cases hd : D₀ ≤ d
  · rw [if_pos hd]
    ext β
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hβ
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hp1 : G.coeff p.1 = 0
      · simp [hp1]
      · have hp1_deg : ∑ i, p.1 i = D₀ := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG hp1
        have hβ_deg : ∑ i, β i = d := by rw [← hdeg_eq]; exact hβ
        have hp_sum : p.1 + p.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp2_deg : ∑ i, p.2 i = d - D₀ := by
          have htot : (∑ i, p.1 i) + (∑ i, p.2 i) = ∑ i, β i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [← hp_sum]; rfl
          omega
        have hp2_eq : Finsupp.degree p.2 = d - D₀ := by rw [hdeg_eq]; exact hp2_deg
        rw [if_pos hp2_eq]
    · symm
      have hprod_hom : (G * MvPolynomial.homogeneousComponent (d - D₀) q).IsHomogeneous d := by
        have h1 := hG.mul (MvPolynomial.homogeneousComponent_isHomogeneous (d - D₀) q)
        rwa [Nat.add_sub_cancel' hd] at h1
      by_contra hne
      have h1 : ∑ i, β i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hprod_hom hne
      exact hβ (by rw [hdeg_eq]; exact h1)
  · rw [if_neg hd]
    ext β
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hβ
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_cases hp1 : G.coeff p.1 = 0
      · simp [hp1]
      · exfalso
        have hp1_deg : ∑ i, p.1 i = D₀ := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG hp1
        have hβ_deg : ∑ i, β i = d := by rw [← hdeg_eq]; exact hβ
        have hp_sum : p.1 + p.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have htot : (∑ i, p.1 i) + (∑ i, p.2 i) = ∑ i, β i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← hp_sum]; rfl
        omega
    · rfl

/-- **Exact-sequence Hilbert function recursion for a homogeneous non-zerodivisor `G` of degree `D₀`:**
If `J` is homogeneous and `G` is homogeneous of degree `D₀` and a non-zerodivisor mod `J`, then
`homogHilbFun (J ⊔ Ideal.span {G}) d + homogHilbFun J (d - D₀) = homogHilbFun J d` for all `d ≥ D₀`. -/
lemma homogHilbFun_add_nzd {k : ℕ} {J : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (hJ_hom : IsHomogIdeal J) {G : MvPolynomial (Fin (k + 1)) K} {D₀ : ℕ}
    (hG_hom : G.IsHomogeneous D₀)
    (hG_nzd : ∀ f : MvPolynomial (Fin (k + 1)) K, G * f ∈ J → f ∈ J)
    {d : ℕ} (hd : D₀ ≤ d) :
    homogHilbFun (J ⊔ Ideal.span {G}) d + homogHilbFun J (d - D₀) = homogHilbFun J d := by
  let S := MvPolynomial (Fin (k + 1)) K
  let S_lo := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K (d - D₀)
  let S_hi := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d
  let J_lo : Submodule K S_lo := (J.restrictScalars K).comap S_lo.subtype
  let J_hi : Submodule K S_hi := (J.restrictScalars K).comap S_hi.subtype
  let JG_hi : Submodule K S_hi := ((J ⊔ Ideal.span {G}).restrictScalars K).comap S_hi.subtype
  haveI : Module.Finite K S_lo := finite_homogeneousSubmodule k (d - D₀)
  haveI : Module.Finite K S_hi := finite_homogeneousSubmodule k d
  haveI : Module.Finite K (S_lo ⧸ J_lo) := Module.Finite.of_surjective J_lo.mkQ (Submodule.mkQ_surjective _)
  haveI : Module.Finite K (S_hi ⧸ J_hi) := Module.Finite.of_surjective J_hi.mkQ (Submodule.mkQ_surjective _)
  have hsub : J_hi ≤ JG_hi := fun f hf => Ideal.mem_sup_left hf
  -- Multiplication by `G` as a `K`-linear map `S_lo →ₗ[K] S_hi`:
  let mulG_raw : S_lo →ₗ[K] S_hi :=
    { toFun := fun f => ⟨G * f.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hadd : D₀ + (d - D₀) = d := Nat.add_sub_cancel' hd
        rw [← hadd]
        exact hG_hom.mul ((MvPolynomial.mem_homogeneousSubmodule (d - D₀) f.1).mp f.2)⟩
      map_add' := fun f₁ f₂ => Subtype.ext (mul_add G f₁.1 f₂.1)
      map_smul' := fun c f => Subtype.ext (by
        change G * (c • f.1) = c • (G * f.1); rw [mul_smul_comm]) }
  -- Descend `J_hi.mkQ ∘ mulG_raw` to `μ : (S_lo ⧸ J_lo) →ₗ[K] (S_hi ⧸ J_hi)`:
  let μ : (S_lo ⧸ J_lo) →ₗ[K] (S_hi ⧸ J_hi) :=
    J_lo.liftQ (J_hi.mkQ.comp mulG_raw) fun f hf => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact J.mul_mem_left G hf
  -- `μ` is injective because `G` is a non-zerodivisor mod `J`!
  have hμ_inj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective J_lo x
    rw [LinearMap.mem_ker] at hx
    have hmem : G * f.1 ∈ J := (Submodule.Quotient.mk_eq_zero J_hi).mp hx
    exact (Submodule.Quotient.mk_eq_zero J_lo).mpr (hG_nzd f.1 hmem)
  -- `π : (S_hi ⧸ J_hi) →ₗ[K] (S_hi ⧸ JG_hi)` is surjective!
  let π : (S_hi ⧸ J_hi) →ₗ[K] (S_hi ⧸ JG_hi) := Submodule.factor hsub
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hsub
  -- `ker π = range μ`!
  have hker_eq : LinearMap.ker π = LinearMap.range μ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective J_hi x
      rw [LinearMap.mem_ker] at hx
      have hfJG : f.1 ∈ J ⊔ Ideal.span {G} := (Submodule.Quotient.mk_eq_zero JG_hi).mp hx
      rw [Submodule.mem_sup] at hfJG
      obtain ⟨j, hj, gG, hgG, hadd⟩ := hfJG
      rw [Ideal.mem_span_singleton] at hgG
      obtain ⟨q, rfl⟩ := hgG
      -- Take the `d`-th homogeneous component of `j + G * q = f.1`!
      have hf_hom : MvPolynomial.homogeneousComponent d f.1 = f.1 :=
        MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule d f.1).mp f.2)
      have hcomp_eq : MvPolynomial.homogeneousComponent d j +
          G * MvPolynomial.homogeneousComponent (d - D₀) q = f.1 := by
        rw [← hf_hom, ← hadd, map_add]
        congr 1
        rw [homogeneousComponent_mul_of_isHomogeneous hG_hom, if_pos hd]
      let q_lo : S_lo := ⟨MvPolynomial.homogeneousComponent (d - D₀) q,
        (MvPolynomial.mem_homogeneousSubmodule (d - D₀) _).mpr
          (MvPolynomial.homogeneousComponent_isHomogeneous (d - D₀) q)⟩
      refine ⟨Submodule.Quotient.mk q_lo, ?_⟩
      change Submodule.Quotient.mk (p := J_hi) (mulG_raw q_lo) = Submodule.Quotient.mk (p := J_hi) f
      rw [Submodule.Quotient.eq]
      change G * MvPolynomial.homogeneousComponent (d - D₀) q - f.1 ∈ J
      have hsub_eq : G * MvPolynomial.homogeneousComponent (d - D₀) q - f.1 =
          -MvPolynomial.homogeneousComponent d j := by rw [← hcomp_eq]; ring
      rw [hsub_eq]
      exact J.neg_mem (hJ_hom j hj d)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective J_lo x
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero JG_hi).mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨f.1, rfl⟩))
  -- Rank-nullity on `π` + injectivity of `μ`!
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hμ_inj] at hrn
  exact hrn

/-- **Hilbert polynomial drop under a homogeneous non-zerodivisor `G` of degree `D₀`:**
If `(hilbPoly J).natDegree ≤ r` with `1 ≤ r`, then
`(hilbPoly (J ⊔ Ideal.span {G})).natDegree ≤ r - 1` and
`(hilbPoly (J ⊔ Ideal.span {G})).coeff (r - 1) = r * D₀ * (hilbPoly J).coeff r`. -/
lemma hilbPoly_add_nzd {k r : ℕ} (hr : 1 ≤ r)
    {J : Ideal (MvPolynomial (Fin (k + 1)) K)} (hJ_hom : IsHomogIdeal J)
    (hdeg : (hilbPoly J).natDegree ≤ r)
    {G : MvPolynomial (Fin (k + 1)) K} {D₀ : ℕ}
    (hG_hom : G.IsHomogeneous D₀)
    (hG_nzd : ∀ f : MvPolynomial (Fin (k + 1)) K, G * f ∈ J → f ∈ J) :
    (hilbPoly (J ⊔ Ideal.span {G})).natDegree ≤ r - 1 ∧
    (hilbPoly (J ⊔ Ideal.span {G})).coeff (r - 1) = (r : ℚ) * (D₀ : ℚ) * (hilbPoly J).coeff r := by
  obtain ⟨d₀, hd₀⟩ := hilbPoly_eventually_eq J
  let Q : Polynomial ℚ := hilbPoly J - (hilbPoly J).comp (Polynomial.X - Polynomial.C (D₀ : ℚ))
  have hQ_eq : hilbPoly (J ⊔ Ideal.span {G}) = Q := by
    refine hilbPoly_eq_of_eventually_eq (J ⊔ Ideal.span {G}) Q (d₀ + D₀) fun d hd => ?_
    have hd_ge_D0 : D₀ ≤ d := by omega
    have hd_ge_d0 : d₀ ≤ d := by omega
    have hd_sub_ge : d₀ ≤ d - D₀ := by omega
    have hrec := homogHilbFun_add_nzd hJ_hom hG_hom hG_nzd hd_ge_D0
    have hrec_q : (homogHilbFun (J ⊔ Ideal.span {G}) d : ℚ) + (homogHilbFun J (d - D₀) : ℚ) =
        (homogHilbFun J d : ℚ) := by exact_mod_cast hrec
    rw [hd₀ d hd_ge_d0, hd₀ (d - D₀) hd_sub_ge] at hrec_q
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Nat.cast_sub hd_ge_D0]
    linarith
  rw [hQ_eq]
  obtain ⟨hzero, hcoeff⟩ := poly_sub_comp_X_sub_C (hilbPoly J) r D₀ hdeg
  refine ⟨?_, hcoeff hr⟩
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hzero j (by omega)

/-- **Homogeneous saturation `J : (G)^∞`:** preserves homogeneity, contains `J`, and makes `G` a
non-zerodivisor mod `satIdeal J G`. -/
def satIdeal {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) (G : MvPolynomial (Fin (k + 1)) K) :
    Ideal (MvPolynomial (Fin (k + 1)) K) where
  carrier := {F | ∃ t : ℕ, G ^ t * F ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro F₁ F₂ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    refine ⟨t₁ + t₂, ?_⟩
    have : G ^ (t₁ + t₂) * (F₁ + F₂) = G ^ t₂ * (G ^ t₁ * F₁) + G ^ t₁ * (G ^ t₂ * F₂) := by
      rw [pow_add]; ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ h₁) (J.mul_mem_left _ h₂)
  smul_mem' := by
    rintro H F ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change G ^ t * (H * F) ∈ J
    have : G ^ t * (H * F) = H * (G ^ t * F) := by ring
    rw [this]; exact J.mul_mem_left H ht

lemma le_satIdeal {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) (G : MvPolynomial (Fin (k + 1)) K) :
    J ≤ satIdeal J G := fun F hF => ⟨0, by simpa using hF⟩

lemma satIdeal_nzd {k : ℕ} (J : Ideal (MvPolynomial (Fin (k + 1)) K)) (G : MvPolynomial (Fin (k + 1)) K) :
    ∀ F, G * F ∈ satIdeal J G → F ∈ satIdeal J G := by
  rintro F ⟨t, ht⟩
  refine ⟨t + 1, ?_⟩
  have : G ^ (t + 1) * F = G ^ t * (G * F) := by rw [pow_succ]; ring
  rwa [this]

lemma isHomogIdeal_satIdeal {k D₀ : ℕ} {J : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (hJ_hom : IsHomogIdeal J) {G : MvPolynomial (Fin (k + 1)) K} (hG_hom : G.IsHomogeneous D₀) :
    IsHomogIdeal (satIdeal J G) := by
  rintro F ⟨t, ht⟩ d
  refine ⟨t, ?_⟩
  have hGt_hom : (G ^ t).IsHomogeneous (t * D₀) := by
    rw [mul_comm]; simpa [smul_eq_mul] using hG_hom.pow t
  -- `(G ^ t) * (homogeneousComponent d F) = homogeneousComponent (t * D₀ + d) (G ^ t * F) ∈ J`!
  have hcomp_eq : G ^ t * MvPolynomial.homogeneousComponent d F =
      MvPolynomial.homogeneousComponent (t * D₀ + d) (G ^ t * F) := by
    rw [homogeneousComponent_mul_of_isHomogeneous hGt_hom, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hcomp_eq]
  exact hJ_hom (G ^ t * F) ht (t * D₀ + d)

lemma isHomogIdeal_sup_singleton {k D₀ : ℕ} {J : Ideal (MvPolynomial (Fin (k + 1)) K)}
    (hJ_hom : IsHomogIdeal J) {G : MvPolynomial (Fin (k + 1)) K} (hG_hom : G.IsHomogeneous D₀) :
    IsHomogIdeal (J ⊔ Ideal.span {G}) := by
  intro F hF d
  rw [Submodule.mem_sup] at hF
  obtain ⟨j, hj, gG, hgG, rfl⟩ := hF
  rw [Ideal.mem_span_singleton] at hgG
  obtain ⟨q, rfl⟩ := hgG
  rw [map_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (hJ_hom j hj d)) (Ideal.mem_sup_right ?_)
  rw [homogeneousComponent_mul_of_isHomogeneous hG_hom]
  split_ifs
  · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · exact Ideal.zero_mem _

/-- Dehomogenization `S = K[Y_0, ..., Y_k] →ₐ[K] R = K[X_0, ..., X_{k-1}]` setting `Y_0 ↦ 1`, `Y_{i+1} ↦ X_i`. -/
def dehomog (k : ℕ) : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin k) K :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin k) K) fun i => MvPolynomial.X i)

/-- Homogenization of `g ∈ K[X_0, ..., X_{k-1}]` to degree `D₀` (`g.totalDegree ≤ D₀`). -/
def homogPoly {k : ℕ} (D₀ : ℕ) (g : MvPolynomial (Fin k) K) : MvPolynomial (Fin (k + 1)) K :=
  ∑ α ∈ g.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (Fin.cases (D₀ - ∑ i : Fin k, α i) fun i => α i))
    (g.coeff α)

lemma homogPoly_isHomogeneous {k : ℕ} (D₀ : ℕ) (g : MvPolynomial (Fin k) K)
    (hdeg : g.totalDegree ≤ D₀) :
    (homogPoly D₀ g).IsHomogeneous D₀ := by
  unfold homogPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  intro β hβ
  have hβα : β = Finsupp.equivFunOnFinite.symm (Fin.cases (D₀ - ∑ i : Fin k, α i) fun i => α i) := by
    rw [MvPolynomial.coeff_monomial] at hβ; by_contra hne; simp [Ne.symm hne] at hβ
  subst hβα
  have hα_le : ∑ i : Fin k, α i ≤ D₀ := by
    have h1 : α.sum (fun _ e => e) ≤ g.totalDegree := Finset.le_sup (f := fun s : Fin k →₀ ℕ => s.sum fun _ e => e) hα
    have h2 : α.sum (fun _ e => e) = ∑ i : Fin k, α i := by rw [Finsupp.sum_fintype]; simp
    omega
  have hsum : ∑ j : Fin (k + 1), (Fin.cases (D₀ - ∑ i : Fin k, α i) (fun i => α i) : Fin (k + 1) → ℕ) j = D₀ := by
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]; omega
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum

lemma dehomog_homogPoly {k : ℕ} (D₀ : ℕ) (g : MvPolynomial (Fin k) K) :
    dehomog k (homogPoly D₀ g) = g := by
  unfold homogPoly dehomog
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  have h0 : (Finsupp.equivFunOnFinite.symm (Fin.cases (D₀ - ∑ i : Fin k, α i) fun i => α i)) 0 = D₀ - ∑ i : Fin k, α i := rfl
  have hs : ∀ i : Fin k, (Finsupp.equivFunOnFinite.symm (Fin.cases (D₀ - ∑ i : Fin k, α i) fun i => α i)) i.succ = α i := fun _ => rfl
  simp only [h0, hs, Fin.cases_zero, Fin.cases_succ, one_pow, one_mul]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Algebra.smul_def]

/-- **Dehomogenization dimension bound:**
If `homogHilbFun J d ≤ M` for all `d ≥ d₀`, then `R ⧸ J.map (dehomog k)` is finite-dimensional over `K`
with `Module.finrank K (R ⧸ J.map (dehomog k)) ≤ M`. -/
lemma finrank_dehomog_le_of_homogHilbFun_le {k M d₀ : ℕ}
    (J : Ideal (MvPolynomial (Fin (k + 1)) K))
    (hbound : ∀ d ≥ d₀, homogHilbFun J d ≤ M) :
    Module.Finite K (MvPolynomial (Fin k) K ⧸ J.map (dehomog (K := K) k).toRingHom) ∧
    Module.finrank K (MvPolynomial (Fin k) K ⧸ J.map (dehomog (K := K) k).toRingHom) ≤ M := by
  let R := MvPolynomial (Fin k) K
  let J_aff : Ideal R := J.map (dehomog (K := K) k).toRingHom
  -- No `M + 1` elements of `R ⧸ J_aff` can be `K`-linearly independent!
  have hno_li : ∀ (v : Fin (M + 1) → (R ⧸ J_aff)), ¬ LinearIndependent K v := by
    intro v hv
    have hlift : ∀ i : Fin (M + 1), ∃ g : R, Ideal.Quotient.mk J_aff g = v i :=
      fun i => Ideal.Quotient.mk_surjective (v i)
    choose g hg using hlift
    let d : ℕ := max d₀ (Finset.univ.sup fun i : Fin (M + 1) => (g i).totalDegree)
    have hd_ge_d0 : d₀ ≤ d := le_max_left _ _
    let S_d := MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d
    let J_d : Submodule K S_d := (J.restrictScalars K).comap S_d.subtype
    let w : Fin (M + 1) → (S_d ⧸ J_d) := fun i =>
      Submodule.Quotient.mk ⟨homogPoly d (g i),
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (homogPoly_isHomogeneous d (g i) ((Finset.le_sup (f := fun i : Fin (M + 1) => (g i).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)))⟩
    have hw_li : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let F_sub : S_d := ∑ i : Fin (M + 1), c i • ⟨homogPoly d (g i),
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (homogPoly_isHomogeneous d (g i) ((Finset.le_sup (f := fun i : Fin (M + 1) => (g i).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)))⟩
      have hF_in_J : F_sub.1 ∈ J := by
        have hmk0 : J_d.mkQ F_sub = 0 := by
          simp only [F_sub, map_sum, map_smul]; exact hc
        exact (Submodule.Quotient.mk_eq_zero J_d).mp hmk0
      have hdehom : dehomog k F_sub.1 ∈ J_aff := Ideal.mem_map_of_mem _ hF_in_J
      have hdehom_eq : dehomog k F_sub.1 = ∑ i : Fin (M + 1), c i • g i := by
        have hval : F_sub.1 = ∑ i : Fin (M + 1), c i • homogPoly d (g i) := by
          simp [F_sub]
        rw [hval, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, dehomog_homogPoly]
      rw [hdehom_eq] at hdehom
      have hv_comb : ∑ i : Fin (M + 1), c i • v i = 0 := by
        have h0 : Ideal.Quotient.mk J_aff (∑ i : Fin (M + 1), c i • g i) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hdehom
        rw [map_sum] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ => by
          rw [← hg i]
          exact (map_smul (Ideal.Quotient.mkₐ K J_aff) (c i) (g i)).symm
      exact Fintype.linearIndependent_iff.mp hv c hv_comb
    haveI : Module.Finite K S_d := finite_homogeneousSubmodule k d
    haveI : Module.Finite K (S_d ⧸ J_d) := Module.Finite.of_surjective J_d.mkQ (Submodule.mkQ_surjective _)
    have hcard_le : M + 1 ≤ homogHilbFun J d := by
      have := hw_li.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      exact this
    have hleM := hbound d hd_ge_d0
    omega
  -- Find the maximal `r ≤ M` admitting a `K`-linearly independent `v : Fin r → (R ⧸ J_aff)`!
  have hex_max : ∃ r ≤ M, (∃ v : Fin r → (R ⧸ J_aff), LinearIndependent K v) ∧
      ¬ (∃ v : Fin (r + 1) → (R ⧸ J_aff), LinearIndependent K v) := by
    have hP : ∀ n : ℕ, (∃ v : Fin 0 → (R ⧸ J_aff), LinearIndependent K v) →
        ¬ (∃ v : Fin (n + 1) → (R ⧸ J_aff), LinearIndependent K v) →
        ∃ r ≤ n, (∃ v : Fin r → (R ⧸ J_aff), LinearIndependent K v) ∧
          ¬ (∃ v : Fin (r + 1) → (R ⧸ J_aff), LinearIndependent K v) := by
      intro n
      induction n with
      | zero => intro h0 h1; exact ⟨0, le_rfl, h0, h1⟩
      | succ n ih =>
        intro h0 hnot
        by_cases hmid : ∃ v : Fin (n + 1) → (R ⧸ J_aff), LinearIndependent K v
        · exact ⟨n + 1, le_rfl, hmid, hnot⟩
        · obtain ⟨r, hr, h1, h2⟩ := ih h0 hmid
          exact ⟨r, hr.trans (Nat.le_succ n), h1, h2⟩
    exact hP M ⟨Fin.elim0, linearIndependent_empty_type⟩ (fun ⟨v, hv⟩ => hno_li v hv)
  obtain ⟨r, hrM, ⟨v, hv_li⟩, hnot_succ⟩ := hex_max
  have hv_span : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_contra hx
    apply hnot_succ
    refine ⟨Fin.snoc v x, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra hne
      have hx_mem : x ∈ Submodule.span K (Set.range v) := by
        have hx_eq : x = (-(c (Fin.last r))⁻¹) • (∑ i : Fin r, c i.castSucc • v i) := by
          have h1 : c (Fin.last r) • x = -(∑ i : Fin r, c i.castSucc • v i) := eq_neg_of_add_eq_zero_right hc
          rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hx_eq]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact hx hx_mem
    rw [hlast, zero_smul, add_zero] at hc
    have hinit := Fintype.linearIndependent_iff.mp hv_li (fun i => c i.castSucc) hc
    intro j
    refine Fin.lastCases hlast (fun i => hinit i) j
  have hfin : Module.Finite K (R ⧸ J_aff) := by
    rw [Module.finite_def]
    refine ⟨Finset.univ.image v, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hv_span]
  refine ⟨hfin, ?_⟩
  have hfr := finrank_span_eq_card hv_li
  rw [hv_span, finrank_top, Fintype.card_fin] at hfr
  change Module.finrank K (R ⧸ J_aff) ≤ M
  omega
/-- **Infinite-field linear prime/subspace avoidance:**
Over an infinite field `K`, if `P_set` is a finite collection of `K`-subspaces of `V` and
`G_set ⊆ V` meets the complement of every `P ∈ P_set`, then there is a `K`-linear combination of
elements of `G_set` avoiding all `P ∈ P_set`. -/
lemma exists_linear_comb_notMem_subspaces {V : Type*} [AddCommGroup V] [Module K V] [Infinite K]
    (P_set : Finset (Submodule K V)) (G_set : Set V)
    (havoid : ∀ P ∈ P_set, ∃ g ∈ G_set, g ∉ P) :
    ∃ g ∈ Submodule.span K G_set, ∀ P ∈ P_set, g ∉ P := by
  induction P_set using Finset.induction with
  | empty => exact ⟨0, Submodule.zero_mem _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert P₀ S hP₀ ih =>
    obtain ⟨g₁, hg₁_span, hg₁_avoid⟩ := ih fun P hP => havoid P (Finset.mem_insert_of_mem hP)
    by_cases hg₁_P₀ : g₁ ∉ P₀
    · refine ⟨g₁, hg₁_span, fun P hP => ?_⟩
      rcases Finset.mem_insert.mp hP with rfl | hPS
      · exact hg₁_P₀
      · exact hg₁_avoid P hPS
    · push Not at hg₁_P₀
      obtain ⟨g₂, hg₂_G, hg₂_notP₀⟩ := havoid P₀ (Finset.mem_insert_self P₀ S)
      -- For each `P ∈ S`, there is at most one `c : K` with `g₁ + c • g₂ ∈ P`!
      have huniq : ∀ P ∈ S, ∀ c₁ c₂ : K, g₁ + c₁ • g₂ ∈ P → g₁ + c₂ • g₂ ∈ P → c₁ = c₂ := by
        intro P hP c₁ c₂ h1 h2
        by_contra hne
        have hsub : (c₁ - c₂) • g₂ ∈ P := by
          have : (c₁ - c₂) • g₂ = (g₁ + c₁ • g₂) - (g₁ + c₂ • g₂) := by rw [sub_smul]; abel
          rw [this]; exact P.sub_mem h1 h2
        have hg₂P : g₂ ∈ P := by
          have : g₂ = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • g₂) := by
            rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
          rw [this]; exact P.smul_mem _ hsub
        have hg₁P : g₁ ∈ P := by
          have : g₁ = (g₁ + c₁ • g₂) - c₁ • g₂ := by abel
          rw [this]; exact P.sub_mem h1 (P.smul_mem c₁ hg₂P)
        exact hg₁_avoid P hP hg₁P
      -- Collect the bad scalars (at most `|S| + 1` of them, including `0`)!
      let bad : Set K := {0} ∪ ⋃ P ∈ S, {c : K | g₁ + c • g₂ ∈ P}
      have hbad_fin : bad.Finite := by
        refine (Set.finite_singleton 0).union (S.finite_toSet.biUnion fun P hP => ?_)
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => huniq P hP c₁ c₂ hc₁ hc₂
      have hex_c : ∃ c : K, c ∉ bad := by
        by_contra hall
        push Not at hall
        have huniv : (Set.univ : Set K) ⊆ bad := fun c _ => hall c
        exact Set.infinite_univ (hbad_fin.subset huniv)
      obtain ⟨c, hc_notbad⟩ := hex_c
      have hc_ne : c ≠ 0 := fun h0 => hc_notbad (Or.inl h0)
      refine ⟨g₁ + c • g₂, Submodule.add_mem _ hg₁_span (Submodule.smul_mem _ c (Submodule.subset_span hg₂_G)), ?_⟩
      intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hPS
      · intro hmem
        have hcg₂ : c • g₂ ∈ P := by
          have : c • g₂ = (g₁ + c • g₂) - g₁ := by abel
          rw [this]; exact P.sub_mem hmem hg₁_P₀
        have hg₂P : g₂ ∈ P := by
          have : g₂ = c⁻¹ • (c • g₂) := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
          rw [this]; exact P.smul_mem _ hcg₂
        exact hg₂_notP₀ hg₂P
      · intro hmem
        exact hc_notbad (Or.inr (Set.mem_biUnion hPS hmem))

/-- **Localization length bound by global `K`-dimension:**
For any `K`-algebra `R`, ideal `J_aff : Ideal R` with `Module.Finite K (R ⧸ J_aff)`, and prime `𝔭`,
`Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ J_aff.map (algebraMap R _)) ≤ finrank K (R ⧸ J_aff)`. -/
lemma length_localization_le_finrank {R : Type*} [CommRing R] [Algebra K R]
    (J_aff 𝔭 : Ideal R) [𝔭.IsPrime] [Module.Finite K (R ⧸ J_aff)] :
    Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ J_aff.map (algebraMap R (Localization.AtPrime 𝔭))) ≤
      (Module.finrank K (R ⧸ J_aff) : ℕ∞) := by
  let A := Localization.AtPrime 𝔭
  let J_loc : Ideal A := J_aff.map (algebraMap R A)
  let Q_A := A ⧸ J_loc
  -- Canonical ring hom `R ⧸ J_aff →+* Q_A`:
  let φ : (R ⧸ J_aff) →+* Q_A :=
    Ideal.Quotient.lift J_aff ((Ideal.Quotient.mk J_loc).comp (algebraMap R A)) fun r hr => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hr
  -- Any strictly increasing chain `s` of `A`-submodules of `Q_A` pulls back to a strictly increasing
  -- chain of `K`-subspaces of `R ⧸ J_aff`!
  rw [Module.length_eq_height, Order.height]
  refine iSup₂_le fun s _ => ?_
  -- Map each `M : Submodule A Q_A` to `{x : R ⧸ J_aff | φ x ∈ M}` as a `K`-subspace!
  let pull : Submodule A Q_A → Submodule K (R ⧸ J_aff) := fun M =>
    { carrier := {x | φ x ∈ M}
      add_mem' := fun hx hy => by change φ (_ + _) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change φ 0 ∈ M; rw [map_zero]; exact M.zero_mem
      smul_mem' := fun c x hx => by
        change φ (c • x) ∈ M
        have hsm : φ (c • x) = algebraMap K A c • φ x := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          change φ (Ideal.Quotient.mk J_aff (c • r)) = algebraMap K A c • Ideal.Quotient.mk J_loc (algebraMap R A r)
          have h1 : φ (Ideal.Quotient.mk J_aff (c • r)) = Ideal.Quotient.mk J_loc (algebraMap R A (c • r)) := rfl
          rw [h1, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K R A, map_mul]
          rfl
        rw [hsm]; exact M.smul_mem _ hx }
  have hpull_strict : StrictMono (fun i => pull (s i)) := by
    intro i j hij
    have hle : pull (s i) ≤ pull (s j) := fun x hx => s.strictMono.monotone hij.le hx
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : s i ≠ s j := ne_of_lt (s.strictMono hij)
    have hex : ∃ y ∈ s j, y ∉ s i := by
      by_contra hall; push Not at hall
      exact hne (le_antisymm (s.strictMono.monotone hij.le) hall)
    obtain ⟨y, hyj, hyni⟩ := hex
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Localization.induction_on a ?_ hyj hyni
    intro ⟨r, u⟩ hyj hyni
    have hmul_eq : (algebraMap R A u.1) • Ideal.Quotient.mk J_loc (Localization.mk r u) =
        φ (Ideal.Quotient.mk J_aff r) := by
      change Ideal.Quotient.mk J_loc (algebraMap R A u.1 * Localization.mk r u) =
        Ideal.Quotient.mk J_loc (algebraMap R A r)
      congr 1
      rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']
    have hr_in_j : Ideal.Quotient.mk J_aff r ∈ pull (s j) := by
      change φ (Ideal.Quotient.mk J_aff r) ∈ s j
      rw [← hmul_eq]; exact (s j).smul_mem _ hyj
    have hr_in_i : Ideal.Quotient.mk J_aff r ∈ pull (s i) := (SetLike.ext_iff.mp heq _).mpr hr_in_j
    have hu_in_i : (algebraMap R A u.1) • Ideal.Quotient.mk J_loc (Localization.mk r u) ∈ s i := by
      rw [hmul_eq]; exact hr_in_i
    have hu_unit : IsUnit (algebraMap R A u.1) := IsLocalization.map_units A u
    obtain ⟨v, hv⟩ := hu_unit
    have hy_in_i : Ideal.Quotient.mk J_loc (Localization.mk r u) ∈ s i := by
      have : Ideal.Quotient.mk J_loc (Localization.mk r u) =
          (v⁻¹ : Aˣ).1 • ((algebraMap R A u.1) • Ideal.Quotient.mk J_loc (Localization.mk r u)) := by
        rw [smul_smul, ← hv]; simp
      rw [this]; exact (s i).smul_mem _ hu_in_i
    exact hyni hy_in_i
  -- A strictly increasing chain of length `s.length` in a finite-dimensional `K`-vector space has
  -- `s.length ≤ finrank K (R ⧸ J_aff)`!
  have hle_fin : s.length ≤ Module.finrank K (R ⧸ J_aff) := by
    have hstep : ∀ i : Fin (s.length + 1), i.1 ≤ Module.finrank K (pull (s i)) := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm' : m < s.length + 1 := Nat.lt_of_succ_lt hm
        have hlt : pull (s ⟨m, hm'⟩) < pull (s ⟨m + 1, hm⟩) :=
          hpull_strict (show (⟨m, hm'⟩ : Fin (s.length + 1)) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
        have hfr_lt := Submodule.finrank_lt_finrank_of_lt hlt
        have h1 := ih hm'
        dsimp only at h1 ⊢
        omega
    have hlast := hstep ⟨s.length, Nat.lt_succ_self _⟩
    dsimp only at hlast
    have htop := Submodule.finrank_le (pull (s ⟨s.length, Nat.lt_succ_self _⟩))
    omega
  exact_mod_cast hle_fin

/-- **Elementary `q^i / q^{i+1}` filtration length bound:**
In ANY commutative ring `A`, for `k ≥ 1`, `g : Fin k → A`, `q = Ideal.span (Set.range g)`, and `n : ℕ`:
`Module.length A (A ⧸ q ^ n) ≤ Nat.choose (n + k - 1) k * Module.length A (A ⧸ q)`. -/
lemma length_quot_pow_le_choose_mul {A : Type*} [CommRing A] {k : ℕ} (hk : 1 ≤ k)
    (g : Fin k → A) (n : ℕ) :
    let q : Ideal A := Ideal.span (Set.range g)
    Module.length A (A ⧸ q ^ n) ≤ (Nat.choose (n + k - 1) k : ℕ∞) * Module.length A (A ⧸ q) := by
  intro q
  induction n with
  | zero =>
    haveI : Subsingleton (A ⧸ q ^ 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have h0 : Module.length A (A ⧸ q ^ 0) = 0 := Module.length_eq_zero_iff.mpr inferInstance
    rw [h0]
    exact bot_le
  | succ n ih =>
    -- Short exact sequence: `0 → (q^n / q^{n+1}) → (A / q^{n+1}) → (A / q^n) → 0`!
    have hle_q : q ^ (n + 1) ≤ q ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    let π : (A ⧸ q ^ (n + 1)) →ₗ[A] (A ⧸ q ^ n) := Submodule.factor hle_q
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle_q
    have hlen_add : Module.length A (A ⧸ q ^ (n + 1)) =
        Module.length A (LinearMap.ker π) + Module.length A (A ⧸ q ^ n) := by
      have hex := Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
        (Submodule.injective_subtype _) hπ_surj (LinearMap.exact_subtype_ker_map π)
      exact hex
    -- Surjection `(degSimplex (k - 1) n → (A ⧸ q)) →ₗ[A] LinearMap.ker π`!
    -- For each `α ∈ degSimplex (k - 1) n`, define `m_α = ∏ j : Fin k, g j ^ (α ⟨j, _⟩) ∈ q ^ n`!
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    let monA : (Fin (k - 1 + 1) → ℕ) → A := fun α =>
      ∏ j : Fin k, g j ^ (α ⟨j.1, by omega⟩)
    have hmonA_mem : ∀ α ∈ degSimplex (k - 1) n, monA α ∈ q ^ n := by
      intro α hα
      have hsum : ∑ i : Fin (k - 1 + 1), α i = n := (mem_degSimplex (k - 1) n α).mp hα
      have hsum' : ∑ j : Fin k, α ⟨j.1, by omega⟩ = n := by
        rw [← hsum]
        refine Finset.sum_nbij (fun j : Fin k => (⟨j.1, by omega⟩ : Fin (k - 1 + 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [← hsum']
      have hprod_pow : ∀ (S_f : Finset (Fin k)),
          ∏ j ∈ S_f, g j ^ (α ⟨j.1, by omega⟩) ∈ q ^ (∑ j ∈ S_f, α ⟨j.1, by omega⟩) := by
        intro S_f
        induction S_f using Finset.induction with
        | empty => simp
        | insert j₀ S' hj₀ ihS =>
          rw [Finset.prod_insert hj₀, Finset.sum_insert hj₀, pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range.mpr ⟨j₀, rfl⟩)) _) ihS
      exact hprod_pow Finset.univ
    -- Map `v : degSimplex (k - 1) n → (A ⧸ q)` to `∑ α, lift(v α) * monA α` mod `q ^ (n + 1)`!
    let termMap : (α : degSimplex (k - 1) n) → (A ⧸ q) →ₗ[A] LinearMap.ker π := fun α =>
      q.liftQ
        ({ toFun := fun a =>
            ⟨Ideal.Quotient.mk (q ^ (n + 1)) (a * monA α.1), by
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk (q ^ n) (a * monA α.1) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact (q ^ n).mul_mem_left a (hmonA_mem α.1 α.2)⟩
           map_add' := fun a b => Subtype.ext (by simp [add_mul])
           map_smul' := fun r a => Subtype.ext (by
             change Ideal.Quotient.mk (q ^ (n + 1)) (r * a * monA α.1) =
               r • Ideal.Quotient.mk (q ^ (n + 1)) (a * monA α.1)
             rw [mul_assoc, map_mul]; rfl) } : A →ₗ[A] LinearMap.ker π)
        (fun a ha => by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          change Ideal.Quotient.mk (q ^ (n + 1)) (a * monA α.1) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
          exact Ideal.mul_mem_mul ha (hmonA_mem α.1 α.2))
    let Φ : (degSimplex (k - 1) n → (A ⧸ q)) →ₗ[A] LinearMap.ker π :=
      { toFun := fun v => ∑ α : degSimplex (k - 1) n, termMap α (v α)
        map_add' := fun v w => by simp [Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [Finset.smul_sum] }
    have hΦ_surj : Function.Surjective Φ := by
      intro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker] at hx
      have ha_mem : a ∈ q ^ n := (Ideal.Quotient.eq_zero_iff_mem).mp hx
      -- `q ^ n` is spanned by `{monA α | α ∈ degSimplex (k - 1) n}`!
      have hqn_le : ∀ m : ℕ, q ^ m ≤ Ideal.span ((degSimplex (k - 1) m).image monA : Set A) := by
        intro m
        induction m with
          | zero =>
            rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
            refine Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun _ => 0, ?_, ?_⟩))
            · rw [mem_degSimplex]; simp
            · simp [monA]
          | succ m ihm =>
            rw [pow_succ, Ideal.mul_le]
            intro r hr s hs
            have hr' := ihm hr
            refine Submodule.span_induction (p := fun r _ => r * s ∈ Ideal.span ((degSimplex (k - 1) (m + 1)).image monA : Set A)) ?_ ?_ ?_ ?_ hr'
            · intro y hy
              obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
              refine Submodule.span_induction (p := fun s _ => monA α * s ∈ Ideal.span ((degSimplex (k - 1) (m + 1)).image monA : Set A)) ?_ ?_ ?_ ?_ hs
              · rintro _ ⟨j, rfl⟩
                let α' : Fin (k - 1 + 1) → ℕ := Function.update α ⟨j.1, by omega⟩ (α ⟨j.1, by omega⟩ + 1)
                have hα'_mem : α' ∈ degSimplex (k - 1) (m + 1) := by
                  rw [mem_degSimplex]
                  have hα_sum := (mem_degSimplex (k - 1) m α).mp hα
                  rw [← hα_sum]
                  let j' : Fin (k - 1 + 1) := ⟨j.1, by omega⟩
                  rw [← Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j'),
                      ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j')]
                  have h1 : α' j' = α j' + 1 := Function.update_self j' _ α
                  have h2 : ∑ i ∈ Finset.univ.erase j', α' i = ∑ i ∈ Finset.univ.erase j', α i :=
                    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ α
                  rw [h1, h2]; omega
                have hmon_eq : monA α * g j = monA α' := by
                  simp only [monA]
                  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k => g i ^ α' ⟨i.1, by omega⟩) (Finset.mem_univ j),
                      ← Finset.mul_prod_erase Finset.univ (fun i : Fin k => g i ^ α ⟨i.1, by omega⟩) (Finset.mem_univ j)]
                  have h1 : α' ⟨j.1, by omega⟩ = α ⟨j.1, by omega⟩ + 1 := Function.update_self _ _ _
                  have h2 : ∀ i ∈ Finset.univ.erase j, α' ⟨i.1, by omega⟩ = α ⟨i.1, by omega⟩ := fun i hi => by
                    have hne : (⟨i.1, by omega⟩ : Fin (k - 1 + 1)) ≠ ⟨j.1, by omega⟩ := fun h =>
                      (Finset.ne_of_mem_erase hi) (Fin.ext (by simpa using congrArg Fin.val h))
                    exact Function.update_of_ne hne _ _
                  have hprod_eq : ∏ i ∈ Finset.univ.erase j, g i ^ α' ⟨i.1, by omega⟩ =
                      ∏ i ∈ Finset.univ.erase j, g i ^ α ⟨i.1, by omega⟩ :=
                    Finset.prod_congr rfl fun i hi => by rw [h2 i hi]
                  rw [h1, pow_succ, hprod_eq]
                  ring
                rw [hmon_eq]
                exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α', hα'_mem, rfl⟩))
              · rw [mul_zero]; exact Ideal.zero_mem _
              · intro s₁ s₂ _ _ h₁ h₂; rw [mul_add]; exact Ideal.add_mem _ h₁ h₂
              · intro c s₁ _ h₁; rw [smul_eq_mul, ← mul_assoc, mul_comm (monA α) c, mul_assoc]; exact Ideal.mul_mem_left _ c h₁
            · rw [zero_mul]; exact Ideal.zero_mem _
            · intro r₁ r₂ _ _ h₁ h₂; rw [add_mul]; exact Ideal.add_mem _ h₁ h₂
            · intro c r₁ _ h₁; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h₁
      have ha_span : a ∈ Ideal.span ((degSimplex (k - 1) n).image monA : Set A) := hqn_le n ha_mem
      -- Write `a = ∑ α ∈ degSimplex (k - 1) n, coeff α * monA α`!
      have hdecomp : ∃ coeff : degSimplex (k - 1) n → A,
          a = ∑ α : degSimplex (k - 1) n, coeff α * monA α.1 := by
        refine Submodule.span_induction (p := fun y _ => ∃ coeff : degSimplex (k - 1) n → A,
            y = ∑ α : degSimplex (k - 1) n, coeff α * monA α.1) ?_ ?_ ?_ ?_ ha_span
        · intro y hy
          obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          refine ⟨fun α => if α = ⟨α₀, hα₀⟩ then 1 else 0, ?_⟩
          simp
        · exact ⟨fun _ => 0, by simp⟩
        · rintro y₁ y₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨fun α => c₁ α + c₂ α, by simp [add_mul, Finset.sum_add_distrib]⟩
        · rintro r y _ ⟨c₁, rfl⟩
          exact ⟨fun α => r * c₁ α, by simp [smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
      obtain ⟨coeff, rfl⟩ := hdecomp
      refine ⟨fun α => Ideal.Quotient.mk q (coeff α), ?_⟩
      apply Subtype.ext
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, termMap]
      rw [map_sum]
      rfl
    -- Bound `Module.length A (LinearMap.ker π)` by `(degSimplex (k - 1) n).card * Module.length A (A ⧸ q)`!
    have hlen_ker : Module.length A (LinearMap.ker π) ≤
        ((degSimplex (k - 1) n).card : ℕ∞) * Module.length A (A ⧸ q) := by
      have h1 := Module.length_le_of_surjective Φ hΦ_surj
      have h2 : Module.length A (degSimplex (k - 1) n → (A ⧸ q)) =
          ((degSimplex (k - 1) n).card : ℕ∞) * Module.length A (A ⧸ q) := by
        rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact h1.trans_eq h2
    rw [hlen_add]
    have hcard_eq : (degSimplex (k - 1) n).card = Nat.choose (n + k - 1) (k - 1) := by
      rw [card_degSimplex]
      have : n + (k - 1) = n + k - 1 := by omega
      rw [this]
    rw [hcard_eq] at hlen_ker
    calc Module.length A (LinearMap.ker π) + Module.length A (A ⧸ q ^ n)
        ≤ (Nat.choose (n + k - 1) (k - 1) : ℕ∞) * Module.length A (A ⧸ q) +
          (Nat.choose (n + k - 1) k : ℕ∞) * Module.length A (A ⧸ q) := add_le_add hlen_ker ih
      _ = ((Nat.choose (n + k - 1) (k - 1) + Nat.choose (n + k - 1) k : ℕ) : ℕ∞) * Module.length A (A ⧸ q) := by
          rw [Nat.cast_add, add_mul]
      _ = (Nat.choose (n + 1 + k - 1) k : ℕ∞) * Module.length A (A ⧸ q) := by
          congr 2
          set N := n + k - 1
          set K1 := k - 1
          have hN : n + 1 + k - 1 = N + 1 := by omega
          have hK : k = K1 + 1 := by omega
          rw [hN, hK, Nat.choose_succ_succ, add_comm]

/-- The origin maximal ideal `𝔪₀ = (X_0, ..., X_{k-1})` in `MvPolynomial (Fin k) K`. -/
def originIdeal (K : Type*) [Field K] (k : ℕ) : Ideal (MvPolynomial (Fin k) K) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin k → MvPolynomial (Fin k) K))

/-- The origin ideal `originIdeal K k` is maximal (hence prime). -/
lemma originIdeal_isMaximal (k : ℕ) : (originIdeal K k).IsMaximal := by
  let ev0 : MvPolynomial (Fin k) K →+* K := MvPolynomial.eval 0
  have hker : RingHom.ker ev0 = originIdeal K k := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hsub : ∀ p : MvPolynomial (Fin k) K, p - MvPolynomial.C (ev0 p) ∈ originIdeal K k := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp [ev0]
        | add p q hp hq =>
          have : p + q - MvPolynomial.C (ev0 (p + q)) =
              (p - MvPolynomial.C (ev0 p)) + (q - MvPolynomial.C (ev0 q)) := by
            rw [map_add, map_add]; ring
          rw [this]; exact Ideal.add_mem _ hp hq
        | mul_X p i hp =>
          have h0 : ev0 (p * MvPolynomial.X i) = 0 := by simp [ev0]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)
      have h1 := hsub f
      rwa [hf, map_zero, sub_zero] at h1
    · rw [originIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]; simp [ev0]
  exact hker ▸ RingHom.ker_isMaximal_of_surjective ev0 fun c => ⟨MvPolynomial.C c, by simp [ev0]⟩

instance originIdeal_isPrime (k : ℕ) : (originIdeal K k).IsPrime :=
  (originIdeal_isMaximal (K := K) k).isPrime

/-- For any `j ≤ k`, the partial coordinate ideal `I_j = (X_0, ..., X_{j-1})` in `K[X_0, ..., X_{k-1}]`
is prime, and does not contain `X_j` (when `j < k`). -/
lemma partialCoordIdeal_isPrime (k j : ℕ) :
    let R := MvPolynomial (Fin k) K
    let I_j : Ideal R := Ideal.span (MvPolynomial.X '' {i : Fin k | i.1 < j})
    I_j.IsPrime ∧ (∀ h : j < k, MvPolynomial.X ⟨j, h⟩ ∉ I_j) := by
  intro R I_j
  let ev : R →+* MvPolynomial (Fin (k - j)) K :=
    (MvPolynomial.aeval (fun i : Fin k =>
      if h : i.1 < j then (0 : MvPolynomial (Fin (k - j)) K)
      else MvPolynomial.X ⟨i.1 - j, by omega⟩)).toRingHom
  let incl : MvPolynomial (Fin (k - j)) K →+* R :=
    (MvPolynomial.aeval (fun r : Fin (k - j) =>
      (MvPolynomial.X ⟨r.1 + j, by omega⟩ : R))).toRingHom
  have hker : RingHom.ker ev = I_j := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hsub : ∀ p : R, p - incl (ev p) ∈ I_j := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          have : incl (ev (MvPolynomial.C c)) = MvPolynomial.C c := by
            change MvPolynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.C c)) = MvPolynomial.C c
            simp
          rw [this, sub_self]; exact Ideal.zero_mem _
        | add p q hp hq =>
          have : p + q - incl (ev (p + q)) = (p - incl (ev p)) + (q - incl (ev q)) := by
            rw [map_add, map_add]; ring
          rw [this]; exact Ideal.add_mem _ hp hq
        | mul_X p i hp =>
          by_cases hij : i.1 < j
          · have h0 : ev (p * MvPolynomial.X i) = 0 := by
              rw [map_mul]
              have hXi : ev (MvPolynomial.X i) = 0 := by
                change MvPolynomial.aeval _ (MvPolynomial.X i) = 0
                rw [MvPolynomial.aeval_X, dif_pos hij]
              rw [hXi, mul_zero]
            rw [h0, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, hij, rfl⟩)
          · have hXi : incl (ev (MvPolynomial.X i)) = MvPolynomial.X i := by
              change MvPolynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.X i)) = MvPolynomial.X i
              rw [MvPolynomial.aeval_X, dif_neg hij, MvPolynomial.aeval_X]
              congr 1; ext; dsimp only; omega
            have hmul : p * MvPolynomial.X i - incl (ev (p * MvPolynomial.X i)) =
                (p - incl (ev p)) * MvPolynomial.X i := by
              rw [map_mul, map_mul, hXi]; ring
            rw [hmul]; exact Ideal.mul_mem_right _ _ hp
      have h1 := hsub f
      rwa [hf, map_zero, sub_zero] at h1
    · rw [Ideal.span_le]
      rintro _ ⟨i, hij, rfl⟩
      change MvPolynomial.aeval _ (MvPolynomial.X i) = 0
      have hij' : i.1 < j := hij
      rw [MvPolynomial.aeval_X, dif_pos hij']
  refine ⟨?_, ?_⟩
  · exact hker ▸ RingHom.ker_isPrime ev
  · intro hjk hmem
    have hmem' : MvPolynomial.X ⟨j, hjk⟩ ∈ RingHom.ker ev := hker.symm ▸ hmem
    rw [RingHom.mem_ker] at hmem'
    simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, dif_neg (lt_irrefl j)] at hmem'
    exact MvPolynomial.X_ne_zero _ hmem'

/-- **Regularity of `[X_0, ..., X_{k-1}]` in `A = K[X_0, ..., X_{k-1}]_{𝔪₀}`**, yielding
`(k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A)`. -/
lemma depth_origin_localization_ge (k : ℕ) :
    let A := Localization.AtPrime (originIdeal K k)
    (k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) := by
  intro A
  let R := MvPolynomial (Fin k) K
  let 𝔪₀ : Ideal R := originIdeal K k
  haveI : IsNoetherianRing R := inferInstance
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔪₀.primeCompl A inferInstance
  let xs : List A := List.ofFn fun i : Fin k => algebraMap R A (MvPolynomial.X i)
  have hxs_mem : ∀ r ∈ xs, r ∈ IsLocalRing.maximalIdeal A := by
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  -- Prove `IsRegular A xs` by `IsRegular.iff` / `isWeaklyRegular_iff_Fin`!
  have hxs_wreg : RingTheory.Sequence.IsWeaklyRegular A xs := by
    rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro i
    -- `xs.take i` generates `I_i · A` where `I_i = (X_0, ..., X_{i-1})` is prime in `R` with `I_i ≤ 𝔪₀` and `X_i ∉ I_i`!
    let j : ℕ := i.1
    have hjk : j < k := by simpa [xs] using i.2
    let I_j : Ideal R := Ideal.span (MvPolynomial.X '' {t : Fin k | t.1 < j})
    have ⟨hIj_prime, hXj_not⟩ := partialCoordIdeal_isPrime (K := K) k j
    have hIj_le : I_j ≤ 𝔪₀ := Ideal.span_mono (by rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩)
    have hIj_disj : Disjoint (𝔪₀.primeCompl : Set R) (I_j : Set R) :=
      Set.disjoint_left.mpr fun r hr hmem => hr (hIj_le hmem)
    haveI hIjA_prime : (I_j.map (algebraMap R A)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint 𝔪₀.primeCompl A I_j hIj_prime hIj_disj
    have hspan_eq : Ideal.ofList (xs.take i.1) = I_j.map (algebraMap R A) := by
      have hlist : Ideal.ofList (xs.take i.1) = Ideal.span {r | r ∈ xs.take i.1} := rfl
      rw [hlist, Ideal.map_span]
      congr 1
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · intro hr
        rw [List.mem_iff_getElem] at hr
        obtain ⟨n, hn, rfl⟩ := hr
        have hnj : n < j := by simp only [List.length_take, xs, List.length_ofFn] at hn; omega
        have hnk : n < k := hnj.trans hjk
        refine ⟨MvPolynomial.X ⟨n, hnk⟩, ⟨⟨n, hnk⟩, hnj, rfl⟩, ?_⟩
        simp [xs]
      · rintro ⟨_, ⟨t, htj, rfl⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨t.1, ?_, ?_⟩
        · simp only [List.length_take, xs, List.length_ofFn]; omega
        · simp [xs]
    have hXj_not_loc : algebraMap R A (MvPolynomial.X ⟨j, hjk⟩) ∉ I_j.map (algebraMap R A) := by
      intro hmem
      have hcomap : MvPolynomial.X ⟨j, hjk⟩ ∈ (I_j.map (algebraMap R A)).under R := Ideal.mem_comap.mpr hmem
      rw [IsLocalization.under_map_of_isPrime_disjoint 𝔪₀.primeCompl A hIj_prime hIj_disj] at hcomap
      exact hXj_not hjk hcomap
    -- Now show `IsSMulRegular (A ⧸ (Ideal.ofList (xs.take i.1) • ⊤)) xs[i]`!
    have hsmul_eq : (Ideal.ofList (xs.take i.1) • (⊤ : Submodule A A)) = I_j.map (algebraMap R A) := by
      rw [smul_eq_mul, Ideal.mul_top, hspan_eq]
    have hxi_eq : xs[i] = algebraMap R A (MvPolynomial.X ⟨j, hjk⟩) := by
      simp [xs, j]
    rw [hxi_eq]
    intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk (algebraMap R A (MvPolynomial.X ⟨j, hjk⟩) * a) =
      Submodule.Quotient.mk (algebraMap R A (MvPolynomial.X ⟨j, hjk⟩) * b) at hxy
    rw [Submodule.Quotient.eq] at hxy ⊢
    rw [hsmul_eq] at hxy ⊢
    have hmul : algebraMap R A (MvPolynomial.X ⟨j, hjk⟩) * (a - b) ∈ I_j.map (algebraMap R A) := by
      simpa [mul_sub] using hxy
    exact (hIjA_prime.mem_or_mem hmul).resolve_left hXj_not_loc
  have hxs_reg : RingTheory.Sequence.IsRegular A xs :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hxs_mem).mpr hxs_wreg
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  refine le_sSup ⟨xs, hxs_reg, hxs_mem, ?_⟩
  simp [xs]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- **Depth-guided extraction of a degree-`≤ D₀` regular sequence of length `k` inside `I`:**
Over an infinite field `K`, if `I = Ideal.span G_set` in `R = MvPolynomial (Fin k) K` has all
generators of `totalDegree ≤ D₀` and `𝔪₀ ∈ I.minimalPrimes`, then there exist `g : Fin k → R`
with `g i ∈ I`, `(g i).totalDegree ≤ D₀`, and `algebraMap R A ∘ g` an `A`-regular sequence
(where `A = Localization.AtPrime 𝔪₀`). -/
theorem exists_regular_seq_in_ideal_of_deg_le [Infinite K] {k : ℕ} (D₀ : ℕ)
    (I : Ideal (MvPolynomial (Fin k) K))
    (G_set : Set (MvPolynomial (Fin k) K))
    (hI_span : I = Ideal.span G_set)
    (hG_deg : ∀ g ∈ G_set, g.totalDegree ≤ D₀)
    (hmin : originIdeal K k ∈ I.minimalPrimes) :
    let R := MvPolynomial (Fin k) K
    let A := Localization.AtPrime (originIdeal K k)
    ∃ g : Fin k → R,
      (∀ i, g i ∈ I) ∧
      (∀ i, (g i).totalDegree ≤ D₀) ∧
      RingTheory.Sequence.IsRegular A (List.ofFn fun i : Fin k => algebraMap R A (g i)) := by
  intro R A
  let 𝔪₀ : Ideal R := originIdeal K k
  haveI : IsNoetherianRing R := inferInstance
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔪₀.primeCompl A inferInstance
  -- Inductively construct `j ≤ k` elements `g : Fin j → R` such that:
  -- (1) `g i ∈ I`, `(g i).totalDegree ≤ D₀`,
  -- (2) `algebraMap R A ∘ g` is `A`-regular,
  -- (3) `((k - j : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn (algebraMap R A ∘ g))))`!
  have hstep : ∀ j ≤ k, ∃ g : Fin j → R,
      (∀ i, g i ∈ I) ∧
      (∀ i, (g i).totalDegree ≤ D₀) ∧
      RingTheory.Sequence.IsRegular A (List.ofFn fun i : Fin j => algebraMap R A (g i)) ∧
      ((k - j : ℕ) : ℕ∞) ≤
        IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn fun i : Fin j => algebraMap R A (g i)))) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
      · rw [List.ofFn_zero]; exact RingTheory.Sequence.IsRegular.nil A A
      · have h0 : Ideal.ofList (List.ofFn fun i : Fin 0 => algebraMap R A (Fin.elim0 i)) = ⊥ := by
          rw [List.ofFn_zero, Ideal.ofList_nil]
        rw [Nat.sub_zero, h0]
        have e : (A ⧸ (⊥ : Ideal A)) ≃ₗ[A] A := Submodule.quotEquivOfEqBot (⊥ : Submodule A A) rfl
        rw [IsLocalRing.depth_eq_of_linearEquiv e]
        exact depth_origin_localization_ge (K := K) k
    | succ j ih =>
      obtain ⟨g_prev, hg_mem, hg_deg, hg_reg, hg_depth⟩ := ih (Nat.le_of_succ_le hj)
      let rs : List A := List.ofFn fun i : Fin j => algebraMap R A (g_prev i)
      let Q_j : Ideal A := Ideal.ofList rs
      let M_j := A ⧸ Q_j
      haveI : Module.Finite A M_j := Module.Finite.of_surjective (Ideal.Quotient.mkₐ A Q_j).toLinearMap Ideal.Quotient.mk_surjective
      -- Since `j < k`, `1 ≤ k - j ≤ depth M_j`, so `depth M_j ≠ 0`!
      have hdepth_pos : (1 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M_j) := by
        have h1 : (1 : ℕ∞) ≤ ((k - j : ℕ) : ℕ∞) := by exact_mod_cast (show 1 ≤ k - j by omega)
        exact h1.trans hg_depth
      have hdepth_ne0 : IsLocalRing.depth (ModuleCat.of A M_j) ≠ 0 := by
        intro h0; rw [h0] at hdepth_pos; exact absurd hdepth_pos (by decide)
      -- Therefore `IsLocalRing.maximalIdeal A ∉ associatedPrimes A M_j`!
      haveI hM_j_nt : Nontrivial M_j := by
        have h1 : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
        let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] M_j := Submodule.quotEquivOfEq _ _ h1
        haveI : Nontrivial (A ⧸ (Q_j • (⊤ : Submodule A A))) := hg_reg.quot_ofList_smul_nontrivial ⊤
        exact eQ.injective.nontrivial
      have hmax_not_ass : IsLocalRing.maximalIdeal A ∉ associatedPrimes A M_j := by
        intro hass
        obtain ⟨_, x, hx_rad⟩ := hass
        have hx_ne0 : x ≠ 0 := by
          intro hx0
          have htop : IsLocalRing.maximalIdeal A = ⊤ := by
            rw [hx_rad, hx0, Ideal.eq_top_iff_one]
            exact Ideal.le_radical (by simp [Submodule.mem_colon_singleton])
          exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top htop
        have hdepth_le0 : IsLocalRing.depth (ModuleCat.of A M_j) ≤ 0 := by
          rw [IsLocalRing.depth_eq_sSup_length_isRegular]
          refine sSup_le ?_
          rintro _ ⟨ts, hts_reg, hts_mem, rfl⟩
          cases ts with
          | nil => simp
          | cons r ts' =>
            exfalso
            have hr_max : r ∈ IsLocalRing.maximalIdeal A := hts_mem r List.mem_cons_self
            have hr_reg : IsSMulRegular M_j r := (RingTheory.Sequence.isRegular_cons_iff M_j r ts').mp hts_reg |>.1
            rw [hx_rad] at hr_max
            obtain ⟨t, ht⟩ := hr_max
            have hr_x : (r ^ t) • x = 0 := by simpa using Submodule.mem_colon_singleton.mp ht
            exact hx_ne0 ((hr_reg.pow t) (by change (r ^ t) • x = (r ^ t) • (0 : M_j); rw [hr_x, smul_zero]))
        exact hdepth_ne0 (le_antisymm hdepth_le0 bot_le)
      -- Every `𝔭 ∈ associatedPrimes A M_j` has `𝔭.comap (algebraMap R A) < 𝔪₀`, so `G_set ⊄ 𝔭.comap`!
      let P_fin : Finset (Ideal A) := (associatedPrimes.finite A M_j).toFinset
      let P_sub : Finset (Submodule K R) :=
        P_fin.image fun 𝔭 => (𝔭.comap (algebraMap R A)).restrictScalars K
      have havoid : ∀ P ∈ P_sub, ∃ f ∈ G_set, f ∉ P := by
        intro P hP
        obtain ⟨𝔭, h𝔭_fin, rfl⟩ := Finset.mem_image.mp hP
        have h𝔭_ass : 𝔭 ∈ associatedPrimes A M_j := (associatedPrimes.finite A M_j).mem_toFinset.mp h𝔭_fin
        have h𝔭_prime : 𝔭.IsPrime := h𝔭_ass.1
        have h𝔭_lt : 𝔭 < IsLocalRing.maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔭_prime.ne_top) (fun h => hmax_not_ass (h ▸ h𝔭_ass))
        let 𝔭R : Ideal R := 𝔭.comap (algebraMap R A)
        have h𝔭R_prime : 𝔭R.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
        have h𝔭R_lt : 𝔭R < 𝔪₀ := by
          have hle : 𝔭R ≤ 𝔪₀ := by
            intro r hr
            have h1 : r ∈ (IsLocalRing.maximalIdeal A).under R := Ideal.mem_comap.mpr (h𝔭_lt.le hr)
            rwa [Localization.AtPrime.under_maximalIdeal] at h1
          refine lt_of_le_of_ne hle fun heq => ?_
          have hmap_eq : 𝔭R.map (algebraMap R A) = 𝔭 := IsLocalization.map_comap 𝔪₀.primeCompl A 𝔭
          rw [heq, Localization.AtPrime.map_eq_maximalIdeal] at hmap_eq
          exact ne_of_lt h𝔭_lt hmap_eq.symm
        -- Since `𝔪₀ ∈ I.minimalPrimes` and `𝔭R < 𝔪₀`, `I ⊄ 𝔭R`, so `G_set ⊄ 𝔭R`!
        have hI_not_le : ¬ I ≤ 𝔭R := fun hIle =>
          not_le_of_gt h𝔭R_lt (hmin.2 ⟨h𝔭R_prime, hIle⟩ h𝔭R_lt.le)
        by_contra hall; push Not at hall
        apply hI_not_le
        rw [hI_span, Ideal.span_le]
        exact hall
      -- Apply infinite-field linear subspace avoidance!
      obtain ⟨g_new, hg_new_span, hg_new_avoid⟩ := exists_linear_comb_notMem_subspaces P_sub G_set havoid
      have hg_new_I : g_new ∈ I := by
        rw [hI_span]
        exact Submodule.span_induction (p := fun y _ => y ∈ Ideal.span G_set)
          (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
          (fun _ _ _ _ h1 h2 => Ideal.add_mem _ h1 h2)
          (fun c y _ h1 => by rw [← MvPolynomial.C_mul']; exact Ideal.mul_mem_left _ _ h1)
          hg_new_span
      have hg_new_deg : g_new.totalDegree ≤ D₀ :=
        Submodule.span_induction (p := fun y _ => y.totalDegree ≤ D₀)
          (fun y hy => hG_deg y hy) (by simp)
          (fun _ _ _ _ h1 h2 => (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2))
          (fun c y _ h1 => (MvPolynomial.totalDegree_smul_le c y).trans h1)
          hg_new_span
      -- `algebraMap R A g_new` avoids every `𝔭 ∈ associatedPrimes A M_j`, so it is `IsSMulRegular M_j`!
      have hg_new_reg : IsSMulRegular M_j (algebraMap R A g_new) := by
        have hnot_union : algebraMap R A g_new ∉ ⋃ 𝔭 ∈ associatedPrimes A M_j, (𝔭 : Set A) := by
          intro hmem
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨𝔭, h𝔭_ass, hmem_𝔭⟩ := hmem
          have h𝔭_fin : 𝔭 ∈ P_fin := (associatedPrimes.finite A M_j).mem_toFinset.mpr h𝔭_ass
          have hP_in : (𝔭.comap (algebraMap R A)).restrictScalars K ∈ P_sub :=
            Finset.mem_image.mpr ⟨𝔭, h𝔭_fin, rfl⟩
          exact hg_new_avoid _ hP_in hmem_𝔭
        rw [biUnion_associatedPrimes_eq_compl_regular A M_j] at hnot_union
        exact not_not.mp hnot_union
      -- Extend `g_prev` by `g_new` via `Fin.snoc`!
      let g_next : Fin (j + 1) → R := Fin.snoc g_prev g_new
      have hlist_next : List.ofFn (fun i : Fin (j + 1) => algebraMap R A (g_next i)) =
          rs ++ [algebraMap R A g_new] := by
        rw [List.ofFn_succ']
        simp [rs, g_next]
      have hreg_next : RingTheory.Sequence.IsRegular A (rs ++ [algebraMap R A g_new]) := by
        have hmem_max : ∀ r ∈ rs ++ [algebraMap R A g_new], r ∈ IsLocalRing.maximalIdeal A := by
          intro r hr
          rw [List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · rw [List.mem_ofFn] at hr
            obtain ⟨i, rfl⟩ := hr
            rw [← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ (hmin.1.2 (hg_mem i))
          · rw [← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ (hmin.1.2 hg_new_I)
        rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_max,
          RingTheory.Sequence.isWeaklyRegular_append_iff]
        refine ⟨hg_reg.1, ?_⟩
        rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
        have hsmul_Q : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
        let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] M_j := Submodule.quotEquivOfEq _ _ hsmul_Q
        intro x y hxy
        apply eQ.injective
        exact hg_new_reg (by dsimp only; rw [← eQ.map_smul, ← eQ.map_smul]; exact congrArg eQ hxy)
      -- Depth drops by at most 1 via the short exact sequence `0 → M_j --(g_new)--> M_j → M_{j+1} → 0`!
      let Q_next : Ideal A := Ideal.ofList (rs ++ [algebraMap R A g_new])
      let M_next := A ⧸ Q_next
      have hQ_next_eq : Q_next = Q_j ⊔ Ideal.span {algebraMap R A g_new} := by
        simp [Q_next, Q_j, Ideal.ofList_append, Ideal.ofList_singleton]
      have hdepth_next : ((k - (j + 1) : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M_next) := by
        have hS : (ModuleCat.smulShortComplex (ModuleCat.of A M_j) (algebraMap R A g_new)).ShortExact :=
          IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A M_j) hg_new_reg
        have hstep_d := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
          (ModuleCat.of A (Shrink (A ⧸ IsLocalRing.maximalIdeal A))) _ hS
        -- Identify `(M_j ⧸ (g_new • ⊤)) ≃ₗ[A] M_next` directly via `LinearEquiv.ofLinear`!
        let gA_new : A := algebraMap R A g_new
        let S_sub : Submodule A M_j := gA_new • (⊤ : Submodule A M_j)
        let fwd : (M_j ⧸ S_sub) →ₗ[A] M_next :=
          S_sub.liftQ (Submodule.factor (by rw [hQ_next_eq]; exact le_sup_left)) fun y hy => by
            obtain ⟨x, _, rfl⟩ := hy
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk Q_next (gA_new * a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, hQ_next_eq]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
        let bwd : M_next →ₗ[A] (M_j ⧸ S_sub) :=
          Q_next.liftQ (S_sub.mkQ.comp Q_j.mkQ) fun a ha => by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            rw [hQ_next_eq, Submodule.mem_sup] at ha
            obtain ⟨q1, hq1, q2, hq2, rfl⟩ := ha
            rw [Ideal.mem_span_singleton] at hq2
            obtain ⟨b, rfl⟩ := hq2
            have h1 : Q_j.mkQ (q1 + gA_new * b) = gA_new • Q_j.mkQ b := by
              change Ideal.Quotient.mk Q_j (q1 + gA_new * b) = Ideal.Quotient.mk Q_j (gA_new * b)
              rw [Ideal.Quotient.eq]; simp [hq1]
            rw [h1]
            exact ⟨Q_j.mkQ b, Submodule.mem_top, rfl⟩
        let e_iso : (M_j ⧸ S_sub) ≃ₗ[A] M_next := LinearEquiv.ofLinear fwd bwd
          (by ext; rfl)
          (by
            apply LinearMap.ext; intro y
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S_sub y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            rfl)
        have heq_depth : IsLocalRing.depth (ModuleCat.of A (M_j ⧸ S_sub)) =
            IsLocalRing.depth (ModuleCat.of A M_next) :=
          IsLocalRing.depth_eq_of_linearEquiv e_iso
        have hsub_le : ((k - (j + 1) : ℕ) : ℕ∞) ≤
            IsLocalRing.depth (ModuleCat.of A M_j) ⊓ (IsLocalRing.depth (ModuleCat.of A M_j) - 1) := by
          refine le_inf ?_ ?_
          · exact (Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.le_succ j) k)).trans hg_depth
          · have hsub_eq : ((k - (j + 1) : ℕ) : ℕ∞) = ((k - j : ℕ) : ℕ∞) - 1 := by
              have : k - (j + 1) = (k - j) - 1 := by omega
              rw [this, ENat.coe_sub]; simp
            rw [hsub_eq]
            exact tsub_le_tsub_right hg_depth 1
        exact hsub_le.trans (hstep_d.trans_eq heq_depth)
      refine ⟨g_next, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases (by simpa [g_next] using hg_new_I) (fun t => by simpa [g_next] using hg_mem t) i
      · intro i; refine Fin.lastCases (by simpa [g_next] using hg_new_deg) (fun t => by simpa [g_next] using hg_deg t) i
      · rwa [hlist_next]
      · rwa [hlist_next]
  obtain ⟨g, hg_mem, hg_deg, hg_reg, _⟩ := hstep k le_rfl
  exact ⟨g, hg_mem, hg_deg, hg_reg⟩

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- **Unweighted Affine Bézout Multiplicity Bound (`unweighted_bezout_multiplicity_le`):**
Over an infinite field `K`, if `I = Ideal.span G_set` in `R = MvPolynomial (Fin k) K` (`k ≥ 1`) has
all generators of `totalDegree ≤ D₀` (`D₀ ≥ 1`) and `𝔪₀ = (X_0, ..., X_{k-1}) ∈ I.minimalPrimes`,
then for EVERY `n : ℕ`:
`Module.length A (A ⧸ (I.map (algebraMap R A)) ^ n) ≤ ((Nat.choose (n + k - 1) k * D₀ ^ k : ℕ) : ℕ∞)`
where `A = Localization.AtPrime 𝔪₀`. -/
theorem unweighted_bezout_multiplicity_le [Infinite K] {k : ℕ} (hk : 1 ≤ k)
    (D₀ : ℕ) (hD₀ : 1 ≤ D₀)
    (I : Ideal (MvPolynomial (Fin k) K))
    (G_set : Set (MvPolynomial (Fin k) K))
    (hI_span : I = Ideal.span G_set)
    (hG_deg : ∀ g ∈ G_set, g.totalDegree ≤ D₀)
    (hmin : originIdeal K k ∈ I.minimalPrimes)
    (n : ℕ) :
    let R := MvPolynomial (Fin k) K
    let A := Localization.AtPrime (originIdeal K k)
    Module.length A (A ⧸ (I.map (algebraMap R A)) ^ n) ≤
      ((Nat.choose (n + k - 1) k * D₀ ^ k : ℕ) : ℕ∞) := by
  intro R A
  let 𝔪₀ : Ideal R := originIdeal K k
  obtain ⟨g, hg_I, hg_deg, hg_reg⟩ :=
    exists_regular_seq_in_ideal_of_deg_le D₀ I G_set hI_span hG_deg hmin
  let gA : Fin k → A := fun i => algebraMap R A (g i)
  let q : Ideal A := Ideal.span (Set.range gA)
  have hq_le_I : q ≤ I.map (algebraMap R A) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (hg_I i)
  -- Step 1: `length (A / I_loc^n) ≤ length (A / q^n) ≤ choose (n + k - 1) k * length (A / q)`!
  have hlen_I_le_q : Module.length A (A ⧸ (I.map (algebraMap R A)) ^ n) ≤
      Module.length A (A ⧸ q ^ n) :=
    Module.length_le_of_surjective (Submodule.factor (pow_le_pow_left' hq_le_I n))
      (Submodule.factor_surjective _)
  have hlen_qn := length_quot_pow_le_choose_mul hk gA n
  -- Step 2: Homogeneous saturation chain `J_0, ..., J_k` in `S = MvPolynomial (Fin (k + 1)) K`!
  let S := MvPolynomial (Fin (k + 1)) K
  let G : Fin k → S := fun i => homogPoly D₀ (g i)
  have hG_hom : ∀ i : Fin k, (G i).IsHomogeneous D₀ := fun i => homogPoly_isHomogeneous D₀ (g i) (hg_deg i)
  let Jseq : ℕ → Ideal S := fun j =>
    Nat.rec (⊥ : Ideal S) (fun r J_r =>
      if h : r < k then satIdeal J_r (G ⟨r, h⟩) ⊔ Ideal.span {G ⟨r, h⟩} else J_r) j
  -- Prove by induction on `j ≤ k` that:
  -- (a) `IsHomogIdeal (Jseq j)`
  -- (b) `(hilbPoly (Jseq j)).natDegree ≤ k - j` and `(hilbPoly (Jseq j)).coeff (k - j) ≤ (D₀ : ℚ)^j / (k - j)!`
  -- (c) `((Jseq j).map (dehomog k).toRingHom).map (algebraMap R A) = Ideal.ofList (List.ofFn fun i : Fin j => gA ⟨i.1, _⟩)`!
  have hchain : ∀ j (hj : j ≤ k),
      IsHomogIdeal (Jseq j) ∧
      (hilbPoly (Jseq j)).natDegree ≤ k - j ∧
      (hilbPoly (Jseq j)).coeff (k - j) ≤ ((D₀ : ℚ) ^ j) / (((k - j).factorial : ℕ) : ℚ) ∧
      ((Jseq j).map (dehomog (K := K) k).toRingHom).map (algebraMap R A) =
        Ideal.ofList ((List.ofFn gA).take j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun F hF d => by rw [Ideal.mem_bot.mp hF, map_zero]; exact Ideal.zero_mem _, ?_, ?_, ?_⟩
      · change (hilbPoly (⊥ : Ideal S)).natDegree ≤ k - 0
        rw [Nat.sub_zero, hilbPoly_bot, natDegree_shiftedChoosePoly]
      · change (hilbPoly (⊥ : Ideal S)).coeff (k - 0) ≤ ((D₀ : ℚ) ^ 0) / (((k - 0).factorial : ℕ) : ℚ)
        rw [Nat.sub_zero, hilbPoly_bot, coeff_shiftedChoosePoly_self, pow_zero, one_div]
      · change ((⊥ : Ideal S).map (dehomog (K := K) k).toRingHom).map (algebraMap R A) = Ideal.ofList ((List.ofFn gA).take 0)
        simp
    | succ j ih =>
      obtain ⟨hJ_hom, hdeg_j, hcoeff_j, hloc_j⟩ := ih (Nat.le_of_succ_le hj)
      have hjk : j < k := hj
      have hJseq_succ : Jseq (j + 1) = satIdeal (Jseq j) (G ⟨j, hjk⟩) ⊔ Ideal.span {G ⟨j, hjk⟩} := by
        change (if h : j < k then satIdeal (Jseq j) (G ⟨j, h⟩) ⊔ Ideal.span {G ⟨j, h⟩} else Jseq j) = _
        rw [dif_pos hjk]
      rw [hJseq_succ]
      let J' := satIdeal (Jseq j) (G ⟨j, hjk⟩)
      have hJ'_hom : IsHomogIdeal J' := isHomogIdeal_satIdeal hJ_hom (hG_hom ⟨j, hjk⟩)
      have hJ'_le : Jseq j ≤ J' := le_satIdeal _ _
      have ⟨hdeg_J', hcoeff_J'⟩ := hilbPoly_le_of_le hJ'_le hdeg_j
      have hkj1 : 1 ≤ k - j := by omega
      have ⟨hdeg_next, hcoeff_next⟩ :=
        hilbPoly_add_nzd hkj1 hJ'_hom hdeg_J' (hG_hom ⟨j, hjk⟩) (satIdeal_nzd _ _)
      have hsub_eq : k - j - 1 = k - (j + 1) := by omega
      rw [hsub_eq] at hdeg_next hcoeff_next
      refine ⟨isHomogIdeal_sup_singleton hJ'_hom (hG_hom ⟨j, hjk⟩), hdeg_next, ?_, ?_⟩
      · rw [hcoeff_next]
        have hpos_fac : (0 : ℚ) ≤ ((k - j : ℕ) : ℚ) * (D₀ : ℚ) := by positivity
        have hstep_le : ((k - j : ℕ) : ℚ) * (D₀ : ℚ) * (hilbPoly J').coeff (k - j) ≤
            ((k - j : ℕ) : ℚ) * (D₀ : ℚ) * (((D₀ : ℚ) ^ j) / (((k - j).factorial : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left (hcoeff_J'.trans hcoeff_j) hpos_fac
        refine hstep_le.trans_eq ?_
        have hkj_eq : k - j = (k - (j + 1)) + 1 := by omega
        have hfact : ((k - j).factorial : ℚ) = ((k - j : ℕ) : ℚ) * (((k - (j + 1)).factorial : ℕ) : ℚ) := by
          conv_lhs => rw [hkj_eq, Nat.factorial_succ]
          push_cast [← hkj_eq]; ring
        have hkj_ne : ((k - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : (((k - (j + 1)).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfact, pow_succ]
        field_simp [hkj_ne, hfac_ne]
      · -- Localization equality: `((J' ⊔ (G j)).map dehomog).map algebraMap = Ideal.ofList ((List.ofFn gA).take (j + 1))`!
        let Q_j : Ideal A := Ideal.ofList ((List.ofFn gA).take j)
        have hJ'_loc : (J'.map (dehomog (K := K) k).toRingHom).map (algebraMap R A) = Q_j := by
          apply le_antisymm
          · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
            rintro F ⟨t, ht⟩
            -- `G j ^ t * F ∈ Jseq j`, so `gA j ^ t * algebraMap (dehomog F) ∈ Q_j`!
            have hmul_mem : gA ⟨j, hjk⟩ ^ t * algebraMap R A (dehomog (K := K) k F) ∈ Q_j := by
              change _ ∈ Ideal.ofList ((List.ofFn gA).take j)
              rw [← hloc_j]
              have h1 : dehomog (K := K) k (G ⟨j, hjk⟩ ^ t * F) ∈ (Jseq j).map (dehomog (K := K) k).toRingHom :=
                Ideal.mem_map_of_mem _ ht
              have h2 := Ideal.mem_map_of_mem (algebraMap R A) h1
              simpa [G, dehomog_homogPoly, gA] using h2
            -- Since `gA j` is `IsSMulRegular` on `A ⧸ Q_j`, so is `gA j ^ t`!
            have hreg_j : IsSMulRegular (A ⧸ Q_j) (gA ⟨j, hjk⟩) := by
              have hwr_all := (RingTheory.Sequence.isWeaklyRegular_iff_Fin (M := A) (List.ofFn gA)).mp hg_reg.1
              have hj_lt : j < (List.ofFn gA).length := by simp [hjk]
              have hwr := hwr_all ⟨j, hj_lt⟩
              have hsm : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
              let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] (A ⧸ Q_j) := Submodule.quotEquivOfEq _ _ hsm
              have hgj : (List.ofFn gA)[(⟨j, hj_lt⟩ : Fin (List.ofFn gA).length)] = gA ⟨j, hjk⟩ := by
                simp
              rw [hgj] at hwr
              intro x y hxy
              apply eQ.symm.injective
              exact hwr (by dsimp only; rw [← eQ.symm.map_smul, ← eQ.symm.map_smul]; exact congrArg eQ.symm hxy)
            have hreg_pow : IsSMulRegular (A ⧸ Q_j) (gA ⟨j, hjk⟩ ^ t) := hreg_j.pow t
            have hmk0 : (gA ⟨j, hjk⟩ ^ t) • Ideal.Quotient.mk Q_j (algebraMap R A (dehomog (K := K) k F)) =
                (gA ⟨j, hjk⟩ ^ t) • (0 : A ⧸ Q_j) := by
              rw [smul_zero]
              change Ideal.Quotient.mk Q_j (gA ⟨j, hjk⟩ ^ t * algebraMap R A (dehomog (K := K) k F)) = 0
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmul_mem
            have h0 : Ideal.Quotient.mk Q_j (algebraMap R A (dehomog (K := K) k F)) = 0 := hreg_pow hmk0
            change algebraMap R A (dehomog (K := K) k F) ∈ Q_j
            exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
          · change Ideal.ofList ((List.ofFn gA).take j) ≤ _
            rw [← hloc_j]
            exact Ideal.map_mono (Ideal.map_mono hJ'_le)
        rw [Ideal.map_sup, Ideal.map_sup, hJ'_loc, Ideal.map_span, Ideal.map_span,
          Set.image_singleton, Set.image_singleton]
        have hdehom_G : algebraMap R A ((dehomog (K := K) k).toRingHom (G ⟨j, hjk⟩)) = gA ⟨j, hjk⟩ := by
          simp [G, dehomog_homogPoly, gA]
        rw [hdehom_G]
        have htake : (List.ofFn gA).take (j + 1) = (List.ofFn gA).take j ++ [gA ⟨j, hjk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hjk])]; simp
        rw [htake, Ideal.ofList_append, Ideal.ofList_singleton]
  obtain ⟨_, hdeg_k, hcoeff_k, hloc_k⟩ := hchain k le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at hdeg_k hcoeff_k
  -- From `hdeg_k : (hilbPoly (Jseq k)).natDegree ≤ 0` and `hcoeff_k : (hilbPoly (Jseq k)).coeff 0 ≤ D₀^k`,
  -- for all sufficiently large `d`, `homogHilbFun (Jseq k) d ≤ D₀^k`!
  obtain ⟨d₀, hd₀⟩ := hilbPoly_eventually_eq (Jseq k)
  have hhilb_le : ∀ d ≥ d₀, homogHilbFun (Jseq k) d ≤ D₀ ^ k := by
    intro d hd
    have heq := hd₀ d hd
    have hconst : (hilbPoly (Jseq k)).eval (d : ℚ) = (hilbPoly (Jseq k)).coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hdeg_k]
      rw [Polynomial.eval_C]
    rw [hconst] at heq
    have hle_q : (homogHilbFun (Jseq k) d : ℚ) ≤ ((D₀ ^ k : ℕ) : ℚ) := by
      rw [heq]; simpa using hcoeff_k
    exact_mod_cast hle_q
  -- By `finrank_dehomog_le_of_homogHilbFun_le` + `length_localization_le_finrank`,
  -- `Module.length A (A ⧸ q) ≤ D₀^k`!
  obtain ⟨hfin_aff, hfr_aff⟩ := finrank_dehomog_le_of_homogHilbFun_le (Jseq k) hhilb_le
  have hq_eq_loc : q = ((Jseq k).map (dehomog (K := K) k).toRingHom).map (algebraMap R A) := by
    rw [hloc_k]
    have htake : (List.ofFn gA).take k = List.ofFn gA := by
      rw [List.take_of_length_le]; simp
    rw [htake]
    change Ideal.span (Set.range gA) = Ideal.span {r | r ∈ List.ofFn gA}
    congr 1; ext r; simp [List.mem_ofFn]
  have hlen_q : Module.length A (A ⧸ q) ≤ (D₀ ^ k : ℕ∞) := by
    rw [hq_eq_loc]
    haveI := hfin_aff
    exact (length_localization_le_finrank ((Jseq k).map (dehomog (K := K) k).toRingHom) 𝔪₀).trans
      (by exact_mod_cast hfr_aff)
  calc Module.length A (A ⧸ (I.map (algebraMap R A)) ^ n)
      ≤ Module.length A (A ⧸ q ^ n) := hlen_I_le_q
    _ ≤ (Nat.choose (n + k - 1) k : ℕ∞) * Module.length A (A ⧸ q) := hlen_qn
    _ ≤ (Nat.choose (n + k - 1) k : ℕ∞) * (D₀ ^ k : ℕ∞) := mul_le_mul_of_nonneg_left hlen_q bot_le
    _ = ((Nat.choose (n + k - 1) k * D₀ ^ k : ℕ) : ℕ∞) := by rw [Nat.cast_mul, Nat.cast_pow]

/-- **Bézout length bound for any degree-`≤ D₀` regular sequence of full length `d` in `K[X_0,...,X_{d-1}]_{𝔪₀}`:**
If `g : Fin d → MvPolynomial (Fin d) K` has `(g i).totalDegree ≤ D₀` and `algebraMap R A ∘ g` is
an `A`-regular sequence, then `Module.length A (A ⧸ Ideal.span (Set.range (algebraMap R A ∘ g))) ≤ D₀ ^ d`. -/
lemma length_quot_regular_seq_prod_le {d : ℕ} (D_vec : Fin d → ℕ)
    (g : Fin d → MvPolynomial (Fin d) K)
    (hg_deg : ∀ i, (g i).totalDegree ≤ D_vec i)
    (hg_reg : RingTheory.Sequence.IsRegular (Localization.AtPrime (originIdeal K d))
      (List.ofFn fun i : Fin d => algebraMap (MvPolynomial (Fin d) K) (Localization.AtPrime (originIdeal K d)) (g i))) :
    let R := MvPolynomial (Fin d) K
    let A := Localization.AtPrime (originIdeal K d)
    Module.length A (A ⧸ Ideal.span (Set.range fun i : Fin d => algebraMap R A (g i))) ≤
      ((∏ i : Fin d, D_vec i : ℕ) : ℕ∞) := by
  intro R A
  let gA : Fin d → A := fun i => algebraMap R A (g i)
  let q : Ideal A := Ideal.span (Set.range gA)
  let S := MvPolynomial (Fin (d + 1)) K
  let G : Fin d → S := fun i => homogPoly (D_vec i) (g i)
  have hG_hom : ∀ i : Fin d, (G i).IsHomogeneous (D_vec i) := fun i => homogPoly_isHomogeneous (D_vec i) (g i) (hg_deg i)
  let Jseq : ℕ → Ideal S := fun j =>
    Nat.rec (⊥ : Ideal S) (fun r J_r =>
      if h : r < d then satIdeal J_r (G ⟨r, h⟩) ⊔ Ideal.span {G ⟨r, h⟩} else J_r) j
  let prodPref : ℕ → ℚ := fun j =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), (D_vec i : ℚ)
  have hchain : ∀ j (hj : j ≤ d),
      IsHomogIdeal (Jseq j) ∧
      (hilbPoly (Jseq j)).natDegree ≤ d - j ∧
      (hilbPoly (Jseq j)).coeff (d - j) ≤ prodPref j / (((d - j).factorial : ℕ) : ℚ) ∧
      ((Jseq j).map (dehomog (K := K) d).toRingHom).map (algebraMap R A) =
        Ideal.ofList ((List.ofFn gA).take j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun F hF deg => by rw [Ideal.mem_bot.mp hF, map_zero]; exact Ideal.zero_mem _, ?_, ?_, ?_⟩
      · change (hilbPoly (⊥ : Ideal S)).natDegree ≤ d - 0
        rw [Nat.sub_zero, hilbPoly_bot, natDegree_shiftedChoosePoly]
      · change (hilbPoly (⊥ : Ideal S)).coeff (d - 0) ≤ prodPref 0 / (((d - 0).factorial : ℕ) : ℚ)
        have hp0 : prodPref 0 = 1 := by simp [prodPref]
        rw [hp0, Nat.sub_zero, hilbPoly_bot, coeff_shiftedChoosePoly_self, one_div]
      · change ((⊥ : Ideal S).map (dehomog (K := K) d).toRingHom).map (algebraMap R A) = Ideal.ofList ((List.ofFn gA).take 0)
        simp
    | succ j ih =>
      obtain ⟨hJ_hom, hdeg_j, hcoeff_j, hloc_j⟩ := ih (Nat.le_of_succ_le hj)
      have hjd : j < d := hj
      have hJseq_succ : Jseq (j + 1) = satIdeal (Jseq j) (G ⟨j, hjd⟩) ⊔ Ideal.span {G ⟨j, hjd⟩} := by
        change (if h : j < d then satIdeal (Jseq j) (G ⟨j, h⟩) ⊔ Ideal.span {G ⟨j, h⟩} else Jseq j) = _
        rw [dif_pos hjd]
      rw [hJseq_succ]
      let J' := satIdeal (Jseq j) (G ⟨j, hjd⟩)
      have hJ'_hom : IsHomogIdeal J' := isHomogIdeal_satIdeal hJ_hom (hG_hom ⟨j, hjd⟩)
      have hJ'_le : Jseq j ≤ J' := le_satIdeal _ _
      have ⟨hdeg_J', hcoeff_J'⟩ := hilbPoly_le_of_le hJ'_le hdeg_j
      have hdj1 : 1 ≤ d - j := by omega
      have ⟨hdeg_next, hcoeff_next⟩ :=
        hilbPoly_add_nzd hdj1 hJ'_hom hdeg_J' (hG_hom ⟨j, hjd⟩) (satIdeal_nzd _ _)
      have hsub_eq : d - j - 1 = d - (j + 1) := by omega
      rw [hsub_eq] at hdeg_next hcoeff_next
      refine ⟨isHomogIdeal_sup_singleton hJ'_hom (hG_hom ⟨j, hjd⟩), hdeg_next, ?_, ?_⟩
      · rw [hcoeff_next]
        have hpos_fac : (0 : ℚ) ≤ ((d - j : ℕ) : ℚ) * (D_vec ⟨j, hjd⟩ : ℚ) := by positivity
        have hstep_le : ((d - j : ℕ) : ℚ) * (D_vec ⟨j, hjd⟩ : ℚ) * (hilbPoly J').coeff (d - j) ≤
            ((d - j : ℕ) : ℚ) * (D_vec ⟨j, hjd⟩ : ℚ) * (prodPref j / (((d - j).factorial : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left (hcoeff_J'.trans hcoeff_j) hpos_fac
        refine hstep_le.trans_eq ?_
        have hdj_eq : d - j = (d - (j + 1)) + 1 := by omega
        have hfact : ((d - j).factorial : ℚ) = ((d - j : ℕ) : ℚ) * (((d - (j + 1)).factorial : ℕ) : ℚ) := by
          conv_lhs => rw [hdj_eq, Nat.factorial_succ]
          push_cast [← hdj_eq]; ring
        have hdj_ne : ((d - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : (((d - (j + 1)).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpref_succ : prodPref (j + 1) = (D_vec ⟨j, hjd⟩ : ℚ) * prodPref j := by
          simp only [prodPref]
          have hfilt : Finset.univ.filter (fun i : Fin d => i.val < j + 1) =
              insert ⟨j, hjd⟩ (Finset.univ.filter (fun i : Fin d => i.val < j)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hfilt, Finset.prod_insert (by simp)]
        rw [hfact, hpref_succ]
        field_simp [hdj_ne, hfac_ne]
      · let Q_j : Ideal A := Ideal.ofList ((List.ofFn gA).take j)
        have hJ'_loc : (J'.map (dehomog (K := K) d).toRingHom).map (algebraMap R A) = Q_j := by
          apply le_antisymm
          · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
            rintro F ⟨t, ht⟩
            have hmul_mem : gA ⟨j, hjd⟩ ^ t * algebraMap R A (dehomog (K := K) d F) ∈ Q_j := by
              change _ ∈ Ideal.ofList ((List.ofFn gA).take j)
              rw [← hloc_j]
              have h1 : dehomog (K := K) d (G ⟨j, hjd⟩ ^ t * F) ∈ (Jseq j).map (dehomog (K := K) d).toRingHom :=
                Ideal.mem_map_of_mem _ ht
              have h2 := Ideal.mem_map_of_mem (algebraMap R A) h1
              simpa [G, dehomog_homogPoly, gA] using h2
            have hreg_j : IsSMulRegular (A ⧸ Q_j) (gA ⟨j, hjd⟩) := by
              have hwr_all := (RingTheory.Sequence.isWeaklyRegular_iff_Fin (M := A) (List.ofFn gA)).mp hg_reg.1
              have hj_lt : j < (List.ofFn gA).length := by simp [hjd]
              have hwr := hwr_all ⟨j, hj_lt⟩
              have hsm : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
              let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] (A ⧸ Q_j) := Submodule.quotEquivOfEq _ _ hsm
              have hgj : (List.ofFn gA)[(⟨j, hj_lt⟩ : Fin (List.ofFn gA).length)] = gA ⟨j, hjd⟩ := by simp
              rw [hgj] at hwr
              intro x y hxy
              apply eQ.symm.injective
              exact hwr (by dsimp only; rw [← eQ.symm.map_smul, ← eQ.symm.map_smul]; exact congrArg eQ.symm hxy)
            have hreg_pow : IsSMulRegular (A ⧸ Q_j) (gA ⟨j, hjd⟩ ^ t) := hreg_j.pow t
            have hmk0 : (gA ⟨j, hjd⟩ ^ t) • Ideal.Quotient.mk Q_j (algebraMap R A (dehomog (K := K) d F)) =
                (gA ⟨j, hjd⟩ ^ t) • (0 : A ⧸ Q_j) := by
              rw [smul_zero]
              change Ideal.Quotient.mk Q_j (gA ⟨j, hjd⟩ ^ t * algebraMap R A (dehomog (K := K) d F)) = 0
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmul_mem
            have h0 : Ideal.Quotient.mk Q_j (algebraMap R A (dehomog (K := K) d F)) = 0 := hreg_pow hmk0
            change algebraMap R A (dehomog (K := K) d F) ∈ Q_j
            exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
          · change Ideal.ofList ((List.ofFn gA).take j) ≤ _
            rw [← hloc_j]
            exact Ideal.map_mono (Ideal.map_mono hJ'_le)
        rw [Ideal.map_sup, Ideal.map_sup, hJ'_loc, Ideal.map_span, Ideal.map_span,
          Set.image_singleton, Set.image_singleton]
        have hdehom_G : algebraMap R A ((dehomog (K := K) d).toRingHom (G ⟨j, hjd⟩)) = gA ⟨j, hjd⟩ := by
          simp [G, dehomog_homogPoly, gA]
        rw [hdehom_G]
        have htake : (List.ofFn gA).take (j + 1) = (List.ofFn gA).take j ++ [gA ⟨j, hjd⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hjd])]; simp
        rw [htake, Ideal.ofList_append, Ideal.ofList_singleton]
  obtain ⟨_, hdeg_d, hcoeff_d, hloc_d⟩ := hchain d le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at hdeg_d hcoeff_d
  obtain ⟨d₀, hd₀⟩ := hilbPoly_eventually_eq (Jseq d)
  have hprod_d : prodPref d = ((∏ i : Fin d, D_vec i : ℕ) : ℚ) := by
    simp only [prodPref, Nat.cast_prod]
    congr 1; ext i; simp [i.isLt]
  have hhilb_le : ∀ deg ≥ d₀, homogHilbFun (Jseq d) deg ≤ ∏ i : Fin d, D_vec i := by
    intro deg hdeg
    have heq := hd₀ deg hdeg
    have hconst : (hilbPoly (Jseq d)).eval (deg : ℚ) = (hilbPoly (Jseq d)).coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hdeg_d]
      rw [Polynomial.eval_C]
    rw [hconst] at heq
    have hle_q : (homogHilbFun (Jseq d) deg : ℚ) ≤ ((∏ i : Fin d, D_vec i : ℕ) : ℚ) := by
      rw [heq, ← hprod_d]; exact hcoeff_d
    exact_mod_cast hle_q
  obtain ⟨hfin_aff, hfr_aff⟩ := finrank_dehomog_le_of_homogHilbFun_le (Jseq d) hhilb_le
  have hq_eq_loc : q = ((Jseq d).map (dehomog (K := K) d).toRingHom).map (algebraMap R A) := by
    rw [hloc_d]
    have htake : (List.ofFn gA).take d = List.ofFn gA := by rw [List.take_of_length_le]; simp
    rw [htake]
    change Ideal.span (Set.range gA) = Ideal.span {r | r ∈ List.ofFn gA}
    congr 1; ext r; simp [List.mem_ofFn]
  rw [show Ideal.span (Set.range gA) = q from rfl, hq_eq_loc]
  haveI := hfin_aff
  exact (length_localization_le_finrank ((Jseq d).map (dehomog (K := K) d).toRingHom) (originIdeal K d)).trans
    (by exact_mod_cast hfr_aff)

lemma length_quot_regular_seq_le {d : ℕ} (D₀ : ℕ)
    (g : Fin d → MvPolynomial (Fin d) K)
    (hg_deg : ∀ i, (g i).totalDegree ≤ D₀)
    (hg_reg : RingTheory.Sequence.IsRegular (Localization.AtPrime (originIdeal K d))
      (List.ofFn fun i : Fin d => algebraMap (MvPolynomial (Fin d) K) (Localization.AtPrime (originIdeal K d)) (g i))) :
    let R := MvPolynomial (Fin d) K
    let A := Localization.AtPrime (originIdeal K d)
    Module.length A (A ⧸ Ideal.span (Set.range fun i : Fin d => algebraMap R A (g i))) ≤
      (D₀ ^ d : ℕ∞) := by
  simpa using length_quot_regular_seq_prod_le (fun _ : Fin d => D₀) g hg_deg hg_reg


/-- Quotienting twice preserves module length: for `E_id ≤ J_A` in `A` and `π_E : A →+* A ⧸ E_id`,
`Module.length (A ⧸ E_id) ((A ⧸ E_id) ⧸ J_A.map π_E) = Module.length A (A ⧸ J_A)`. -/
lemma length_quot_map_mk_eq {A : Type*} [CommRing A] {E_id J_A : Ideal A} (hE_le : E_id ≤ J_A) :
    Module.length (A ⧸ E_id) ((A ⧸ E_id) ⧸ J_A.map (Ideal.Quotient.mk E_id)) =
      Module.length A (A ⧸ J_A) := by
  let B := A ⧸ E_id
  let π_E : A →+* B := Ideal.Quotient.mk E_id
  let J_B : Ideal B := J_A.map π_E
  let fwd : (B ⧸ J_B) →+* (A ⧸ J_A) :=
    Ideal.Quotient.lift J_B
      (Ideal.Quotient.lift E_id (Ideal.Quotient.mk J_A) fun a ha =>
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hE_le ha))
      (fun b hb => by
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π_E Ideal.Quotient.mk_surjective).mp hb
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha)
  let bwd : (A ⧸ J_A) →+* (B ⧸ J_B) :=
    Ideal.Quotient.lift J_A ((Ideal.Quotient.mk J_B).comp π_E) fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem π_E ha
  have hfb : ∀ x, fwd (bwd x) = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have hbf : ∀ y, bwd (fwd y) = y := fun y => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b; rfl
  let iso : Submodule B (B ⧸ J_B) ≃o Submodule A (A ⧸ J_A) :=
    { toFun := fun N =>
        { carrier := {x | bwd x ∈ N}
          add_mem' := fun hx hy => by change bwd (_ + _) ∈ N; rw [map_add]; exact N.add_mem hx hy
          zero_mem' := by change bwd 0 ∈ N; rw [map_zero]; exact N.zero_mem
          smul_mem' := fun a x hx => by
            change bwd (a • x) ∈ N
            have : bwd (a • x) = π_E a • bwd x := by
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
              change Ideal.Quotient.mk J_B (π_E (a * r)) = π_E a • Ideal.Quotient.mk J_B (π_E r)
              rw [map_mul, map_mul]; rfl
            rw [this]; exact N.smul_mem _ hx }
      invFun := fun M =>
        { carrier := {y | fwd y ∈ M}
          add_mem' := fun hx hy => by change fwd (_ + _) ∈ M; rw [map_add]; exact M.add_mem hx hy
          zero_mem' := by change fwd 0 ∈ M; rw [map_zero]; exact M.zero_mem
          smul_mem' := fun b y hy => by
            change fwd (b • y) ∈ M
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
            have : fwd (π_E a • y) = a • fwd y := by
              obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
              change Ideal.Quotient.mk J_A (a * r) = a • Ideal.Quotient.mk J_A r
              rw [map_mul]; rfl
            rw [this]; exact M.smul_mem _ hy }
      left_inv := fun N => by ext y; simp [hbf]
      right_inv := fun M => by ext x; simp [hfb]
      map_rel_iff' := by
        intro N₁ N₂
        constructor
        · intro h y hy
          have h1 : bwd (fwd y) ∈ N₂ := h (by change bwd (fwd y) ∈ N₁; rwa [hbf])
          rwa [hbf] at h1
        · intro h x hx; exact h hx }
  rw [Module.length_eq_height, Module.length_eq_height, Order.height, Order.height]
  apply le_antisymm
  · refine iSup₂_le fun s _ => ?_
    let t : LTSeries (Submodule A (A ⧸ J_A)) :=
      { length := s.length
        toFun := fun i => iso (s i)
        step := fun i => iso.strictMono (s.step i) }
    exact le_iSup₂_of_le t (le_top : t.last ≤ ⊤) le_rfl
  · refine iSup₂_le fun t _ => ?_
    let s : LTSeries (Submodule B (B ⧸ J_B)) :=
      { length := t.length
        toFun := fun i => iso.symm (t i)
        step := fun i => iso.symm.strictMono (t.step i) }
    exact le_iSup₂_of_le s (le_top : s.last ≤ ⊤) le_rfl

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- **Hypersurface-Quotient Unweighted Bézout Multiplicity Bound (`unweighted_bezout_mod_one_multiplicity_le`):**
In `R = MvPolynomial (Fin (k + 1)) K` (`k ≥ 1`, `[Infinite K]`) localized at `originIdeal K (k + 1)`,
given a nonzero hypersurface `E₀ ∈ originIdeal K (k + 1)` of degree `≤ D₀` and an ideal
`I_raw = Ideal.span G_set` with all generators of degree `≤ D₀` such that
`originIdeal K (k + 1) ∈ (Ideal.span {E₀} ⊔ I_raw).minimalPrimes`, for every `n : ℕ`:
`Module.length A (A ⧸ (Ideal.span {algebraMap R A E₀} ⊔ (I_raw.map (algebraMap R A)) ^ n)) ≤ Nat.choose (n + k - 1) k * D₀ ^ (k + 1)`. -/
theorem unweighted_bezout_mod_one_two_deg [Infinite K] {k : ℕ} (hk : 1 ≤ k)
    (D_E D₀ : ℕ) (E₀ : MvPolynomial (Fin (k + 1)) K) (hE₀_ne : E₀ ≠ 0)
    (hE₀_deg : E₀.totalDegree ≤ D_E)
    (I_raw : Ideal (MvPolynomial (Fin (k + 1)) K))
    (G_set : Set (MvPolynomial (Fin (k + 1)) K))
    (hI_span : I_raw = Ideal.span G_set)
    (hG_deg : ∀ g ∈ G_set, g.totalDegree ≤ D₀)
    (hmin : originIdeal K (k + 1) ∈ (Ideal.span {E₀} ⊔ I_raw).minimalPrimes)
    (n : ℕ) :
    let R := MvPolynomial (Fin (k + 1)) K
    let A := Localization.AtPrime (originIdeal K (k + 1))
    Module.length A (A ⧸ (Ideal.span {algebraMap R A E₀} ⊔ (I_raw.map (algebraMap R A)) ^ n)) ≤
      ((Nat.choose (n + k - 1) k * (D_E * D₀ ^ k) : ℕ) : ℕ∞) := by
  intro R A
  let 𝔪₀ : Ideal R := originIdeal K (k + 1)
  haveI : IsNoetherianRing R := inferInstance
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔪₀.primeCompl A inferInstance
  have hE₀_mem_m : E₀ ∈ 𝔪₀ := hmin.1.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self E₀))
  have hE₀_loc_ne : algebraMap R A E₀ ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap R A) :=
      IsLocalization.injective A (le_nonZeroDivisors_of_noZeroDivisors (fun h => (Ideal.mem_primeCompl_iff.mp h) (Ideal.zero_mem 𝔪₀)))
    exact hE₀_ne (hinj (by rw [h0, map_zero]))
  have hE₀_reg : IsSMulRegular A (algebraMap R A E₀) := fun x y hxy =>
    sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub]; exact sub_eq_zero.mpr hxy)).resolve_left hE₀_loc_ne)
  -- Depth of `A ⧸ (E₀)` is `≥ k`!
  have hdepth_E₀ : (k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.span {algebraMap R A E₀})) := by
    have hS : (ModuleCat.smulShortComplex (ModuleCat.of A A) (algebraMap R A E₀)).ShortExact :=
      IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A A) hE₀_reg
    have hstep_d := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
      (ModuleCat.of A (Shrink (A ⧸ IsLocalRing.maximalIdeal A))) _ hS
    let S_sub : Submodule A A := (algebraMap R A E₀) • (⊤ : Submodule A A)
    have hS_eq : S_sub = (Ideal.span {algebraMap R A E₀} : Submodule A A) := by
      apply le_antisymm
      · rintro _ ⟨a, _, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact ⟨a, Submodule.mem_top, rfl⟩
    let e_iso : (A ⧸ S_sub) ≃ₗ[A] (A ⧸ Ideal.span {algebraMap R A E₀}) := Submodule.quotEquivOfEq _ _ hS_eq
    have heq_d := IsLocalRing.depth_eq_of_linearEquiv e_iso
    have hk1 := depth_origin_localization_ge (K := K) (k + 1)
    have hsub_le : (k : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) ⊓ (IsLocalRing.depth (ModuleCat.of A A) - 1) := by
      refine le_inf ((Nat.cast_le.mpr (Nat.le_succ k)).trans hk1) ?_
      have : (k : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) - 1 := by rw [Nat.cast_add, Nat.cast_one]; simp
      rw [this]; exact tsub_le_tsub_right hk1 1
    exact hsub_le.trans (hstep_d.trans_eq heq_d)
  -- Inductively pick `g : Fin k → R` in `I_raw` of degree `≤ D₀` such that `E₀ :: g` is `A`-regular!
  have hstep : ∀ j ≤ k, ∃ g : Fin j → R,
      (∀ i, g i ∈ I_raw) ∧
      (∀ i, (g i).totalDegree ≤ D₀) ∧
      RingTheory.Sequence.IsRegular A (algebraMap R A E₀ :: List.ofFn fun i : Fin j => algebraMap R A (g i)) ∧
      ((k - j : ℕ) : ℕ∞) ≤
        IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.ofList (algebraMap R A E₀ :: List.ofFn fun i : Fin j => algebraMap R A (g i)))) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
      · rw [List.ofFn_zero]
        have hmem_m : ∀ r ∈ [algebraMap R A E₀], r ∈ IsLocalRing.maximalIdeal A := by
          intro r hr; rw [List.mem_singleton] at hr; subst hr
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mem_map_of_mem _ hE₀_mem_m
        rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_m,
          RingTheory.Sequence.isWeaklyRegular_singleton_iff]
        exact hE₀_reg
      · have h0 : Ideal.ofList (algebraMap R A E₀ :: List.ofFn fun i : Fin 0 => algebraMap R A (Fin.elim0 i)) =
            Ideal.span {algebraMap R A E₀} := by rw [List.ofFn_zero, Ideal.ofList_singleton]
        rw [Nat.sub_zero, h0]
        exact hdepth_E₀
    | succ j ih =>
      obtain ⟨g_prev, hg_mem, hg_deg, hg_reg, hg_depth⟩ := ih (Nat.le_of_succ_le hj)
      let rs : List A := algebraMap R A E₀ :: List.ofFn fun i : Fin j => algebraMap R A (g_prev i)
      let Q_j : Ideal A := Ideal.ofList rs
      let M_j := A ⧸ Q_j
      haveI : Module.Finite A M_j := Module.Finite.of_surjective (Ideal.Quotient.mkₐ A Q_j).toLinearMap Ideal.Quotient.mk_surjective
      have hdepth_pos : (1 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M_j) :=
        (by exact_mod_cast (show 1 ≤ k - j by omega) : (1 : ℕ∞) ≤ ((k - j : ℕ) : ℕ∞)).trans hg_depth
      have hdepth_ne0 : IsLocalRing.depth (ModuleCat.of A M_j) ≠ 0 := by
        intro h0; rw [h0] at hdepth_pos; exact absurd hdepth_pos (by decide)
      haveI hM_j_nt : Nontrivial M_j := by
        have h1 : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
        let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] M_j := Submodule.quotEquivOfEq _ _ h1
        haveI : Nontrivial (A ⧸ (Q_j • (⊤ : Submodule A A))) := hg_reg.quot_ofList_smul_nontrivial ⊤
        exact eQ.injective.nontrivial
      have hmax_not_ass : IsLocalRing.maximalIdeal A ∉ associatedPrimes A M_j := by
        intro hass
        obtain ⟨_, x, hx_rad⟩ := hass
        have hx_ne0 : x ≠ 0 := by
          intro hx0
          have htop : IsLocalRing.maximalIdeal A = ⊤ := by
            rw [hx_rad, hx0, Ideal.eq_top_iff_one]
            exact Ideal.le_radical (by simp [Submodule.mem_colon_singleton])
          exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top htop
        have hdepth_le0 : IsLocalRing.depth (ModuleCat.of A M_j) ≤ 0 := by
          rw [IsLocalRing.depth_eq_sSup_length_isRegular]
          refine sSup_le ?_
          rintro _ ⟨ts, hts_reg, hts_mem, rfl⟩
          cases ts with
          | nil => simp
          | cons r ts' =>
            exfalso
            have hr_max : r ∈ IsLocalRing.maximalIdeal A := hts_mem r List.mem_cons_self
            have hr_reg : IsSMulRegular M_j r := (RingTheory.Sequence.isRegular_cons_iff M_j r ts').mp hts_reg |>.1
            rw [hx_rad] at hr_max
            obtain ⟨t, ht⟩ := hr_max
            have hr_x : (r ^ t) • x = 0 := by simpa using Submodule.mem_colon_singleton.mp ht
            exact hx_ne0 ((hr_reg.pow t) (by change (r ^ t) • x = (r ^ t) • (0 : M_j); rw [hr_x, smul_zero]))
        exact hdepth_ne0 (le_antisymm hdepth_le0 bot_le)
      let P_fin : Finset (Ideal A) := (associatedPrimes.finite A M_j).toFinset
      let P_sub : Finset (Submodule K R) :=
        P_fin.image fun 𝔭 => (𝔭.comap (algebraMap R A)).restrictScalars K
      have havoid : ∀ P ∈ P_sub, ∃ f ∈ G_set, f ∉ P := by
        intro P hP
        obtain ⟨𝔭, h𝔭_fin, rfl⟩ := Finset.mem_image.mp hP
        have h𝔭_ass : 𝔭 ∈ associatedPrimes A M_j := (associatedPrimes.finite A M_j).mem_toFinset.mp h𝔭_fin
        have h𝔭_prime : 𝔭.IsPrime := h𝔭_ass.1
        have h𝔭_lt : 𝔭 < IsLocalRing.maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal h𝔭_prime.ne_top) (fun h => hmax_not_ass (h ▸ h𝔭_ass))
        -- Since `𝔭 ∈ associatedPrimes A M_j`, `Q_j ≤ 𝔭`, so `E₀ ∈ 𝔭.comap (algebraMap R A)`!
        have hE₀_in_𝔭 : E₀ ∈ 𝔭.comap (algebraMap R A) := by
          obtain ⟨_, x, hx_rad⟩ := h𝔭_ass
          have hmem_Q : algebraMap R A E₀ ∈ Q_j := Ideal.subset_span List.mem_cons_self
          have hcolon : algebraMap R A E₀ ∈ (⊥ : Submodule A M_j).colon {x} := by
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk Q_j (algebraMap R A E₀ * a) = 0
            exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Q_j.mul_mem_right a hmem_Q)
          rw [Ideal.mem_comap, hx_rad]
          exact Ideal.le_radical hcolon
        let 𝔭R : Ideal R := 𝔭.comap (algebraMap R A)
        have h𝔭R_prime : 𝔭R.IsPrime := Ideal.IsPrime.comap (algebraMap R A)
        have h𝔭R_lt : 𝔭R < 𝔪₀ := by
          have hle : 𝔭R ≤ 𝔪₀ := by
            intro r hr
            have h1 : r ∈ (IsLocalRing.maximalIdeal A).under R := Ideal.mem_comap.mpr (h𝔭_lt.le hr)
            rwa [Localization.AtPrime.under_maximalIdeal] at h1
          refine lt_of_le_of_ne hle fun heq => ?_
          have hmap_eq : 𝔭R.map (algebraMap R A) = 𝔭 := IsLocalization.map_comap 𝔪₀.primeCompl A 𝔭
          rw [heq, Localization.AtPrime.map_eq_maximalIdeal] at hmap_eq
          exact ne_of_lt h𝔭_lt hmap_eq.symm
        have hsup_not_le : ¬ (Ideal.span {E₀} ⊔ I_raw) ≤ 𝔭R := fun hle =>
          not_le_of_gt h𝔭R_lt (hmin.2 ⟨h𝔭R_prime, hle⟩ h𝔭R_lt.le)
        by_contra hall; push Not at hall
        apply hsup_not_le
        refine sup_le ?_ ?_
        · rw [Ideal.span_singleton_le_iff_mem]; exact hE₀_in_𝔭
        · rw [hI_span, Ideal.span_le]; exact hall
      obtain ⟨g_new, hg_new_span, hg_new_avoid⟩ := exists_linear_comb_notMem_subspaces P_sub G_set havoid
      have hg_new_I : g_new ∈ I_raw := by
        rw [hI_span]
        exact Submodule.span_induction (p := fun y _ => y ∈ Ideal.span G_set)
          (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
          (fun _ _ _ _ h1 h2 => Ideal.add_mem _ h1 h2)
          (fun c y _ h1 => by rw [← MvPolynomial.C_mul']; exact Ideal.mul_mem_left _ _ h1)
          hg_new_span
      have hg_new_deg : g_new.totalDegree ≤ D₀ :=
        Submodule.span_induction (p := fun y _ => y.totalDegree ≤ D₀)
          (fun y hy => hG_deg y hy) (by simp)
          (fun _ _ _ _ h1 h2 => (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2))
          (fun c y _ h1 => (MvPolynomial.totalDegree_smul_le c y).trans h1)
          hg_new_span
      have hg_new_reg : IsSMulRegular M_j (algebraMap R A g_new) := by
        have hnot_union : algebraMap R A g_new ∉ ⋃ 𝔭 ∈ associatedPrimes A M_j, (𝔭 : Set A) := by
          intro hmem
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨𝔭, h𝔭_ass, hmem_𝔭⟩ := hmem
          have h𝔭_fin : 𝔭 ∈ P_fin := (associatedPrimes.finite A M_j).mem_toFinset.mpr h𝔭_ass
          exact hg_new_avoid _ (Finset.mem_image.mpr ⟨𝔭, h𝔭_fin, rfl⟩) hmem_𝔭
        rw [biUnion_associatedPrimes_eq_compl_regular A M_j] at hnot_union
        exact not_not.mp hnot_union
      let g_next : Fin (j + 1) → R := Fin.snoc g_prev g_new
      have hlist_next : (algebraMap R A E₀ :: List.ofFn fun i : Fin (j + 1) => algebraMap R A (g_next i)) =
          rs ++ [algebraMap R A g_new] := by
        rw [List.ofFn_succ']
        simp [rs, g_next]
      have hreg_next : RingTheory.Sequence.IsRegular A (rs ++ [algebraMap R A g_new]) := by
        have hmem_max : ∀ r ∈ rs ++ [algebraMap R A g_new], r ∈ IsLocalRing.maximalIdeal A := by
          intro r hr
          rw [List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · rw [List.mem_cons] at hr
            rcases hr with rfl | hr
            · rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hE₀_mem_m
            · rw [List.mem_ofFn] at hr
              obtain ⟨i, rfl⟩ := hr
              rw [← Localization.AtPrime.map_eq_maximalIdeal]
              exact Ideal.mem_map_of_mem _ (hmin.1.2 (Ideal.mem_sup_right (hg_mem i)))
          · rw [← Localization.AtPrime.map_eq_maximalIdeal]
            exact Ideal.mem_map_of_mem _ (hmin.1.2 (Ideal.mem_sup_right hg_new_I))
        rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_max,
          RingTheory.Sequence.isWeaklyRegular_append_iff]
        refine ⟨hg_reg.1, ?_⟩
        rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
        have hsmul_Q : Q_j • (⊤ : Submodule A A) = Q_j := by rw [smul_eq_mul, Ideal.mul_top]
        let eQ : (A ⧸ (Q_j • (⊤ : Submodule A A))) ≃ₗ[A] M_j := Submodule.quotEquivOfEq _ _ hsmul_Q
        intro x y hxy
        apply eQ.injective
        exact hg_new_reg (by dsimp only; rw [← eQ.map_smul, ← eQ.map_smul]; exact congrArg eQ hxy)
      let Q_next : Ideal A := Ideal.ofList (rs ++ [algebraMap R A g_new])
      let M_next := A ⧸ Q_next
      have hQ_next_eq : Q_next = Q_j ⊔ Ideal.span {algebraMap R A g_new} := by
        simp [Q_next, Q_j, Ideal.ofList_append, Ideal.ofList_singleton]
      have hdepth_next : ((k - (j + 1) : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M_next) := by
        have hS : (ModuleCat.smulShortComplex (ModuleCat.of A M_j) (algebraMap R A g_new)).ShortExact :=
          IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A M_j) hg_new_reg
        have hstep_d := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
          (ModuleCat.of A (Shrink (A ⧸ IsLocalRing.maximalIdeal A))) _ hS
        let gA_new : A := algebraMap R A g_new
        let S_sub : Submodule A M_j := gA_new • (⊤ : Submodule A M_j)
        let fwd : (M_j ⧸ S_sub) →ₗ[A] M_next :=
          S_sub.liftQ (Submodule.factor (by rw [hQ_next_eq]; exact le_sup_left)) fun y hy => by
            obtain ⟨x, _, rfl⟩ := hy
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk Q_next (gA_new * a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, hQ_next_eq]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
        let bwd : M_next →ₗ[A] (M_j ⧸ S_sub) :=
          Q_next.liftQ (S_sub.mkQ.comp Q_j.mkQ) fun a ha => by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            rw [hQ_next_eq, Submodule.mem_sup] at ha
            obtain ⟨q1, hq1, q2, hq2, rfl⟩ := ha
            rw [Ideal.mem_span_singleton] at hq2
            obtain ⟨b, rfl⟩ := hq2
            have h1 : Q_j.mkQ (q1 + gA_new * b) = gA_new • Q_j.mkQ b := by
              change Ideal.Quotient.mk Q_j (q1 + gA_new * b) = Ideal.Quotient.mk Q_j (gA_new * b)
              rw [Ideal.Quotient.eq]; simp [hq1]
            rw [h1]
            exact ⟨Q_j.mkQ b, Submodule.mem_top, rfl⟩
        let e_iso : (M_j ⧸ S_sub) ≃ₗ[A] M_next := LinearEquiv.ofLinear fwd bwd
          (by ext; rfl)
          (by
            apply LinearMap.ext; intro y
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S_sub y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            rfl)
        have heq_depth := IsLocalRing.depth_eq_of_linearEquiv e_iso
        have hsub_le : ((k - (j + 1) : ℕ) : ℕ∞) ≤
            IsLocalRing.depth (ModuleCat.of A M_j) ⊓ (IsLocalRing.depth (ModuleCat.of A M_j) - 1) := by
          refine le_inf ((Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.le_succ j) k)).trans hg_depth) ?_
          have hsub_eq : ((k - (j + 1) : ℕ) : ℕ∞) = ((k - j : ℕ) : ℕ∞) - 1 := by
            have : k - (j + 1) = (k - j) - 1 := by omega
            rw [this, ENat.coe_sub]; simp
          rw [hsub_eq]; exact tsub_le_tsub_right hg_depth 1
        exact hsub_le.trans (hstep_d.trans_eq heq_depth)
      refine ⟨g_next, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases (by simpa [g_next] using hg_new_I) (fun t => by simpa [g_next] using hg_mem t) i
      · intro i; refine Fin.lastCases (by simpa [g_next] using hg_new_deg) (fun t => by simpa [g_next] using hg_deg t) i
      · rwa [hlist_next]
      · rwa [hlist_next]
  obtain ⟨g, hg_I, hg_deg, hg_reg, _⟩ := hstep k le_rfl
  let g_all : Fin (k + 1) → R := Fin.cons E₀ g
  let D_all : Fin (k + 1) → ℕ := Fin.cons D_E (fun _ => D₀)
  have hg_all_deg : ∀ i, (g_all i).totalDegree ≤ D_all i := fun i =>
    Fin.cases hE₀_deg hg_deg i
  have hg_all_list : List.ofFn (fun i : Fin (k + 1) => algebraMap R A (g_all i)) =
      algebraMap R A E₀ :: List.ofFn (fun i : Fin k => algebraMap R A (g i)) := by
    rw [List.ofFn_succ]; simp [g_all]
  have hg_all_reg : RingTheory.Sequence.IsRegular A (List.ofFn fun i : Fin (k + 1) => algebraMap R A (g_all i)) := by
    rwa [hg_all_list]
  have hprod_D : ∏ i : Fin (k + 1), D_all i = D_E * D₀ ^ k := by
    rw [Fin.prod_univ_succ]; simp [D_all]
  have hlen_all : Module.length A (A ⧸ Ideal.span (Set.range fun i : Fin (k + 1) => algebraMap R A (g_all i))) ≤
      ((D_E * D₀ ^ k : ℕ) : ℕ∞) := by
    rw [← hprod_D]
    exact length_quot_regular_seq_prod_le D_all g_all hg_all_deg hg_all_reg
  -- Now pass to `B := A ⧸ Ideal.span {algebraMap R A E₀}` and apply `length_quot_pow_le_choose_mul`!
  let E_id : Ideal A := Ideal.span {algebraMap R A E₀}
  let B := A ⧸ E_id
  let π_E : A →+* B := Ideal.Quotient.mk E_id
  let gB : Fin k → B := fun i => π_E (algebraMap R A (g i))
  let qB : Ideal B := Ideal.span (Set.range gB)
  have hqB_le : qB ≤ (I_raw.map (algebraMap R A)).map π_E := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hg_I i))
  -- `B ⧸ qB ≃ A ⧸ (E_id ⊔ (g))` as `B`-modules (and `A`-modules), so `length B (B ⧸ qB) = length A (A ⧸ (g_all)) ≤ D₀^(k+1)`!
  have hlen_B_le_A : ∀ (J_A : Ideal A) (hE_le : E_id ≤ J_A),
      Module.length B (B ⧸ J_A.map π_E) = Module.length A (A ⧸ J_A) := fun J_A hE_le =>
    length_quot_map_mk_eq hE_le
  have hspan_all : Ideal.span (Set.range fun i : Fin (k + 1) => algebraMap R A (g_all i)) =
      E_id ⊔ Ideal.span (Set.range fun i : Fin k => algebraMap R A (g i)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun t => ?_) i
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨t, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span ⟨0, rfl⟩
      · rw [Ideal.span_le]; rintro _ ⟨t, rfl⟩; exact Ideal.subset_span ⟨t.succ, rfl⟩
  have hqB_eq : qB = (Ideal.span (Set.range fun i : Fin (k + 1) => algebraMap R A (g_all i))).map π_E := by
    rw [hspan_all, Ideal.map_sup]
    have hE0 : E_id.map π_E = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha; change Ideal.Quotient.mk E_id a = 0; exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [hE0, bot_sup_eq, Ideal.map_span]
    change Ideal.span (Set.range gB) = Ideal.span (π_E '' Set.range fun i : Fin k => algebraMap R A (g i))
    congr 1; ext b
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨algebraMap R A (g i), ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  have hlen_qB : Module.length B (B ⧸ qB) ≤ ((D_E * D₀ ^ k : ℕ) : ℕ∞) := by
    rw [hqB_eq]
    exact (hlen_B_le_A _ (by rw [hspan_all]; exact le_sup_left)).le.trans hlen_all
  have htarget_eq : ((I_raw.map (algebraMap R A)).map π_E) ^ n =
      (E_id ⊔ (I_raw.map (algebraMap R A)) ^ n).map π_E := by
    have hE0 : E_id.map π_E = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha; change Ideal.Quotient.mk E_id a = 0; exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [Ideal.map_sup, hE0, bot_sup_eq]
    exact (Ideal.map_pow (R := A) (S := A ⧸ E_id) π_E (I_raw.map (algebraMap R A)) n).symm
  rw [← hlen_B_le_A _ le_sup_left, ← htarget_eq]
  calc Module.length B (B ⧸ ((I_raw.map (algebraMap R A)).map π_E) ^ n)
      ≤ Module.length B (B ⧸ qB ^ n) :=
        Module.length_le_of_surjective (Submodule.factor (by
          clear htarget_eq hlen_qB hqB_eq hspan_all hlen_B_le_A hlen_all hprod_D hg_all_reg hg_all_list hg_all_deg D_all hg_reg hg_deg hg_I hstep hdepth_E₀ hE₀_reg hE₀_loc_ne hE₀_mem_m
          induction n with
          | zero => exact le_rfl
          | succ m ihm => rw [Submodule.pow_succ, Submodule.pow_succ]; exact Ideal.mul_mono ihm hqB_le))
          (Submodule.factor_surjective _)
    _ ≤ (Nat.choose (n + k - 1) k : ℕ∞) * Module.length B (B ⧸ qB) :=
        length_quot_pow_le_choose_mul hk gB n
    _ ≤ (Nat.choose (n + k - 1) k : ℕ∞) * ((D_E * D₀ ^ k : ℕ) : ℕ∞) :=
        mul_le_mul_of_nonneg_left hlen_qB bot_le
    _ = ((Nat.choose (n + k - 1) k * (D_E * D₀ ^ k) : ℕ) : ℕ∞) := by push_cast; rfl

theorem unweighted_bezout_mod_one_multiplicity_le [Infinite K] {k : ℕ} (hk : 1 ≤ k)
    (D₀ : ℕ) (E₀ : MvPolynomial (Fin (k + 1)) K) (hE₀_ne : E₀ ≠ 0)
    (hE₀_deg : E₀.totalDegree ≤ D₀)
    (I_raw : Ideal (MvPolynomial (Fin (k + 1)) K))
    (G_set : Set (MvPolynomial (Fin (k + 1)) K))
    (hI_span : I_raw = Ideal.span G_set)
    (hG_deg : ∀ g ∈ G_set, g.totalDegree ≤ D₀)
    (hmin : originIdeal K (k + 1) ∈ (Ideal.span {E₀} ⊔ I_raw).minimalPrimes)
    (n : ℕ) :
    let R := MvPolynomial (Fin (k + 1)) K
    let A := Localization.AtPrime (originIdeal K (k + 1))
    Module.length A (A ⧸ (Ideal.span {algebraMap R A E₀} ⊔ (I_raw.map (algebraMap R A)) ^ n)) ≤
      ((Nat.choose (n + k - 1) k * D₀ ^ (k + 1) : ℕ) : ℕ∞) := by
  have h := unweighted_bezout_mod_one_two_deg (K := K) hk D₀ D₀ E₀ hE₀_ne hE₀_deg I_raw G_set hI_span hG_deg hmin n
  simpa only [← pow_succ'] using h

end UnweightedBezout

/-! ### Section 5a: Contraction Length Monotonicity, Origin `finrank = length`, & Power Substitution `X_a = Y_a^{e_a}` -/

section PowerSubstitutionAndBaseChange

variable {K : Type*} [Field K]

/-- **Ideal-contraction monotonicity of `Module.length`:**
If `φ : A →+* B` satisfies `(L.map φ).comap φ = L` for every ideal `L ≥ J` of `A`, then
`Module.length A (A ⧸ J) ≤ Module.length B (B ⧸ J.map φ)`. -/
lemma length_le_of_comap_map_eq {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (J : Ideal A)
    (hcontr : ∀ L : Ideal A, J ≤ L → (L.map φ).comap φ = L) :
    Module.length A (A ⧸ J) ≤ Module.length B (B ⧸ J.map φ) := by
  rw [Module.length_eq_height, Module.length_eq_height, Order.height, Order.height]
  refine iSup₂_le fun s _ => ?_
  -- Lift each `s i : Submodule A (A ⧸ J)` to an ideal `L i ≥ J`, map to `B`, and quotient by `J.map φ`!
  let L : Fin (s.length + 1) → Ideal A := fun i => (s i).comap J.mkQ
  have hL_ge : ∀ i, J ≤ L i := fun i a ha => by
    change Ideal.Quotient.mk J a ∈ s i
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha]; exact (s i).zero_mem
  have hL_strict : StrictMono L := by
    intro i j hij
    have hle : L i ≤ L j := fun a ha => s.strictMono.monotone hij.le ha
    refine lt_of_le_of_ne hle fun heq => ?_
    have hs_eq : s i = s j := by
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact SetLike.ext_iff.mp heq a
    exact ne_of_lt (s.strictMono hij) hs_eq
  let tFun : Fin (s.length + 1) → Submodule B (B ⧸ J.map φ) := fun i =>
    Submodule.map (J.map φ).mkQ ((L i).map φ)
  have ht_strict : StrictMono tFun := by
    intro i j hij
    have hle : tFun i ≤ tFun j := Submodule.map_mono (Ideal.map_mono (hL_strict hij).le)
    refine lt_of_le_of_ne hle fun heq => ?_
    -- Since `J.map φ ≤ (L i).map φ` and `J.map φ ≤ (L j).map φ`, equality of images implies `(L i).map φ = (L j).map φ`!
    have hmap_eq : (L i).map φ = (L j).map φ := by
      apply le_antisymm (Ideal.map_mono (hL_strict hij).le)
      intro b hb
      have hmem : (J.map φ).mkQ b ∈ tFun i := by
        rw [heq]; exact ⟨b, hb, rfl⟩
      obtain ⟨b', hb', hmk⟩ := hmem
      have hsub : b - b' ∈ J.map φ := by
        rw [← Ideal.Quotient.eq]; exact hmk.symm
      have : b = b' + (b - b') := by ring
      rw [this]
      have hJ_le : J.map φ ≤ (L i).map φ := Ideal.map_mono (hL_ge i)
      exact Ideal.add_mem _ hb' (hJ_le hsub)
    have hL_eq : L i = L j := by
      rw [← hcontr (L i) (hL_ge i), ← hcontr (L j) (hL_ge j), hmap_eq]
    exact ne_of_lt (hL_strict hij) hL_eq
  let t : LTSeries (Submodule B (B ⧸ J.map φ)) :=
    { length := s.length
      toFun := tFun
      step := fun i => ht_strict Fin.castSucc_lt_succ }
  exact le_iSup₂_of_le t (le_top : t.last ≤ ⊤) le_rfl

/-- For ANY `K`-algebra `A` and finite-dimensional `A`-module `M`, `Module.length A M ≤ finrank K M`. -/
lemma length_le_finrank_of_finite {A M : Type*} [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] [Module.Finite K M] :
    Module.length A M ≤ (Module.finrank K M : ℕ∞) := by
  rw [Module.length_eq_height, Order.height]
  refine iSup₂_le fun s _ => ?_
  have hstep : ∀ i : Fin (s.length + 1), i.1 ≤ Module.finrank K ((s i).restrictScalars K) := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm' : m < s.length + 1 := Nat.lt_of_succ_lt hm
      have hlt : (s ⟨m, hm'⟩).restrictScalars K < (s ⟨m + 1, hm⟩).restrictScalars K :=
        s.strictMono (show (⟨m, hm'⟩ : Fin (s.length + 1)) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      have h1 := ih hm'
      dsimp only at h1 ⊢
      omega
  have hlast := hstep ⟨s.length, Nat.lt_succ_self _⟩
  dsimp only at hlast
  have htop := Submodule.finrank_le ((s ⟨s.length, Nat.lt_succ_self _⟩).restrictScalars K)
  exact_mod_cast (hlast.trans htop)

/-- The residue field of `A = Localization.AtPrime (originIdeal K d)` is `1`-dimensional over `K`. -/
lemma finrank_origin_residue_field (d : ℕ) :
    let A := Localization.AtPrime (originIdeal K d)
    Module.Finite K (A ⧸ IsLocalRing.maximalIdeal A) ∧
    Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 := by
  intro A
  let R := MvPolynomial (Fin d) K
  let 𝔪₀ := originIdeal K d
  -- Every `a ∈ A` is congruent mod `maximalIdeal A` to `algebraMap K A c` for some `c : K`!
  have hsurj : Function.Surjective (Algebra.linearMap K (A ⧸ IsLocalRing.maximalIdeal A)) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Localization.induction_on a ?_
    rintro ⟨r, u⟩
    have hu0 : MvPolynomial.eval 0 u.1 ≠ 0 := by
      intro h0
      have hu_mem : u.1 ∈ 𝔪₀ := by
        have hker : ∀ p : R, p - MvPolynomial.C (MvPolynomial.eval 0 p) ∈ 𝔪₀ := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq =>
            have : p + q - MvPolynomial.C (MvPolynomial.eval 0 (p + q)) =
                (p - MvPolynomial.C (MvPolynomial.eval 0 p)) + (q - MvPolynomial.C (MvPolynomial.eval 0 q)) := by
              rw [map_add, map_add]; ring
            rw [this]; exact Ideal.add_mem _ hp hq
          | mul_X p i _ =>
            have : MvPolynomial.eval 0 (p * MvPolynomial.X i) = 0 := by simp
            rw [this, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)
        have h1 := hker u.1
        rwa [h0, map_zero, sub_zero] at h1
      exact u.2 hu_mem
    let c : K := MvPolynomial.eval 0 r / MvPolynomial.eval 0 u.1
    refine ⟨c, ?_⟩
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (algebraMap K A c) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (Localization.mk r u)
    rw [Ideal.Quotient.eq]
    have hdiff : algebraMap K A c - Localization.mk r u =
        algebraMap R A (MvPolynomial.C c * u.1 - r) * Localization.mk 1 u := by
      have hu_spec : algebraMap R A u.1 * Localization.mk 1 u = 1 := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_spec', map_one]
      have hru : algebraMap R A r * Localization.mk 1 u = Localization.mk r u := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
      rw [map_sub, map_mul, sub_mul, mul_assoc, hu_spec, mul_one, hru]
      rfl
    rw [hdiff, ← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap R A) ?_)
    -- Show `C c * u.1 - r ∈ 𝔪₀` (its `eval 0` is `0`!)
    have hev0 : MvPolynomial.eval 0 (MvPolynomial.C c * u.1 - r) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.eval_C, c]
      rw [div_mul_cancel₀ _ hu0, sub_self]
    have hker : ∀ p : R, p - MvPolynomial.C (MvPolynomial.eval 0 p) ∈ 𝔪₀ := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c' => simp
      | add p q hp hq =>
        have : p + q - MvPolynomial.C (MvPolynomial.eval 0 (p + q)) =
            (p - MvPolynomial.C (MvPolynomial.eval 0 p)) + (q - MvPolynomial.C (MvPolynomial.eval 0 q)) := by
          rw [map_add, map_add]; ring
        rw [this]; exact Ideal.add_mem _ hp hq
      | mul_X p i _ =>
        have : MvPolynomial.eval 0 (p * MvPolynomial.X i) = 0 := by simp
        rw [this, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)
    have h1 := hker (MvPolynomial.C c * u.1 - r)
    rwa [hev0, map_zero, sub_zero] at h1
  haveI hnt : Nontrivial (A ⧸ IsLocalRing.maximalIdeal A) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hinj : Function.Injective (Algebra.linearMap K (A ⧸ IsLocalRing.maximalIdeal A)) :=
    RingHom.injective (algebraMap K (A ⧸ IsLocalRing.maximalIdeal A))
  let e : K ≃ₗ[K] (A ⧸ IsLocalRing.maximalIdeal A) := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_self]⟩

/-- For `A = Localization.AtPrime (originIdeal K d)` and ANY `A`-module `M` of finite length
(`Module.length A M < ⊤`), `M` is finite-dimensional over `K` and `Module.finrank K M = (Module.length A M).toNat`. -/
lemma finrank_eq_length_of_origin {d : ℕ}
    {M : Type _} [AddCommGroup M]
    [Module (Localization.AtPrime (originIdeal K d)) M]
    [Module K M] [IsScalarTower K (Localization.AtPrime (originIdeal K d)) M]
    (hfin : Module.length (Localization.AtPrime (originIdeal K d)) M ≠ ⊤) :
    Module.Finite K M ∧
    (Module.finrank K M : ℕ∞) = Module.length (Localization.AtPrime (originIdeal K d)) M := by
  let A := Localization.AtPrime (originIdeal K d)
  have hfinA : Module.length A M ≠ ⊤ := hfin
  obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp hfinA
  -- Induction on `L`!
  suffices ∀ (L : ℕ) (M' : Type _) [AddCommGroup M'] [Module A M'] [Module K M'] [IsScalarTower K A M'],
      Module.length A M' = L → Module.Finite K M' ∧ Module.finrank K M' = L by
    obtain ⟨hF, hfr⟩ := this L M hL.symm
    exact ⟨hF, by rw [hfr, hL]⟩
  intro L
  induction L with
  | zero =>
    intro M _ _ _ _ hlen
    haveI : Subsingleton M := Module.length_eq_zero_iff.mp hlen
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ L ih =>
    intro M _ _ _ _ hlen
    -- Extract a maximal proper `A`-submodule `N < ⊤` with `Module.length A N = L` and `M ⧸ N` simple!
    have hgt : (L : ℕ∞) < Module.length A M := by rw [hlen]; exact_mod_cast Nat.lt_succ_self L
    rw [Module.length_eq_height, Order.height] at hgt
    have hex_s : ∃ s : LTSeries (Submodule A M), s.length = L + 1 := by
      by_contra hall; push Not at hall
      have hle : Module.length A M ≤ L := by
        rw [Module.length_eq_height, Order.height]
        refine iSup₂_le fun s _ => ?_
        have hle_L1 : (s.length : ℕ∞) ≤ (L + 1 : ℕ) := by
          rw [← hlen, Module.length_eq_height, Order.height]
          exact le_iSup₂_of_le s (le_top : s.last ≤ ⊤) le_rfl
        have hnat : s.length ≤ L + 1 := by exact_mod_cast hle_L1
        have hne := hall s
        exact_mod_cast (show s.length ≤ L by omega)
      rw [hlen] at hle
      have : L + 1 ≤ L := by exact_mod_cast hle
      omega
    obtain ⟨s, hs_len⟩ := hex_s
    let N : Submodule A M := s ⟨L, by omega⟩
    have hN_lt : N < ⊤ := lt_of_lt_of_le (s.strictMono (show (⟨L, by omega⟩ : Fin (s.length + 1)) < ⟨L + 1, by omega⟩ from by simp)) le_top
    -- `M ⧸ N` is simple (length 1) and `length A N = L`!
    have hlen_add : Module.length A M = Module.length A N + Module.length A (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.injective_subtype N)
        (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    have hlen_N_ge : (L : ℕ∞) ≤ Module.length A N := by
      rw [Module.length_eq_height, Order.height]
      let sN : LTSeries (Submodule A N) :=
        { length := L
          toFun := fun i => (s ⟨i.1, by omega⟩).comap N.subtype
          step := fun i => by
            have hlt := s.strictMono (show (⟨i.1, by omega⟩ : Fin (s.length + 1)) < ⟨i.1 + 1, by omega⟩ from by simp)
            have hle_N : s ⟨i.1 + 1, by omega⟩ ≤ N :=
              s.strictMono.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (s.length + 1)) ≤ ⟨L, by omega⟩ from Nat.succ_le_of_lt i.2)
            refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq => ?_
            have hex : ∃ y ∈ s ⟨i.1 + 1, by omega⟩, y ∉ s ⟨i.1, by omega⟩ := by
              by_contra hall; push Not at hall; exact ne_of_lt hlt (le_antisymm hlt.le hall)
            obtain ⟨y, hy1, hy0⟩ := hex
            have hyN : y ∈ N := hle_N hy1
            have : (⟨y, hyN⟩ : N) ∈ (s ⟨i.1, by omega⟩).comap N.subtype := by
              rw [heq]; exact hy1
            exact hy0 this }
      exact le_iSup₂_of_le sN (le_top : sN.last ≤ ⊤) le_rfl
    have hlen_Q_ge : (1 : ℕ∞) ≤ Module.length A (M ⧸ N) := by
      have hnt : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hN_lt)
      rw [ENat.one_le_iff_ne_zero, ne_eq, Module.length_eq_zero_iff]
      exact not_subsingleton_iff_nontrivial.mpr hnt
    have hlen_N_eq : Module.length A N = L := by
      apply le_antisymm _ hlen_N_ge
      by_contra hgtN; push Not at hgtN
      have hge1 : ((L + 1 : ℕ) : ℕ∞) ≤ Module.length A N := by
        cases hn : Module.length A N with
        | top => exact le_top
        | coe n =>
          rw [hn] at hgtN
          have : L < n := by exact_mod_cast hgtN
          exact_mod_cast (show L + 1 ≤ n by omega)
      have hge2 : ((L + 2 : ℕ) : ℕ∞) ≤ Module.length A M := by
        rw [hlen_add]
        calc ((L + 2 : ℕ) : ℕ∞) = ((L + 1 : ℕ) : ℕ∞) + 1 := by rw [Nat.cast_add]; rfl
          _ ≤ Module.length A N + Module.length A (M ⧸ N) := add_le_add hge1 hlen_Q_ge
      rw [hlen] at hge2
      have : L + 2 ≤ L + 1 := by exact_mod_cast hge2
      omega
    have hlen_Q_eq : Module.length A (M ⧸ N) = 1 := by
      apply le_antisymm _ hlen_Q_ge
      by_contra hgtQ; push Not at hgtQ
      have hge2 : (2 : ℕ∞) ≤ Module.length A (M ⧸ N) := by
        cases hq : Module.length A (M ⧸ N) with
        | top => exact le_top
        | coe n =>
          rw [hq] at hgtQ
          have : 1 < n := by exact_mod_cast hgtQ
          exact_mod_cast (show 2 ≤ n by omega)
      have htot : ((L + 2 : ℕ) : ℕ∞) ≤ Module.length A M := by
        rw [hlen_add, hlen_N_eq]
        calc ((L + 2 : ℕ) : ℕ∞) = (L : ℕ∞) + 2 := by rw [Nat.cast_add]; rfl
          _ ≤ (L : ℕ∞) + Module.length A (M ⧸ N) := add_le_add_right hge2 _
      rw [hlen] at htot
      have : L + 2 ≤ L + 1 := by exact_mod_cast htot
      omega
    -- Since `Module.length A (M ⧸ N) = 1`, `M ⧸ N` is a simple `A`-module, so `M ⧸ N ≃ₗ[A] A ⧸ maximalIdeal A`!
    have hQ_iso : Nonempty ((A ⧸ IsLocalRing.maximalIdeal A) ≃ₗ[A] (M ⧸ N)) := by
      haveI hntQ : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr (ne_of_lt hN_lt)
      obtain ⟨x, hx0⟩ := exists_ne (0 : M ⧸ N)
      let ψ : A →ₗ[A] (M ⧸ N) := LinearMap.toSpanSingleton A (M ⧸ N) x
      have hrange_ne_bot : LinearMap.range ψ ≠ ⊥ := by
        intro hbot
        have : x ∈ LinearMap.range ψ := ⟨1, by simp [ψ]⟩
        rw [hbot] at this; exact hx0 this
      have hrange_top : LinearMap.range ψ = ⊤ := by
        by_contra hne
        have hlt1 : (⊥ : Submodule A (M ⧸ N)) < LinearMap.range ψ := bot_lt_iff_ne_bot.mpr hrange_ne_bot
        have hlt2 : LinearMap.range ψ < ⊤ := lt_top_iff_ne_top.mpr hne
        let s2 : LTSeries (Submodule A (M ⧸ N)) :=
          { length := 2
            toFun := ![⊥, LinearMap.range ψ, ⊤]
            step := fun i => by
              fin_cases i
              · exact hlt1
              · exact hlt2 }
        have hge2 : (2 : ℕ∞) ≤ Module.length A (M ⧸ N) := by
          rw [Module.length_eq_height, Order.height]
          exact le_iSup₂_of_le s2 (le_top : s2.last ≤ ⊤) le_rfl
        rw [hlen_Q_eq] at hge2; exact absurd hge2 (by decide)
      have hker_max : LinearMap.ker ψ = IsLocalRing.maximalIdeal A := by
        have hne_top : LinearMap.ker ψ ≠ ⊤ := by
          intro htop
          have : (1 : A) ∈ LinearMap.ker ψ := htop.symm ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this
          exact hx0 this
        refine le_antisymm (IsLocalRing.le_maximalIdeal hne_top) ?_
        by_contra hnotle
        have hlt : LinearMap.ker ψ < IsLocalRing.maximalIdeal A :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hne_top) (fun h => hnotle h.symm.le)
        -- Then `maximalIdeal A` maps to a proper nonzero submodule of `M ⧸ N`, contradicting `length = 1`!
        let P_im : Submodule A (M ⧸ N) := Submodule.map ψ (IsLocalRing.maximalIdeal A)
        have hP_ne_bot : P_im ≠ ⊥ := by
          obtain ⟨a, ha_m, ha_notk⟩ : ∃ a ∈ IsLocalRing.maximalIdeal A, a ∉ LinearMap.ker ψ := by
            by_contra hall; push Not at hall; exact ne_of_lt hlt (le_antisymm hlt.le hall)
          intro hbot
          have : ψ a ∈ P_im := ⟨a, ha_m, rfl⟩
          rw [hbot] at this; exact ha_notk this
        have hP_ne_top : P_im ≠ ⊤ := by
          intro htop
          have : x ∈ P_im := htop.symm ▸ Submodule.mem_top
          obtain ⟨a, ha_m, ha_eq⟩ := this
          have h1a : 1 - a ∈ LinearMap.ker ψ := by
            rw [LinearMap.mem_ker, map_sub, LinearMap.toSpanSingleton_apply, one_smul, ha_eq, sub_self]
          have h1m : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
            have : (1 : A) = (1 - a) + a := by ring
            rw [this]; exact Ideal.add_mem _ (hlt.le h1a) ha_m
          exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        let s2 : LTSeries (Submodule A (M ⧸ N)) :=
          { length := 2
            toFun := ![⊥, P_im, ⊤]
            step := fun i => by fin_cases i <;> simp [bot_lt_iff_ne_bot.mpr hP_ne_bot, lt_top_iff_ne_top.mpr hP_ne_top] }
        have hge2 : (2 : ℕ∞) ≤ Module.length A (M ⧸ N) := by
          rw [Module.length_eq_height, Order.height]
          exact le_iSup₂_of_le s2 (le_top : s2.last ≤ ⊤) le_rfl
        rw [hlen_Q_eq] at hge2; exact absurd hge2 (by decide)
      exact ⟨(Submodule.quotEquivOfEq _ _ hker_max.symm).trans
        (ψ.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp hrange_top))⟩
    obtain ⟨eQ⟩ := hQ_iso
    obtain ⟨hfin_res, hfr_res⟩ := finrank_origin_residue_field (K := K) d
    haveI := hfin_res
    let eQ_K : (A ⧸ IsLocalRing.maximalIdeal A) ≃ₗ[K] (M ⧸ N) := eQ.restrictScalars K
    haveI hfin_Q : Module.Finite K (M ⧸ N) := Module.Finite.equiv eQ_K
    have hfr_Q : Module.finrank K (M ⧸ N) = 1 := by rw [← eQ_K.finrank_eq, hfr_res]
    obtain ⟨hfin_N, hfr_N⟩ := ih N hlen_N_eq
    haveI := hfin_N
    haveI : Module.Finite K (N.restrictScalars K) := hfin_N
    haveI : Module.Finite K (M ⧸ N.restrictScalars K) := hfin_Q
    haveI hfin_M : Module.Finite K M :=
      Module.Finite.of_submodule_quotient (N.restrictScalars K)
    refine ⟨hfin_M, ?_⟩
    have hrn := Submodule.finrank_quotient_add_finrank (N.restrictScalars K)
    change Module.finrank K (M ⧸ N) + Module.finrank K N = Module.finrank K M at hrn
    omega

/-- **Power-substitution ring endomorphism `ψ_R : K[X_0,...,X_{d-1}] →ₐ[K] K[X_0,...,X_{d-1}]`
sending `X_a ↦ X_a ^ (e a)`.** -/
def powerSubstAlgHom {d : ℕ} (e : Fin d → ℕ) :
    MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.aeval fun a => (MvPolynomial.X a) ^ (e a)

lemma eval_zero_powerSubstAlgHom {d : ℕ} (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a)
    (f : MvPolynomial (Fin d) K) :
    MvPolynomial.eval 0 (powerSubstAlgHom e f) = MvPolynomial.eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [powerSubstAlgHom]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p a _ =>
    have hea : e a ≠ 0 := by have := he a; omega
    simp only [map_mul, powerSubstAlgHom, MvPolynomial.aeval_X, map_pow, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow hea, mul_zero]

lemma mem_originIdeal_iff_eval_zero {d : ℕ} (f : MvPolynomial (Fin d) K) :
    f ∈ originIdeal K d ↔ MvPolynomial.eval 0 f = 0 := by
  constructor
  · intro hf
    exact Submodule.span_induction (p := fun y _ => MvPolynomial.eval 0 y = 0)
      (by rintro _ ⟨i, rfl⟩; simp)
      (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero])
      hf
  · intro hf0
    have hsub : ∀ p : MvPolynomial (Fin d) K, p - MvPolynomial.C (MvPolynomial.eval 0 p) ∈ originIdeal K d := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        have : p + q - MvPolynomial.C (MvPolynomial.eval 0 (p + q)) =
            (p - MvPolynomial.C (MvPolynomial.eval 0 p)) + (q - MvPolynomial.C (MvPolynomial.eval 0 q)) := by
          rw [map_add, map_add]; ring
        rw [this]; exact Ideal.add_mem _ hp hq
      | mul_X p i _ =>
        have : MvPolynomial.eval 0 (p * MvPolynomial.X i) = 0 := by simp
        rw [this, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)
    have h1 := hsub f
    rwa [hf0, map_zero, sub_zero] at h1

/-- Induced local ring endomorphism `ψ : A →+* A` on `A = Localization.AtPrime (originIdeal K d)`
for the power substitution `X_a ↦ X_a ^ (e a)`. -/
def powerSubstLoc {d : ℕ} (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a) :
    Localization.AtPrime (originIdeal K d) →+* Localization.AtPrime (originIdeal K d) :=
  IsLocalization.map (M := (originIdeal K d).primeCompl) (T := (originIdeal K d).primeCompl)
    (Localization.AtPrime (originIdeal K d)) (powerSubstAlgHom (K := K) e).toRingHom
    (by
      intro r hr
      change powerSubstAlgHom (K := K) e r ∉ originIdeal K d
      rw [mem_originIdeal_iff_eval_zero, eval_zero_powerSubstAlgHom e he, ← mem_originIdeal_iff_eval_zero]
      exact hr)

lemma powerSubstLoc_algebraMap {d : ℕ} (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a)
    (f : MvPolynomial (Fin d) K) :
    powerSubstLoc e he (algebraMap (MvPolynomial (Fin d) K) (Localization.AtPrime (originIdeal K d)) f) =
      algebraMap (MvPolynomial (Fin d) K) (Localization.AtPrime (originIdeal K d)) (powerSubstAlgHom e f) :=
  IsLocalization.map_eq (M := (originIdeal K d).primeCompl) (T := (originIdeal K d).primeCompl) _ f

/-- **Power-substitution length multiplication theorem (`powerSubst_length_mul_le`):**
For `e : Fin d → ℕ` with `∀ a, 1 ≤ e a` and ANY ideal `J` of `A = Localization.AtPrime (originIdeal K d)`:
`(∏ a, e a : ℕ∞) * Module.length A (A ⧸ J) ≤ Module.length A (A ⧸ J.map (powerSubstLoc e he))`. -/
theorem powerSubst_length_mul_le {d : ℕ} (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a)
    (J : Ideal (Localization.AtPrime (originIdeal K d))) :
    let A := Localization.AtPrime (originIdeal K d)
    ((∏ a : Fin d, e a : ℕ) : ℕ∞) * Module.length A (A ⧸ J) ≤
      Module.length A (A ⧸ J.map (powerSubstLoc e he)) := by
  intro A
  let R := MvPolynomial (Fin d) K
  let ψR : R →ₐ[K] R := powerSubstAlgHom e
  let ψ : A →+* A := powerSubstLoc e he
  let Box : Finset (Fin d → ℕ) := Fintype.piFinset fun a : Fin d => Finset.range (e a)
  have hBox_card : Box.card = ∏ a : Fin d, e a := by
    simp [Box, Fintype.card_piFinset]
  let monY : (Fin d → ℕ) → R := fun r => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r) (1 : K)
  have hψR_mon : ∀ (α : Fin d →₀ ℕ) (c : K),
      ψR (MvPolynomial.monomial α c) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => α a * e a) c := by
    intro α c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hrhs : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => α a * e a) c =
        MvPolynomial.C c * ∏ a : Fin d, (MvPolynomial.X a : R) ^ (α a * e a) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
    rw [hrhs]
    have hC : ψR (MvPolynomial.C c) = MvPolynomial.C c := by
      exact MvPolynomial.aeval_C _ c
    rw [hC]; congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]
    change (MvPolynomial.aeval (fun a => (MvPolynomial.X a : R) ^ (e a)) (MvPolynomial.X a)) ^ (α a) = _
    rw [MvPolynomial.aeval_X, ← pow_mul, mul_comm (e a) (α a)]
  let comp : R → (Fin d → ℕ) → R := fun f r =>
    ∑ β ∈ f.support.filter (fun β => ∀ a, β a % e a = r a),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => β a / e a) (f.coeff β)
  have hcoeff_ψR_mul : ∀ (g : R) (r : Fin d → ℕ) (_hr : r ∈ Box) (β : Fin d →₀ ℕ),
      (ψR g * monY r).coeff β =
        if ∀ a, β a % e a = r a then g.coeff (Finsupp.equivFunOnFinite.symm fun a => β a / e a) else 0 := by
    intro g r hr β
    have hr_lt : ∀ a, r a < e a := fun a => Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) a)
    conv_lhs => rw [g.as_sum, map_sum, Finset.sum_mul]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ α ∈ g.support,
        (ψR (MvPolynomial.monomial α (g.coeff α)) * monY r).coeff β =
          if (∀ a, α a * e a + r a = β a) then g.coeff α else 0 := by
      intro α _
      dsimp only [monY]; rw [hψR_mon, MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.equivFunOnFinite.symm (fun a => α a * e a) + Finsupp.equivFunOnFinite.symm r = β) ↔
          (∀ a, α a * e a + r a = β a) := by
        constructor
        · intro h a; have := congrArg (fun x : Fin d →₀ ℕ => x a) h; simpa using this
        · intro h; ext a; simpa using h a
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hmod : ∀ a, β a % e a = r a
    · rw [if_pos hmod]
      let qβ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => β a / e a
      by_cases hq : qβ ∈ g.support
      · rw [Finset.sum_eq_single qβ]
        · rw [if_pos]
          intro a
          have h1 : qβ a = β a / e a := rfl
          rw [h1, mul_comm, ← hmod a, Nat.div_add_mod]
        · intro α _ hne
          rw [if_neg]
          intro hall; apply hne; ext a
          have h1 := hall a
          have h2 : (α a * e a + r a) / e a = α a := by
            rw [Nat.add_div_of_dvd_right (dvd_mul_left (e a) (α a)),
              Nat.mul_div_cancel _ (by have := he a; omega),
              Nat.div_eq_of_lt (hr_lt a), add_zero]
          change α a = β a / e a
          rw [← h1, h2]
        · intro h; exact absurd hq h
      · rw [MvPolynomial.notMem_support_iff.mp hq]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [if_neg]
        intro hall; apply hq
        have heq : α = qβ := by
          ext a
          have h1 := hall a
          have h2 : (α a * e a + r a) / e a = α a := by
            rw [Nat.add_div_of_dvd_right (dvd_mul_left (e a) (α a)),
              Nat.mul_div_cancel _ (by have := he a; omega),
              Nat.div_eq_of_lt (hr_lt a), add_zero]
          change α a = β a / e a
          rw [← h1, h2]
        rwa [← heq]
    · rw [if_neg hmod]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [if_neg]
      intro hall; apply hmod; intro a
      rw [← hall a, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hr_lt a)]
  have hdecomp : ∀ f : R, f = ∑ r ∈ Box, ψR (comp f r) * monY r := by
    intro f; ext β
    rw [MvPolynomial.coeff_sum]
    let rβ : Fin d → ℕ := fun a => β a % e a
    have hrβ_mem : rβ ∈ Box := Fintype.mem_piFinset.mpr fun a =>
      Finset.mem_range.mpr (Nat.mod_lt (β a) (by have := he a; omega))
    rw [Finset.sum_eq_single rβ]
    · rw [hcoeff_ψR_mul _ rβ hrβ_mem β, if_pos (fun _ => rfl)]
      dsimp only [comp]; rw [MvPolynomial.coeff_sum]
      by_cases hβ : β ∈ f.support
      · rw [Finset.sum_eq_single β]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro γ hγ hne
          have hγ_mod : ∀ a, γ a % e a = rβ a := (Finset.mem_filter.mp hγ).2
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro hdiv; apply hne; ext a
          have h1 : γ a / e a = β a / e a := congrArg (fun x : Fin d →₀ ℕ => x a) hdiv
          have h2 : γ a % e a = β a % e a := hγ_mod a
          rw [← Nat.div_add_mod (γ a) (e a), ← Nat.div_add_mod (β a) (e a), h1, h2]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hβ, fun _ => rfl⟩) h
      · rw [MvPolynomial.notMem_support_iff.mp hβ]
        symm
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hγ_mod : ∀ a, γ a % e a = rβ a := (Finset.mem_filter.mp hγ).2
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hdiv; apply hβ
        have heq : γ = β := by
          ext a
          have h1 : γ a / e a = β a / e a := congrArg (fun x : Fin d →₀ ℕ => x a) hdiv
          have h2 : γ a % e a = β a % e a := hγ_mod a
          rw [← Nat.div_add_mod (γ a) (e a), ← Nat.div_add_mod (β a) (e a), h1, h2]
        exact heq ▸ (Finset.mem_filter.mp hγ).1
    · intro r hr hne
      rw [hcoeff_ψR_mul _ r hr β, if_neg]
      intro hall; apply hne; ext a; exact (hall a).symm
    · intro h; exact absurd hrβ_mem h
  have huniq : ∀ (g : (Fin d → ℕ) → R),
      (∑ r ∈ Box, ψR (g r) * monY r) = 0 → ∀ r ∈ Box, g r = 0 := by
    intro g hg r hr
    have hr_lt : ∀ a, r a < e a := fun a => Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) a)
    ext α
    let β : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => α a * e a + r a
    have h0 := congrArg (fun p : R => p.coeff β) hg
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at h0
    have hmod_β : ∀ a, β a % e a = r a := fun a => by
      change (α a * e a + r a) % e a = r a
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hr_lt a)]
    have hdiv_β : (Finsupp.equivFunOnFinite.symm fun a => β a / e a) = α := by
      ext a
      change (α a * e a + r a) / e a = α a
      rw [Nat.add_div_of_dvd_right (dvd_mul_left (e a) (α a)),
        Nat.mul_div_cancel _ (by have := he a; omega), Nat.div_eq_of_lt (hr_lt a), add_zero]
    rw [Finset.sum_eq_single r] at h0
    · rw [hcoeff_ψR_mul _ r hr β, if_pos hmod_β, hdiv_β] at h0
      exact h0
    · intro r' hr' hne
      rw [hcoeff_ψR_mul _ r' hr' β, if_neg]
      intro hall; apply hne; ext a; rw [← hall a, hmod_β a]
    · intro h; exact absurd hr h
  have hmem_split : ∀ (I_R : Ideal R) (g : (Fin d → ℕ) → R),
      (∑ r ∈ Box, ψR (g r) * monY r) ∈ I_R.map ψR.toRingHom → ∀ r ∈ Box, g r ∈ I_R := by
    intro I_R g hmem
    have hcomp_mem : ∀ y ∈ I_R.map ψR.toRingHom, ∀ r ∈ Box, comp y r ∈ I_R := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ∀ r ∈ Box, comp y r ∈ I_R) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨f, hfI, rfl⟩ r hr
        let r0 : Fin d → ℕ := fun _ => 0
        have hr0_mem : r0 ∈ Box := Fintype.mem_piFinset.mpr fun a =>
          Finset.mem_range.mpr (show 0 < e a by have := he a; omega)
        have hdiff : ∑ s ∈ Box, ψR (comp (ψR f) s - if s = r0 then f else 0) * monY s = 0 := by
          have h1 : ∑ s ∈ Box, ψR (comp (ψR f) s) * monY s = ψR f := (hdecomp (ψR f)).symm
          have h2 : ∑ s ∈ Box, ψR (if s = r0 then f else 0) * monY s = ψR f := by
            rw [Finset.sum_eq_single r0]
            · dsimp only [monY, r0]
              have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin d => 0) = 0 := by ext a; rfl
              rw [if_pos rfl, h0, MvPolynomial.monomial_zero', map_one, mul_one]
            · intro s _ hne; simp [hne]
            · intro h; exact absurd hr0_mem h
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
        have heq := sub_eq_zero.mp (huniq _ hdiff r hr)
        change comp (ψR f) r ∈ I_R
        rw [heq]; split_ifs; exact hfI; exact Ideal.zero_mem _
      · intro r _
        have : comp 0 r = 0 := by simp [comp]
        rw [this]; exact Ideal.zero_mem _
      · intro y₁ y₂ _ _ h1 h2 r hr
        have hdiff : ∑ s ∈ Box, ψR (comp (y₁ + y₂) s - (comp y₁ s + comp y₂ s)) * monY s = 0 := by
          simp only [map_sub, map_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← hdecomp, sub_self]
        have heq := sub_eq_zero.mp (huniq _ hdiff r hr)
        rw [heq]; exact Ideal.add_mem _ (h1 r hr) (h2 r hr)
      · intro c y _ hy_ih r hr
        have hmul_comp : ∃ h : (Fin d → ℕ) → R, (∀ u ∈ Box, h u ∈ I_R) ∧
            c • y = ∑ u ∈ Box, ψR (h u) * monY u := by
          let qst : (Fin d → ℕ) → (Fin d → ℕ) → (Fin d → ℕ) := fun s t a => (s a + t a) / e a
          let rst : (Fin d → ℕ) → (Fin d → ℕ) → (Fin d → ℕ) := fun s t a => (s a + t a) % e a
          have hrst_mem : ∀ s t, rst s t ∈ Box := fun s t =>
            Fintype.mem_piFinset.mpr fun a => Finset.mem_range.mpr (Nat.mod_lt _ (by have := he a; omega))
          have hmon_mul : ∀ s t, monY s * monY t = ψR (monY (qst s t)) * monY (rst s t) := by
            intro s t
            dsimp only [monY]; rw [hψR_mon, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one]
            refine congrArg (fun x => MvPolynomial.monomial x (1 : K)) ?_; ext a
            change s a + t a = ((s a + t a) / e a) * e a + (s a + t a) % e a
            rw [mul_comm, Nat.div_add_mod]
          let h : (Fin d → ℕ) → R := fun u =>
            ∑ s ∈ Box, ∑ t ∈ Box, if rst s t = u then comp c s * comp y t * monY (qst s t) else 0
          refine ⟨h, fun u _ => Ideal.sum_mem _ fun s _ => Ideal.sum_mem _ fun t ht => ?_, ?_⟩
          · split_ifs
            · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hy_ih t ht))
            · exact Ideal.zero_mem _
          · rw [smul_eq_mul]
            conv_lhs => rw [hdecomp c, hdecomp y]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            have hstep1 : ∑ s ∈ Box, ∑ t ∈ Box, (ψR (comp c s) * monY s) * (ψR (comp y t) * monY t) =
                ∑ s ∈ Box, ∑ t ∈ Box, ψR (comp c s * comp y t * monY (qst s t)) * monY (rst s t) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              have : (ψR (comp c s) * monY s) * (ψR (comp y t) * monY t) =
                  ψR (comp c s) * ψR (comp y t) * (monY s * monY t) := by ring
              rw [this, hmon_mul s t, map_mul, map_mul]; ring
            rw [hstep1]
            have hrhs : ∑ u ∈ Box, ψR (h u) * monY u =
                ∑ u ∈ Box, ∑ s ∈ Box, ∑ t ∈ Box,
                  ψR (if rst s t = u then comp c s * comp y t * monY (qst s t) else 0) * monY u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have h1 : ψR (h u) * monY u =
                  (∑ s ∈ Box, ψR (∑ t ∈ Box, if rst s t = u then comp c s * comp y t * monY (qst s t) else 0)) * monY u := by
                dsimp only [h]; rw [map_sum]
              rw [h1, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [map_sum, Finset.sum_mul]
            rw [hrhs]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            symm
            rw [Finset.sum_eq_single (rst s t)]
            · rw [if_pos rfl]
            · intro u _ hne; rw [if_neg (Ne.symm hne), map_zero, zero_mul]
            · intro hnot; exact absurd (hrst_mem s t) hnot
        obtain ⟨h, hhI, hcy⟩ := hmul_comp
        have hdiff : ∑ u ∈ Box, ψR (comp (c • y) u - h u) * monY u = 0 := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hdecomp, ← hcy, sub_self]
        have heq := sub_eq_zero.mp (huniq _ hdiff r hr)
        rw [heq]; exact hhI r hr
    intro r hr
    have hdiff : ∑ s ∈ Box, ψR (comp (∑ t ∈ Box, ψR (g t) * monY t) s - g s) * monY s = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hdecomp, sub_self]
    have heq := sub_eq_zero.mp (huniq _ hdiff r hr)
    rw [← heq]
    exact hcomp_mem _ hmem r hr
  have hadj_norm : ∀ v : R, MvPolynomial.eval 0 v ≠ 0 → ∃ w u : R, MvPolynomial.eval 0 u ≠ 0 ∧ w * v = ψR u := by
    intro v hv0
    let degR : (Fin d → ℕ) → ℕ := fun r => ∑ a : Fin d, r a
    let boxList : List (Fin d → ℕ) := (Box.toList).mergeSort (fun r₁ r₂ => decide (degR r₁ ≤ degR r₂))
    have hperm : boxList.Perm Box.toList := List.mergeSort_perm _ _
    have hnd : boxList.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList Box)
    have hsorted : boxList.Pairwise (fun r₁ r₂ => degR r₁ ≤ degR r₂) := by
      have hp := List.pairwise_mergeSort (le := fun r₁ r₂ => decide (degR r₁ ≤ degR r₂))
        (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (by
          intro a b
          by_cases h : degR a ≤ degR b
          · simp [h]
          · have h' : degR b ≤ degR a := by omega
            simp [h'])
        Box.toList
      exact hp.imp fun h => decide_eq_true_eq.mp h
    let idxEquiv : Fin boxList.length ≃ {r // r ∈ Box} :=
      { toFun := fun i => ⟨boxList[i], Finset.mem_toList.mp (hperm.mem_iff.mp (List.getElem_mem i.2))⟩
        invFun := fun r => ⟨boxList.idxOf r.1, List.idxOf_lt_length_iff.mpr (hperm.mem_iff.mpr (Finset.mem_toList.mpr r.2))⟩
        left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.1 i.2)
        right_inv := fun r => Subtype.ext (List.getElem_idxOf _) }
    let rAt : Fin boxList.length → (Fin d → ℕ) := fun i => (idxEquiv i).1
    have hrAt_mem : ∀ i, rAt i ∈ Box := fun i => (idxEquiv i).2
    let Mv : Matrix (Fin boxList.length) (Fin boxList.length) R :=
      fun s t => comp (v * monY (rAt t)) (rAt s)
    have hMv_eq : ∀ t, v * monY (rAt t) = ∑ s : Fin boxList.length, ψR (Mv s t) * monY (rAt s) := by
      intro t
      conv_lhs => rw [hdecomp (v * monY (rAt t))]
      rw [← Finset.sum_attach Box]
      exact (Fintype.sum_equiv idxEquiv (fun s => ψR (Mv s t) * monY (rAt s))
        (fun r => ψR (comp (v * monY (rAt t)) r.1) * monY r.1) (fun _ => rfl)).symm
    let r0 : Fin d → ℕ := fun _ => 0
    have hr0_mem : r0 ∈ Box := Fintype.mem_piFinset.mpr fun a =>
      Finset.mem_range.mpr (show 0 < e a by have := he a; omega)
    let i0 : Fin boxList.length := idxEquiv.symm ⟨r0, hr0_mem⟩
    have hrAt_i0 : rAt i0 = r0 := congrArg Subtype.val (idxEquiv.apply_symm_apply ⟨r0, hr0_mem⟩)
    let u : R := Mv.det
    let w : R := ∑ t : Fin boxList.length, ψR (Mv.adjugate t i0) * monY (rAt t)
    refine ⟨w, u, ?_, ?_⟩
    · let ev0 : R →+* K := MvPolynomial.eval 0
      have hdet_ev : ev0 u = (ev0.mapMatrix Mv).det := RingHom.map_det ev0 Mv
      have hev_entry : ∀ s t : Fin boxList.length,
          ev0 (Mv s t) = (v * monY (rAt t)).coeff (Finsupp.equivFunOnFinite.symm (rAt s)) := by
        intro s t
        have h2 := congrArg (fun p : R => p.coeff (Finsupp.equivFunOnFinite.symm (rAt s))) (hMv_eq t)
        rw [MvPolynomial.coeff_sum] at h2
        have hlt_s : ∀ a, rAt s a < e a := fun a => Finset.mem_range.mp ((Fintype.mem_piFinset.mp (hrAt_mem s)) a)
        have hmod_s : ∀ a, (Finsupp.equivFunOnFinite.symm (rAt s) : Fin d →₀ ℕ) a % e a = rAt s a := fun a =>
          Nat.mod_eq_of_lt (hlt_s a)
        have hdiv_s : (Finsupp.equivFunOnFinite.symm fun a => (Finsupp.equivFunOnFinite.symm (rAt s) : Fin d →₀ ℕ) a / e a) = 0 := by
          ext a; exact Nat.div_eq_of_lt (hlt_s a)
        rw [Finset.sum_eq_single s] at h2
        · rw [hcoeff_ψR_mul _ (rAt s) (hrAt_mem s) _, if_pos hmod_s, hdiv_s] at h2
          dsimp only [ev0]
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← h2]
        · intro s' _ hne
          rw [hcoeff_ψR_mul _ (rAt s') (hrAt_mem s') _, if_neg]
          intro hall; apply hne; apply idxEquiv.injective; apply Subtype.ext; ext a
          change rAt s' a = rAt s a
          rw [← hall a, hmod_s a]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hdiag : ∀ s : Fin boxList.length, (ev0.mapMatrix Mv) s s = ev0 v := by
        intro s
        change ev0 (Mv s s) = ev0 v
        rw [hev_entry s s]
        dsimp only [monY, ev0]
        rw [MvPolynomial.coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      have htri : (ev0.mapMatrix Mv).BlockTriangular (OrderDual.toDual : Fin boxList.length → (Fin boxList.length)ᵒᵈ) := by
        intro s t hst
        have hlt_st : s < t := hst
        change ev0 (Mv s t) = 0
        rw [hev_entry s t]
        dsimp only [monY]
        rw [MvPolynomial.coeff_mul_monomial', mul_one, if_neg]
        intro hle
        have hdeg_le : degR (rAt s) ≤ degR (rAt t) :=
          List.pairwise_iff_getElem.mp hsorted s.1 t.1 s.2 t.2 hlt_st
        have hdeg_ge : degR (rAt t) ≤ degR (rAt s) :=
          Finset.sum_le_sum fun a _ => hle a
        have heq_r : rAt s = rAt t := by
          ext a
          have hle_a : rAt t a ≤ rAt s a := hle a
          by_contra hne
          have hlt_a : rAt t a < rAt s a := lt_of_le_of_ne hle_a (Ne.symm hne)
          have hlt_sum : degR (rAt t) < degR (rAt s) :=
            Finset.sum_lt_sum (fun b _ => hle b) ⟨a, Finset.mem_univ a, hlt_a⟩
          omega
        exact ne_of_lt hlt_st (idxEquiv.injective (Subtype.ext heq_r))
      have htriT : (ev0.mapMatrix Mv)ᵀ.BlockTriangular id := fun t s hts => by
        change (ev0.mapMatrix Mv) s t = 0
        exact htri hts
      rw [hdet_ev, ← Matrix.det_transpose, Matrix.det_of_upperTriangular htriT]
      have hprod_eq : ∏ s : Fin boxList.length, (ev0.mapMatrix Mv)ᵀ s s = (ev0 v) ^ boxList.length := by
        have hdiagT : ∀ s : Fin boxList.length, (ev0.mapMatrix Mv)ᵀ s s = ev0 v := fun s => by
          rw [Matrix.transpose_apply]; exact hdiag s
        rw [Finset.prod_congr rfl fun s _ => hdiagT s,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq]
      exact pow_ne_zero _ hv0
    · dsimp only [w]; rw [Finset.sum_mul]
      have hstep1 : ∑ t : Fin boxList.length, ψR (Mv.adjugate t i0) * monY (rAt t) * v =
          ∑ t : Fin boxList.length, ∑ s : Fin boxList.length,
            ψR (Mv s t * Mv.adjugate t i0) * monY (rAt s) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have : ψR (Mv.adjugate t i0) * monY (rAt t) * v = ψR (Mv.adjugate t i0) * (v * monY (rAt t)) := by ring
        rw [this, hMv_eq t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul]; ring
      rw [hstep1, Finset.sum_comm]
      have hstep2 : ∑ s : Fin boxList.length, ∑ t : Fin boxList.length,
            ψR (Mv s t * Mv.adjugate t i0) * monY (rAt s) =
          ∑ s : Fin boxList.length, ψR ((Mv * Mv.adjugate) s i0) * monY (rAt s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      rw [hstep2]
      have hma : Mv * Mv.adjugate = Mv.det • (1 : Matrix (Fin boxList.length) (Fin boxList.length) R) := Matrix.mul_adjugate Mv
      rw [hma, Finset.sum_eq_single i0]
      · have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin d => 0) = 0 := by ext a; rfl
        simp [Matrix.smul_apply, Matrix.one_apply, monY, hrAt_i0, r0, h0, u]
      · intro s _ hne
        simp [Matrix.smul_apply, Matrix.one_apply, hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
  have hcontr : ∀ L : Ideal A, (L.map ψ).comap ψ = L := by
    intro L
    apply le_antisymm _ Ideal.le_comap_map
    intro a ha
    refine Localization.induction_on a ?_ ha
    rintro ⟨f, s⟩ ha
    have hmem_map : ψ (algebraMap R A f) ∈ L.map ψ := by
      have hmul : algebraMap R A f = algebraMap R A s.1 * Localization.mk f s := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']
      rw [hmul, map_mul]
      exact Ideal.mul_mem_left _ _ ha
    let L_R : Ideal R := L.comap (algebraMap R A)
    have hL_eq : L = L_R.map (algebraMap R A) := (IsLocalization.map_comap (originIdeal K d).primeCompl A L).symm
    have hmap_eq : L.map ψ = (L_R.map ψR.toRingHom).map (algebraMap R A) := by
      rw [hL_eq, Ideal.map_map, Ideal.map_map]
      have hcomp : ψ.comp (algebraMap R A) = (algebraMap R A).comp ψR.toRingHom :=
        RingHom.ext fun p => powerSubstLoc_algebraMap e he p
      rw [hcomp]
    rw [powerSubstLoc_algebraMap, hmap_eq] at hmem_map
    obtain ⟨v, hv_compl, hv_mem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (originIdeal K d).primeCompl A (L_R.map ψR.toRingHom) (ψR f)).mp hmem_map
    have hv0 : MvPolynomial.eval 0 v ≠ 0 := by
      intro h0; exact hv_compl ((mem_originIdeal_iff_eval_zero v).mpr h0)
    obtain ⟨w, u, hu0, hwv⟩ := hadj_norm v hv0
    have huf : ψR (u * f) ∈ L_R.map ψR.toRingHom := by
      rw [map_mul, ← hwv, mul_assoc]
      exact Ideal.mul_mem_left _ w hv_mem
    let r0 : Fin d → ℕ := fun _ => 0
    have hr0_mem : r0 ∈ Box := Fintype.mem_piFinset.mpr fun a =>
      Finset.mem_range.mpr (show 0 < e a by have := he a; omega)
    have hsum_uf : ∑ r ∈ Box, ψR (if r = r0 then u * f else 0) * monY r ∈ L_R.map ψR.toRingHom := by
      rw [Finset.sum_eq_single r0]
      · have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin d => 0) = 0 := by ext a; rfl
        simpa [monY, r0, h0] using huf
      · intro r _ hne; simp [hne]
      · intro h; exact absurd hr0_mem h
    have huf_in : u * f ∈ L_R := by
      have := hmem_split L_R (fun r => if r = r0 then u * f else 0) hsum_uf r0 hr0_mem
      simpa using this
    have hu_compl : u ∈ (originIdeal K d).primeCompl := by
      intro hu_m; exact hu0 ((mem_originIdeal_iff_eval_zero u).mp hu_m)
    have hunit_us : IsUnit (algebraMap R A (u * s.1)) :=
      IsLocalization.map_units A ⟨u * s.1, Submonoid.mul_mem _ hu_compl s.2⟩
    obtain ⟨inv_us, hinv⟩ := hunit_us
    have hmk_eq : Localization.mk f s = (inv_us⁻¹ : Aˣ).1 * algebraMap R A (u * f) := by
      have h1 : algebraMap R A (u * s.1) * Localization.mk f s = algebraMap R A (u * f) := by
        rw [map_mul, map_mul, mul_assoc, Localization.mk_eq_mk', IsLocalization.mk'_spec']
      rw [← h1, ← mul_assoc, ← hinv]; simp
    rw [hmk_eq]
    exact Ideal.mul_mem_left _ _ huf_in
  by_cases htop : Module.length A (A ⧸ J.map ψ) = ⊤
  · rw [htop]; exact le_top
  · have hJ_le := length_le_of_comap_map_eq ψ J (fun L _ => hcontr L)
    have hJ_fin : Module.length A (A ⧸ J) ≠ ⊤ := fun h => htop (top_le_iff.mp (h ▸ hJ_le))
    obtain ⟨hfin_J, hfr_J⟩ := finrank_eq_length_of_origin (K := K) (d := d) (M := A ⧸ J) hJ_fin
    obtain ⟨hfin_Jψ, hfr_Jψ⟩ := finrank_eq_length_of_origin (K := K) (d := d) (M := A ⧸ J.map ψ) htop
    haveI := hfin_J
    haveI := hfin_Jψ
    rw [← hfr_J, ← hfr_Jψ]
    let b := Module.finBasis K (A ⧸ J)
    have hlift : ∀ i : Fin (Module.finrank K (A ⧸ J)), ∃ a : A, Ideal.Quotient.mk J a = b i :=
      fun i => Ideal.Quotient.mk_surjective (b i)
    choose a_lift ha_lift using hlift
    have hfrac : ∀ i, ∃ (f : R) (s : (originIdeal K d).primeCompl), Localization.mk f s = a_lift i :=
      fun i => Localization.induction_on (a_lift i) (fun ⟨f, s⟩ => ⟨f, s, rfl⟩)
    choose f_i s_i hfs_i using hfrac
    let s_comm : (originIdeal K d).primeCompl := ∏ i : Fin (Module.finrank K (A ⧸ J)), s_i i
    let f_comm : Fin (Module.finrank K (A ⧸ J)) → R := fun i =>
      f_i i * (∏ j ∈ Finset.univ.erase i, (s_i j).1)
    have hf_comm_eq : ∀ i, algebraMap R A (f_comm i) = algebraMap R A s_comm.1 * a_lift i := by
      intro i
      rw [← hfs_i i]
      have hs_split : s_comm.1 = (s_i i).1 * ∏ j ∈ Finset.univ.erase i, (s_i j).1 := by
        change (∏ j : Fin _, s_i j).1 = _
        rw [Submonoid.coe_finset_prod, ← Finset.mul_prod_erase Finset.univ (fun j => (s_i j).1) (Finset.mem_univ i)]
      conv_rhs => rw [hs_split, map_mul, mul_comm (algebraMap R A (s_i i).1), mul_assoc]
      have hspec : algebraMap R A (s_i i).1 * Localization.mk (f_i i) (s_i i) = algebraMap R A (f_i i) := by
        rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']
      rw [hspec, ← map_mul]
      congr 1; simp [f_comm, mul_comm]
    let vec : (Fin (Module.finrank K (A ⧸ J)) × Box) → (A ⧸ J.map ψ) := fun p =>
      Ideal.Quotient.mk (J.map ψ) (ψ (a_lift p.1) * algebraMap R A (monY p.2.1))
    have hvec_li : LinearIndependent K vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb_mem : ∑ p : Fin (Module.finrank K (A ⧸ J)) × Box,
          algebraMap K A (c p) * (ψ (a_lift p.1) * algebraMap R A (monY p.2.1)) ∈ J.map ψ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        convert hc using 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_mul]; exact (Algebra.smul_def (c p) (vec p)).symm
      let g_r : (Fin d → ℕ) → R := fun r =>
        if hr : r ∈ Box then ∑ i : Fin (Module.finrank K (A ⧸ J)), MvPolynomial.C (c (i, ⟨r, hr⟩)) * f_comm i else 0
      have hcleared : algebraMap R A (∑ r ∈ Box, ψR (g_r r) * monY r) ∈ J.map ψ := by
        have hmul_eq : algebraMap R A (∑ r ∈ Box, ψR (g_r r) * monY r) =
            ψ (algebraMap R A s_comm.1) *
              ∑ p : Fin (Module.finrank K (A ⧸ J)) × Box,
                algebraMap K A (c p) * (ψ (a_lift p.1) * algebraMap R A (monY p.2.1)) := by
          rw [map_sum, Finset.mul_sum, Fintype.sum_prod_type_right]
          rw [← Finset.sum_attach Box]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, ← powerSubstLoc_algebraMap e he]
          simp only [g_r, dite_eq_left r.2, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hf_comm_eq i, map_mul]
          have hC : ψ (algebraMap R A (MvPolynomial.C (c (i, r)))) = algebraMap K A (c (i, r)) := by
            rw [powerSubstLoc_algebraMap e he]
            change algebraMap R A (MvPolynomial.aeval _ (MvPolynomial.C (c (i, r)))) = algebraMap K A (c (i, r))
            rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K R A]
          rw [hC]; ring
        rw [hmul_eq]
        exact Ideal.mul_mem_left _ _ hcomb_mem
      let J_R : Ideal R := J.comap (algebraMap R A)
      have hJ_eq : J = J_R.map (algebraMap R A) := (IsLocalization.map_comap (originIdeal K d).primeCompl A J).symm
      have hJmap_eq : J.map ψ = (J_R.map ψR.toRingHom).map (algebraMap R A) := by
        rw [hJ_eq, Ideal.map_map, Ideal.map_map]
        have hcomp : ψ.comp (algebraMap R A) = (algebraMap R A).comp ψR.toRingHom :=
          RingHom.ext fun p => powerSubstLoc_algebraMap e he p
        rw [hcomp]
      rw [hJmap_eq] at hcleared
      obtain ⟨v, hv_compl, hv_mem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (originIdeal K d).primeCompl A (J_R.map ψR.toRingHom) (∑ r ∈ Box, ψR (g_r r) * monY r)).mp hcleared
      have hv0 : MvPolynomial.eval 0 v ≠ 0 := by
        intro h0; exact hv_compl ((mem_originIdeal_iff_eval_zero v).mpr h0)
      obtain ⟨w, u, hu0, hwv⟩ := hadj_norm v hv0
      have hu_sum : ∑ r ∈ Box, ψR (u * g_r r) * monY r ∈ J_R.map ψR.toRingHom := by
        have heq : ∑ r ∈ Box, ψR (u * g_r r) * monY r = w * (v * ∑ r ∈ Box, ψR (g_r r) * monY r) := by
          rw [← mul_assoc, hwv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [map_mul, mul_assoc]
        rw [heq]; exact Ideal.mul_mem_left _ w hv_mem
      have hu_compl : u ∈ (originIdeal K d).primeCompl := by
        intro hu_m; exact hu0 ((mem_originIdeal_iff_eval_zero u).mp hu_m)
      intro ⟨i0, r0⟩
      have hugr : u * g_r r0.1 ∈ J_R := hmem_split J_R (fun r => u * g_r r) hu_sum r0.1 r0.2
      have hunit_us : IsUnit (algebraMap R A (u * s_comm.1)) :=
        IsLocalization.map_units A ⟨u * s_comm.1, Submonoid.mul_mem _ hu_compl s_comm.2⟩
      obtain ⟨inv_us, hinv⟩ := hunit_us
      have hcomb_J : ∑ i : Fin (Module.finrank K (A ⧸ J)), algebraMap K A (c (i, r0)) * a_lift i ∈ J := by
        have hmul : algebraMap R A (u * s_comm.1) *
            (∑ i : Fin (Module.finrank K (A ⧸ J)), algebraMap K A (c (i, r0)) * a_lift i) =
            algebraMap R A (u * g_r r0.1) := by
          simp only [g_r, dif_pos r0.2, map_mul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hC : algebraMap R A (MvPolynomial.C (c (i, r0))) = algebraMap K A (c (i, r0)) := by
            rw [IsScalarTower.algebraMap_apply K R A]; rfl
          rw [hC, hf_comm_eq i]; ring
        have h1 : (∑ i : Fin (Module.finrank K (A ⧸ J)), algebraMap K A (c (i, r0)) * a_lift i) =
            (inv_us⁻¹ : Aˣ).1 * algebraMap R A (u * g_r r0.1) := by
          rw [← hmul, ← mul_assoc, ← hinv]; simp
        rw [h1]; exact Ideal.mul_mem_left _ _ hugr
      have hb_comb : ∑ i : Fin (Module.finrank K (A ⧸ J)), c (i, r0) • b i = 0 := by
        have h0 : Ideal.Quotient.mk J (∑ i : Fin (Module.finrank K (A ⧸ J)), algebraMap K A (c (i, r0)) * a_lift i) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hcomb_J
        rw [map_sum] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ => by rw [← ha_lift i, map_mul]; exact Algebra.smul_def (c (i, r0)) (Ideal.Quotient.mk J (a_lift i))
      exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => c (i, r0)) hb_comb i0
    have hcard_le := hvec_li.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hBox_card] at hcard_le
    rw [mul_comm] at hcard_le
    exact_mod_cast hcard_le

end PowerSubstitutionAndBaseChange

/-! ### Section 5b: Base Change, Coordinate Shift, Analytic Limits, & `transverse_weight_product_bound_over_KZ` -/

section TransverseWeightProductBound

/-- Construct a `RingEquiv` from mutually inverse ring homomorphisms. -/
def ringEquivOfHomInv {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (g : S →+* R)
    (hfg : g.comp f = RingHom.id R) (hgf : f.comp g = RingHom.id S) : R ≃+* S where
  toFun := f
  invFun := g
  left_inv x := congrArg (fun h => h x) hfg
  right_inv y := congrArg (fun h => h y) hgf
  map_mul' := f.map_mul
  map_add' := f.map_add

/-- Support of `MvPolynomial.C a` is a subset of `{0}`. -/
lemma mvPoly_support_C_subset {σ R : Type*} [CommSemiring R] {a : R} :
    (MvPolynomial.C a : MvPolynomial σ R).support ⊆ {0} := by
  intro α hα
  rw [Finset.mem_singleton]
  by_contra hne
  exact MvPolynomial.mem_support_iff.mp hα
    (by rw [MvPolynomial.coeff_C]; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne)

/-- Ring isomorphism preserves `Module.length` of quotients. -/
lemma length_quot_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal A) :
    Module.length A (A ⧸ J) = Module.length B (B ⧸ J.map e.toRingHom) := by
  have hle1 : Module.length A (A ⧸ J) ≤ Module.length B (B ⧸ J.map e.toRingHom) := by
    apply length_le_of_comap_map_eq e.toRingHom J
    intro L _
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap] at hx
      have heq : (L.map e.toRingHom).map e.symm.toRingHom = L := by
        rw [Ideal.map_map]
        have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by ext a; simp
        rw [hcomp, Ideal.map_id]
      rw [← heq]
      have := Ideal.mem_map_of_mem e.symm.toRingHom hx
      simpa using this
    · exact Ideal.le_comap_map
  have hle2 : Module.length B (B ⧸ J.map e.toRingHom) ≤ Module.length A (A ⧸ J) := by
    have hmap_back : (J.map e.toRingHom).map e.symm.toRingHom = J := by
      rw [Ideal.map_map]
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by ext a; simp
      rw [hcomp, Ideal.map_id]
    conv_rhs => rw [← hmap_back]
    apply length_le_of_comap_map_eq e.symm.toRingHom (J.map e.toRingHom)
    intro L _
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap] at hx
      have heq : (L.map e.symm.toRingHom).map e.toRingHom = L := by
        rw [Ideal.map_map]
        have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := by ext b; simp
        rw [hcomp, Ideal.map_id]
      rw [← heq]
      have := Ideal.mem_map_of_mem e.toRingHom hx
      simpa using this
    · exact Ideal.le_comap_map
  exact le_antisymm hle1 hle2

/-- **Faithful Contraction under Field Base Change (`baseChange_comap_map_eq_of_field`):** -/
lemma baseChange_comap_map_eq_of_field {F L : Type*} [Field F] [Field L] [Algebra F L]
    {d : ℕ} (P : Ideal (MvPolynomial (Fin d) F)) [P.IsPrime]
    (Q : Ideal (MvPolynomial (Fin d) L)) [Q.IsPrime]
    (hQ_over : Q.comap (MvPolynomial.map (algebraMap F L)) = P)
    (φ_loc : Localization.AtPrime P →+* Localization.AtPrime Q)
    (hφ_loc : ∀ f : MvPolynomial (Fin d) F,
      φ_loc (algebraMap _ (Localization.AtPrime P) f) =
        algebraMap _ (Localization.AtPrime Q) (MvPolynomial.map (algebraMap F L) f))
    (L_id : Ideal (Localization.AtPrime P)) :
    (L_id.map φ_loc).comap φ_loc = L_id := by
  let R_F := MvPolynomial (Fin d) F
  let R_L := MvPolynomial (Fin d) L
  let φ : R_F →+* R_L := MvPolynomial.map (algebraMap F L)
  let A_P := Localization.AtPrime P
  let A_Q := Localization.AtPrime Q
  let b := Module.Basis.ofVectorSpace F L
  let proj : Module.Basis.ofVectorSpaceIndex F L → R_L → R_F := fun j f =>
    ∑ α ∈ f.support, MvPolynomial.monomial α (b.repr (f.coeff α) j)
  have hproj_coeff : ∀ j (f : R_L) α, (proj j f).coeff α = b.repr (f.coeff α) j := by
    intro j f α
    change (∑ β ∈ f.support, MvPolynomial.monomial β (b.repr (f.coeff β) j)).coeff α = _
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ f.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; rw [ite_eq_right_iff]; intro h; exact absurd h hβα
      · intro h; exact absurd hα h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, Finsupp.zero_apply]
      · intro β hβ; have hne : β ≠ α := fun h => hα (h ▸ hβ)
        rw [ite_eq_right_iff]; intro h; exact absurd h hne
  have hproj_add : ∀ j (f g : R_L), proj j (f + g) = proj j f + proj j g := by
    intro j f g; ext α
    rw [MvPolynomial.coeff_add, hproj_coeff, hproj_coeff, hproj_coeff, MvPolynomial.coeff_add, map_add, Finsupp.add_apply]
  have hproj_mul_φ : ∀ j (f : R_L) (a : R_F), proj j (f * φ a) = proj j f * a := by
    intro j f a; ext γ
    rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hproj_coeff]
    have hφa : (φ a).coeff p.2 = algebraMap F L (a.coeff p.2) := MvPolynomial.coeff_map (algebraMap F L) a p.2
    rw [hφa, mul_comm (f.coeff p.1), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hrecon : ∀ (f : R_L), ∃ S : Finset (Module.Basis.ofVectorSpaceIndex F L),
      f = ∑ j ∈ S, φ (proj j f) * MvPolynomial.C (b j) := by
    intro f
    refine ⟨f.support.biUnion (fun α => (b.repr (f.coeff α)).support), ?_⟩
    ext α
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ j, (show MvPolynomial (Fin d) L from φ (proj j f) * MvPolynomial.C (b j)).coeff α =
        (b.repr (f.coeff α) j) • (b j) := by
      intro j
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hproj_coeff, Algebra.smul_def, mul_comm]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    conv_lhs => rw [← b.linearCombination_repr (f.coeff α), Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      by_cases hα : α ∈ f.support
      · exact Finset.mem_biUnion.mpr ⟨α, hα, hj⟩
      · exfalso
        rw [MvPolynomial.notMem_support_iff.mp hα, map_zero] at hj
        simp at hj
    · intro j _ hj
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
  have hproj_map_mem : ∀ (I_F : Ideal R_F) (h : R_L), h ∈ I_F.map φ → ∀ j, proj j h ∈ I_F := by
    intro I_F h hh
    have hstrong : ∀ (r : R_L) j, proj j (r * h) ∈ I_F := by
      refine Submodule.span_induction (p := fun y _ => ∀ (r : R_L) j, proj j (r * y) ∈ I_F) ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨a, ha, rfl⟩ r j
        rw [hproj_mul_φ]
        exact Ideal.mul_mem_left I_F _ ha
      · intro r j
        have : proj j (r * 0) = 0 := by rw [mul_zero]; ext α; simp [hproj_coeff]
        rw [this]; exact I_F.zero_mem
      · intro x y _ _ hx hy r j
        rw [mul_add, hproj_add]
        exact I_F.add_mem (hx r j) (hy r j)
      · intro s x _ hx r j
        rw [smul_eq_mul, ← mul_assoc]
        exact hx (r * s) j
    intro j
    simpa only [one_mul] using hstrong 1 j
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap] at hx
    let L_F : Ideal R_F := L_id.comap (algebraMap R_F A_P)
    have hL_eq : L_id = L_F.map (algebraMap R_F A_P) :=
      (IsLocalization.map_under P.primeCompl A_P L_id).symm
    have hLmap_eq : L_id.map φ_loc = (L_F.map φ).map (algebraMap R_L A_Q) := by
      rw [hL_eq, Ideal.map_map, Ideal.map_map]
      have hcomp : φ_loc.comp (algebraMap R_F A_P) = (algebraMap R_L A_Q).comp φ :=
        RingHom.ext hφ_loc
      rw [hcomp]
    obtain ⟨⟨a, t⟩, hx_eq⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx_eq
    subst hx_eq
    have hax : φ_loc (algebraMap R_F A_P a) ∈ L_id.map φ_loc := by
      have hmul := Ideal.mul_mem_left (L_id.map φ_loc) (φ_loc (algebraMap R_F A_P t.1)) hx
      rwa [← map_mul, IsLocalization.mk'_spec'] at hmul
    have hφa : algebraMap R_L A_Q (φ a) ∈ (L_F.map φ).map (algebraMap R_L A_Q) := by
      rw [← hLmap_eq, ← hφ_loc a]; exact hax
    obtain ⟨s, hs_compl, hs_mem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl A_Q (L_F.map φ) (φ a)).mp hφa
    have hex_j : ∃ j, proj j s ∉ P := by
      by_contra hall
      push Not at hall
      obtain ⟨S, hs_eq⟩ := hrecon s
      have hs_in_Q : s ∈ Q := by
        rw [hs_eq]
        refine Ideal.sum_mem Q fun j _ => ?_
        have hmem : φ (proj j s) ∈ Q := by
          rw [← Ideal.mem_comap, hQ_over]; exact hall j
        exact Ideal.mul_mem_right _ Q hmem
      exact hs_compl hs_in_Q
    obtain ⟨j, hj_notP⟩ := hex_j
    have hprod_mem : proj j s * a ∈ L_F := by
      rw [← hproj_mul_φ j s a]
      exact hproj_map_mem L_F (s * φ a) hs_mem j
    have ha_in_L : algebraMap R_F A_P a ∈ L_id := by
      rw [hL_eq]
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A_P L_F a).mpr
        ⟨proj j s, hj_notP, hprod_mem⟩
    have hunit : IsUnit (algebraMap R_F A_P t.1) := IsLocalization.map_units A_P t
    obtain ⟨u, hu⟩ := hunit
    have hmk_eq : IsLocalization.mk' A_P a t = (u⁻¹ : A_Pˣ).1 * algebraMap R_F A_P a := by
      rw [← IsLocalization.mk'_spec' A_P a t, ← mul_assoc, ← hu]; simp
    rw [hmk_eq]
    exact Ideal.mul_mem_left L_id _ ha_in_L
  · exact Ideal.le_comap_map

/-- **Length Monotonicity under Field Base Change (`baseChange_length_le_of_field`):** -/
lemma baseChange_length_le_of_field {F L : Type*} [Field F] [Field L] [Algebra F L]
    {d : ℕ} (P : Ideal (MvPolynomial (Fin d) F)) [P.IsPrime]
    (Q : Ideal (MvPolynomial (Fin d) L)) [Q.IsPrime]
    (hQ_over : Q.comap (MvPolynomial.map (algebraMap F L)) = P)
    (I_F : Ideal (MvPolynomial (Fin d) F)) :
    Module.length (Localization.AtPrime P) (Localization.AtPrime P ⧸ I_F.map (algebraMap _ (Localization.AtPrime P))) ≤
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ (I_F.map (MvPolynomial.map (algebraMap F L))).map (algebraMap _ (Localization.AtPrime Q))) := by
  let φ_loc : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.map (M := P.primeCompl) (T := Q.primeCompl) (Localization.AtPrime Q)
      (MvPolynomial.map (algebraMap F L))
      (fun x hx => fun h => hx (by rw [← hQ_over]; exact h))
  have hφ_loc : ∀ f : MvPolynomial (Fin d) F,
      φ_loc (algebraMap _ (Localization.AtPrime P) f) =
        algebraMap _ (Localization.AtPrime Q) (MvPolynomial.map (algebraMap F L) f) :=
    fun f => IsLocalization.map_eq (M := P.primeCompl) (T := Q.primeCompl) _ f
  have hmap_eq : (I_F.map (algebraMap _ (Localization.AtPrime P))).map φ_loc =
      (I_F.map (MvPolynomial.map (algebraMap F L))).map (algebraMap _ (Localization.AtPrime Q)) := by
    rw [Ideal.map_map, Ideal.map_map]
    have hcomp : φ_loc.comp (algebraMap _ (Localization.AtPrime P)) =
        (algebraMap _ (Localization.AtPrime Q)).comp (MvPolynomial.map (algebraMap F L)) :=
      RingHom.ext hφ_loc
    rw [hcomp]
  rw [← hmap_eq]
  exact length_le_of_comap_map_eq φ_loc (I_F.map (algebraMap _ (Localization.AtPrime P)))
    (fun L_id _ => baseChange_comap_map_eq_of_field P Q hQ_over φ_loc hφ_loc L_id)

/-- Coordinate-shift algebra equivalence `X a ↦ X a + C (ξ a)` on `MvPolynomial (Fin d) K`. -/
def coordShiftEquiv {K : Type*} [Field K] {d : ℕ} (ξ : Fin d → K) :
    MvPolynomial (Fin d) K ≃ₐ[K] MvPolynomial (Fin d) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun a => MvPolynomial.X a + MvPolynomial.C (ξ a))
    (MvPolynomial.aeval fun a => MvPolynomial.X a - MvPolynomial.C (ξ a))
    (by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_sub,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring)
    (by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring)

lemma eval_zero_coordShiftEquiv {K : Type*} [Field K] {d : ℕ} (ξ : Fin d → K)
    (f : MvPolynomial (Fin d) K) :
    MvPolynomial.eval 0 (coordShiftEquiv ξ f) = MvPolynomial.eval ξ f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [coordShiftEquiv]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp]
    have hX : coordShiftEquiv ξ (MvPolynomial.X a) = MvPolynomial.X a + MvPolynomial.C (ξ a) := by
      simp [coordShiftEquiv]
    rw [hX, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, zero_add]

lemma comap_originIdeal_coordShiftEquiv {K : Type*} [Field K] {d : ℕ} (ξ : Fin d → K) :
    (originIdeal K d).comap (coordShiftEquiv ξ).toRingHom =
      RingHom.ker (MvPolynomial.eval ξ) := by
  ext f
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  change (coordShiftEquiv ξ f) ∈ originIdeal K d ↔ MvPolynomial.eval ξ f = 0
  rw [mem_originIdeal_iff_eval_zero, eval_zero_coordShiftEquiv]

/-- Weighted-degree bound is preserved under coordinate shift `X a ↦ X a + C (ξ a)`. -/
lemma coordShiftEquiv_weightedDeg_le {K : Type*} [Field K] {d : ℕ} (ξ : Fin d → K)
    {w : Fin d → ℝ} (hw : ∀ a, 0 ≤ w a) {L : ℝ} {f : MvPolynomial (Fin d) K}
    (hf : ∀ α ∈ f.support, ∑ a : Fin d, w a * (α a : ℝ) ≤ L) :
    ∀ β ∈ (coordShiftEquiv ξ f).support, ∑ a : Fin d, w a * (β a : ℝ) ≤ L := by
  have hmon : ∀ (α : Fin d →₀ ℕ) (c : K),
      ∀ β ∈ (coordShiftEquiv ξ (MvPolynomial.monomial α c)).support, ∀ a : Fin d, β a ≤ α a := by
    intro α c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hC : coordShiftEquiv ξ (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [coordShiftEquiv]
    rw [hC]
    have hmul_le : ∀ (p q : MvPolynomial (Fin d) K) (u v : Fin d → ℕ),
        (∀ γ ∈ p.support, ∀ a, γ a ≤ u a) →
        (∀ δ ∈ q.support, ∀ a, δ a ≤ v a) →
        ∀ β ∈ (p * q).support, ∀ a, β a ≤ u a + v a := by
      intro p q u v hp hq β hβ a
      have hne : (p * q).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      rw [MvPolynomial.coeff_mul] at hne
      obtain ⟨⟨γ, δ⟩, hmem, hprod_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hγ : γ ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hprod_ne)
      have hδ : δ ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hprod_ne)
      have hsum : γ + δ = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      rw [← hsum, Finsupp.add_apply]
      exact Nat.add_le_add (hp γ hγ a) (hq δ hδ a)
    have hpow_le : ∀ (a₀ : Fin d) (k : ℕ),
        ∀ β ∈ ((coordShiftEquiv ξ (MvPolynomial.X a₀)) ^ k).support,
          ∀ a, β a ≤ if a = a₀ then k else 0 := by
      intro a₀ k
      induction k with
      | zero =>
        intro β hβ a
        rw [pow_zero] at hβ
        have hβ0 : β = 0 := by
          have := mvPoly_support_C_subset (a := (1 : K)) hβ
          exact Finset.mem_singleton.mp this
        simp [hβ0]
      | succ k ih =>
        intro β hβ a
        rw [pow_succ] at hβ
        have hlin : ∀ δ ∈ (coordShiftEquiv ξ (MvPolynomial.X a₀)).support,
            ∀ b, δ b ≤ if b = a₀ then 1 else 0 := by
          intro δ hδ b
          have hX : coordShiftEquiv ξ (MvPolynomial.X a₀) = MvPolynomial.X a₀ + MvPolynomial.C (ξ a₀) := by
            simp [coordShiftEquiv]
          rw [hX] at hδ
          rcases Finset.mem_union.mp (MvPolynomial.support_add hδ) with h1 | h2
          · have hδ1 : δ = Finsupp.single a₀ 1 := by
              rw [MvPolynomial.X] at h1
              exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
            subst hδ1; simp [Finsupp.single_apply, eq_comm]
          · have hδ0 : δ = 0 := Finset.mem_singleton.mp (mvPoly_support_C_subset h2)
            subst hδ0; simp
        have hle := hmul_le _ _ (fun b => if b = a₀ then k else 0) (fun b => if b = a₀ then 1 else 0)
          ih hlin β hβ a
        split_ifs at hle ⊢ <;> omega
    have hprod_finset : ∀ (s : Finset (Fin d)),
        ∀ β ∈ (∏ a₀ ∈ s, coordShiftEquiv ξ (MvPolynomial.X a₀ ^ α a₀)).support,
          ∀ a, β a ≤ if a ∈ s then α a else 0 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro β hβ a
        rw [Finset.prod_empty] at hβ
        have hβ0 : β = 0 := Finset.mem_singleton.mp (mvPoly_support_C_subset hβ)
        simp [hβ0]
      | insert a₀ s ha₀ ih =>
        intro β hβ a
        rw [Finset.prod_insert ha₀, map_pow] at hβ
        have hle := hmul_le _ _ (fun b => if b = a₀ then α a₀ else 0) (fun b => if b ∈ s then α b else 0)
          (hpow_le a₀ (α a₀)) ih β hβ a
        by_cases ha : a = a₀
        · subst ha; simp [ha₀] at hle ⊢; exact hle
        · simp [ha] at hle ⊢; exact hle
    intro β hβ a
    have hC_le : ∀ γ ∈ (MvPolynomial.C c : MvPolynomial (Fin d) K).support, ∀ b, γ b ≤ 0 := by
      intro γ hγ b
      have hγ0 : γ = 0 := Finset.mem_singleton.mp (mvPoly_support_C_subset hγ)
      simp [hγ0]
    have hle := hmul_le _ _ (fun _ => 0) (fun b => if b ∈ (Finset.univ : Finset (Fin d)) then α b else 0)
      hC_le (hprod_finset Finset.univ) β hβ a
    simpa using hle
  intro β hβ
  have hsum : coordShiftEquiv ξ f = ∑ α ∈ f.support, coordShiftEquiv ξ (MvPolynomial.monomial α (f.coeff α)) := by
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum] at hβ
  have hne : (∑ α ∈ f.support, coordShiftEquiv ξ (MvPolynomial.monomial α (f.coeff α))).coeff β ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hβ
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨α, hα, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hβ_le := hmon α (f.coeff α) β (MvPolynomial.mem_support_iff.mpr hα_ne)
  calc ∑ a : Fin d, w a * (β a : ℝ)
      ≤ ∑ a : Fin d, w a * (α a : ℝ) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hβ_le a) (hw a)
    _ ≤ L := hf α hα

/-- Under an algebraic field extension `F → L`, any prime `P` of `L[X_0,...,X_{d-1}]` lying over a
maximal ideal `Z_F` of `F[X_0,...,X_{d-1}]` is maximal. -/
lemma isMaximal_of_comap_isMaximal_of_isAlgebraic {F L : Type*} [Field F] [Field L] [Algebra F L]
    (halg : Algebra.IsAlgebraic F L) {d : ℕ}
    {Z_F : Ideal (MvPolynomial (Fin d) F)} (hZ_max : Z_F.IsMaximal)
    {P : Ideal (MvPolynomial (Fin d) L)} [P.IsPrime]
    (hP_over : P.comap (MvPolynomial.map (algebraMap F L)) = Z_F) :
    P.IsMaximal := by
  let R_F := MvPolynomial (Fin d) F
  let R_L := MvPolynomial (Fin d) L
  let φ : R_F →+* R_L := MvPolynomial.map (algebraMap F L)
  letI : Algebra R_F R_L := φ.toAlgebra
  have hφ_eq : algebraMap R_F R_L = φ := rfl
  have hint : ∀ x : R_L, IsIntegral R_F x := by
    intro x
    rw [x.as_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [MvPolynomial.monomial_eq]
    refine IsIntegral.mul ?_ ?_
    · have hα_int : IsIntegral F (x.coeff α) := (halg.isAlgebraic (x.coeff α)).isIntegral
      obtain ⟨p, hp_monic, hp_eval⟩ := hα_int
      refine ⟨p.map (MvPolynomial.C : F →+* R_F), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap R_F R_L).comp MvPolynomial.C =
          (MvPolynomial.C : L →+* R_L).comp (algebraMap F L) :=
        RingHom.ext fun c => by change φ (MvPolynomial.C c) = MvPolynomial.C (algebraMap F L c); exact MvPolynomial.map_C _ _
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hev : Polynomial.eval₂ (algebraMap F L) (x.coeff α) p = 0 := hp_eval
      rw [hev, map_zero]
    · have hmon : (α.prod fun i k => (MvPolynomial.X i : R_L) ^ k) =
          algebraMap R_F R_L (α.prod fun i k => (MvPolynomial.X i : R_F) ^ k) := by
        rw [hφ_eq, Finsupp.prod, Finsupp.prod, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, MvPolynomial.map_X]
      rw [hmon]
      exact isIntegral_algebraMap
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  haveI : IsDomain (R_L ⧸ P) := Ideal.Quotient.isDomain P
  letI : Field (R_F ⧸ Z_F) := Ideal.Quotient.field Z_F
  let ψ : (R_F ⧸ Z_F) →+* (R_L ⧸ P) :=
    Ideal.Quotient.lift Z_F ((Ideal.Quotient.mk P).comp φ) (fun a ha => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      rw [← Ideal.mem_comap, hP_over]; exact ha)
  letI : Algebra (R_F ⧸ Z_F) (R_L ⧸ P) := ψ.toAlgebra
  refine ⟨⟨1, 0, one_ne_zero⟩, mul_comm, fun {x} hx => ?_⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp_monic, hp_eval⟩ := hint r
    let q₀ : Polynomial (R_F ⧸ Z_F) := p.map (Ideal.Quotient.mk Z_F)
    have hq₀_monic : q₀.Monic := hp_monic.map _
    have hq₀_ne : q₀ ≠ 0 := hq₀_monic.ne_zero
    have hq₀_eval : Polynomial.aeval (Ideal.Quotient.mk P r) q₀ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (R_F ⧸ Z_F) (R_L ⧸ P)).comp (Ideal.Quotient.mk Z_F) =
          (Ideal.Quotient.mk P).comp (algebraMap R_F R_L) :=
        RingHom.ext fun a => rfl
      rw [hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
    -- Pick nonzero `q` of minimal natDegree with `aeval (mk P r) q = 0`.
    have hex : ∃ n : ℕ, ∃ q : Polynomial (R_F ⧸ Z_F),
        q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.aeval (Ideal.Quotient.mk P r) q = 0 :=
      ⟨q₀.natDegree, q₀, hq₀_ne, rfl, hq₀_eval⟩
    let n_min := Nat.find hex
    obtain ⟨q, hq_ne, hq_deg, hq_eval⟩ := Nat.find_spec hex
    have hq0_ne : q.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q₁, hq_eq⟩ := hX_dvd
      have hq₁_ne : q₁ ≠ 0 := fun h => hq_ne (by rw [hq_eq, h, mul_zero])
      have hq₁_deg : q₁.natDegree < n_min := by
        change q₁.natDegree < Nat.find hex
        rw [← hq_deg, hq_eq, Polynomial.natDegree_X_mul hq₁_ne]; omega
      have hq₁_eval : Polynomial.aeval (Ideal.Quotient.mk P r) q₁ = 0 := by
        rw [hq_eq, map_mul, Polynomial.aeval_X] at hq_eval
        exact (mul_eq_zero.mp hq_eval).resolve_left hx
      exact Nat.find_min hex hq₁_deg ⟨q₁, hq₁_ne, rfl, hq₁_eval⟩
    -- Write `q = C (q.coeff 0) + X * q₁`, so `mk P r * (- (q.coeff 0)⁻¹ * aeval q₁) = 1`.
    let q₁ : Polynomial (R_F ⧸ Z_F) := Polynomial.divX q
    have hq_split : q = Polynomial.C (q.coeff 0) + Polynomial.X * q₁ := by
      simpa [q₁, add_comm] using (Polynomial.X_mul_divX_add q).symm
    have h0_split : algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0) +
        Ideal.Quotient.mk P r * Polynomial.aeval (Ideal.Quotient.mk P r) q₁ = 0 := by
      have := hq_eval
      rw [hq_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
      exact this
    refine ⟨-(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
      Polynomial.aeval (Ideal.Quotient.mk P r) q₁), ?_⟩
    have hinv : algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
        algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hq0_ne, map_one]
    have hmul : Ideal.Quotient.mk P r * Polynomial.aeval (Ideal.Quotient.mk P r) q₁ =
        -(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)) := eq_neg_of_add_eq_zero_right h0_split
    calc Ideal.Quotient.mk P r * -(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
            Polynomial.aeval (Ideal.Quotient.mk P r) q₁)
        = -(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
            (Ideal.Quotient.mk P r * Polynomial.aeval (Ideal.Quotient.mk P r) q₁)) := by ring
      _ = -(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
            -(algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0))) := by rw [hmul]
      _ = algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0)⁻¹ *
            algebraMap (R_F ⧸ Z_F) (R_L ⧸ P) (q.coeff 0) := by ring
      _ = 1 := hinv

/-- Minimal-prime persistence under algebraic field base change. -/
lemma minimalPrimes_map_of_isAlgebraic {F L : Type*} [Field F] [Field L] [Algebra F L]
    (halg : Algebra.IsAlgebraic F L) {d : ℕ}
    {I_F Z_F : Ideal (MvPolynomial (Fin d) F)} (hZ_max : Z_F.IsMaximal)
    (hZ_min : Z_F ∈ I_F.minimalPrimes)
    {Q : Ideal (MvPolynomial (Fin d) L)} [Q.IsPrime]
    (hQ_over : Q.comap (MvPolynomial.map (algebraMap F L)) = Z_F) :
    Q ∈ (I_F.map (MvPolynomial.map (algebraMap F L))).minimalPrimes := by
  let φ := MvPolynomial.map (σ := Fin d) (algebraMap F L)
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [Ideal.map_le_iff_le_comap, hQ_over]; exact hZ_min.1.2
  · intro P ⟨hP_prime, hI_le_P⟩ hP_le_Q
    haveI := hP_prime
    have hP_over : P.comap φ = Z_F := by
      have h1 : P.comap φ ≤ Z_F := by rw [← hQ_over]; exact Ideal.comap_mono hP_le_Q
      have h2 : I_F ≤ P.comap φ := Ideal.map_le_iff_le_comap.mp hI_le_P
      have h3 : (P.comap φ).IsPrime := Ideal.IsPrime.comap φ
      exact le_antisymm h1 (hZ_min.2 ⟨h3, h2⟩ h1)
    have hP_max : P.IsMaximal := isMaximal_of_comap_isMaximal_of_isAlgebraic halg hZ_max hP_over
    exact (hP_max.eq_of_le (‹Q.IsPrime›.ne_top) hP_le_Q).ge

/-- Minimal-prime persistence under power substitution `X a ↦ X a ^ (e a)` at `originIdeal K d`. -/
lemma minimalPrimes_origin_powerSubst {K : Type*} [Field K] {d : ℕ}
    (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a)
    {J : Ideal (MvPolynomial (Fin d) K)}
    (hmin : originIdeal K d ∈ J.minimalPrimes) :
    originIdeal K d ∈ (J.map (powerSubstAlgHom (K := K) e).toRingHom).minimalPrimes := by
  let ψR := (powerSubstAlgHom (K := K) e).toRingHom
  have hcomap_orig : (originIdeal K d).comap ψR = originIdeal K d := by
    ext f
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change powerSubstAlgHom e f ∈ originIdeal K d ↔ f ∈ originIdeal K d
    rw [mem_originIdeal_iff_eval_zero, mem_originIdeal_iff_eval_zero, eval_zero_powerSubstAlgHom e he]
  refine ⟨⟨(originIdeal_isMaximal (K := K) d).isPrime, ?_⟩, ?_⟩
  · rw [Ideal.map_le_iff_le_comap, hcomap_orig]; exact hmin.1.2
  · intro P ⟨hP_prime, hJ_le_P⟩ hP_le_orig
    haveI := hP_prime
    have hP_over : P.comap ψR = originIdeal K d := by
      have h1 : P.comap ψR ≤ originIdeal K d := by
        rw [← hcomap_orig]; exact Ideal.comap_mono hP_le_orig
      have h2 : J ≤ P.comap ψR := Ideal.map_le_iff_le_comap.mp hJ_le_P
      exact le_antisymm h1 (hmin.2 ⟨Ideal.IsPrime.comap ψR, h2⟩ h1)
    rw [originIdeal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    have hpow_mem : (MvPolynomial.X a : MvPolynomial (Fin d) K) ^ (e a) ∈ P := by
      have ha_mem : (MvPolynomial.X a : MvPolynomial (Fin d) K) ∈ P.comap ψR := by
        rw [hP_over]; exact Ideal.subset_span ⟨a, rfl⟩
      simpa [ψR, powerSubstAlgHom] using ha_mem
    exact hP_prime.mem_of_pow_mem (e a) hpow_mem

/-- Clear denominators of any polynomial `r : MvPolynomial (Fin d) (FractionRing S)`. -/
lemma mvPoly_fractionRing_clear_denom {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (r : MvPolynomial (Fin d) (FractionRing S)) :
    ∃ s : S, s ≠ 0 ∧ ∃ r0 : MvPolynomial (Fin d) S,
      MvPolynomial.C (algebraMap S (FractionRing S) s) * r =
        MvPolynomial.map (algebraMap S (FractionRing S)) r0 := by
  let K_S := FractionRing S
  have hcoeff : ∀ α ∈ r.support, ∃ (u : S) (v : nonZeroDivisors S),
      IsLocalization.mk' K_S u v = r.coeff α := fun α _ => by
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) (r.coeff α)
    exact ⟨u, v, huv⟩
  choose u_c v_c huv_c using hcoeff
  let s : S := ∏ α ∈ r.support.attach, (v_c α.1 α.2).1
  have hs_ne : s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ => nonZeroDivisors.ne_zero (v_c α.1 α.2).2
  let r0 : MvPolynomial (Fin d) S := ∑ α ∈ r.support.attach,
    MvPolynomial.monomial α.1 (u_c α.1 α.2 * ∏ β ∈ r.support.attach.erase α, (v_c β.1 β.2).1)
  refine ⟨s, hs_ne, r0, ?_⟩
  ext α
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hα : α ∈ r.support
  · change algebraMap S K_S s * r.coeff α = algebraMap S K_S ((∑ β ∈ r.support.attach,
        MvPolynomial.monomial β.1 (u_c β.1 β.2 * ∏ γ ∈ r.support.attach.erase β, (v_c γ.1 γ.2).1)).coeff α)
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨α, hα⟩]
    · simp only [↓reduceIte, map_mul, map_prod]
      rw [← huv_c α hα]
      have hs_split : s = (v_c α hα).1 * ∏ β ∈ r.support.attach.erase ⟨α, hα⟩, (v_c β.1 β.2).1 := by
        simp only [s]
        rw [← Finset.mul_prod_erase r.support.attach (fun β => (v_c β.1 β.2).1) (Finset.mem_attach _ ⟨α, hα⟩)]
      rw [hs_split, map_mul, mul_comm (algebraMap S K_S (v_c α hα).1), mul_assoc,
        IsLocalization.mk'_spec' K_S (u_c α hα) (v_c α hα), mul_comm, map_prod]
    · intro β _ hβα
      have hne : β.1 ≠ α := fun h => hβα (Subtype.ext h)
      rw [ite_eq_right_iff]; intro h; exact absurd h hne
    · intro h; exact absurd (Finset.mem_attach _ ⟨α, hα⟩) h
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    change 0 = algebraMap S K_S ((∑ β ∈ r.support.attach,
        MvPolynomial.monomial β.1 (u_c β.1 β.2 * ∏ γ ∈ r.support.attach.erase β, (v_c γ.1 γ.2).1)).coeff α)
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_zero, map_zero]
    intro β _
    have hne : β.1 ≠ α := fun h => hα (h ▸ β.2)
    rw [ite_eq_right_iff]; intro h; exact absurd h hne

lemma clear_denom_mem_map_fractionRing {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (J : Ideal (MvPolynomial (Fin d) S))
    {g : MvPolynomial (Fin d) (FractionRing S)}
    (hg : g ∈ J.map (MvPolynomial.map (algebraMap S (FractionRing S)))) :
    ∃ s : S, s ≠ 0 ∧ ∃ z ∈ J,
      MvPolynomial.C (algebraMap S (FractionRing S) s) * g =
        MvPolynomial.map (algebraMap S (FractionRing S)) z := by
  let K_S := FractionRing S
  let ι := MvPolynomial.map (σ := Fin d) (algebraMap S K_S)
  refine Submodule.span_induction
    (p := fun y _ => ∃ s : S, s ≠ 0 ∧ ∃ z ∈ J, MvPolynomial.C (algebraMap S K_S s) * y = ι z)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨1, one_ne_zero, z, hz, by rw [map_one, map_one, one_mul]⟩
  · exact ⟨1, one_ne_zero, 0, J.zero_mem, by simp⟩
  · rintro x y _ _ ⟨s1, hs1, z1, hz1, he1⟩ ⟨s2, hs2, z2, hz2, he2⟩
    refine ⟨s1 * s2, mul_ne_zero hs1 hs2,
      MvPolynomial.C s2 * z1 + MvPolynomial.C s1 * z2,
      J.add_mem (Ideal.mul_mem_left J _ hz1) (Ideal.mul_mem_left J _ hz2), ?_⟩
    simp only [map_mul, map_add, ι, MvPolynomial.map_C] at he1 he2 ⊢
    linear_combination MvPolynomial.C (algebraMap S K_S s2) * he1 +
      MvPolynomial.C (algebraMap S K_S s1) * he2
  · rintro r x _ ⟨s1, hs1, z1, hz1, he1⟩
    obtain ⟨s2, hs2, r0, hr0⟩ := mvPoly_fractionRing_clear_denom r
    refine ⟨s2 * s1, mul_ne_zero hs2 hs1, r0 * z1, Ideal.mul_mem_left J r0 hz1, ?_⟩
    simp only [smul_eq_mul, map_mul, ι, MvPolynomial.map_C] at hr0 he1 ⊢
    calc MvPolynomial.C (algebraMap S K_S s2) * MvPolynomial.C (algebraMap S K_S s1) * (r * x)
        = (MvPolynomial.C (algebraMap S K_S s2) * r) * (MvPolynomial.C (algebraMap S K_S s1) * x) := by ring
      _ = MvPolynomial.map (algebraMap S K_S) r0 * MvPolynomial.map (algebraMap S K_S) z1 := by rw [hr0, he1]

lemma comap_map_fractionRing_eq {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (Z : Ideal (MvPolynomial (Fin d) S)) [Z.IsPrime]
    (hZ_base : Z.comap MvPolynomial.C = ⊥) :
    (Z.map (MvPolynomial.map (algebraMap S (FractionRing S)))).comap
      (MvPolynomial.map (algebraMap S (FractionRing S))) = Z := by
  let K_S := FractionRing S
  let ι := MvPolynomial.map (σ := Fin d) (algebraMap S K_S)
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_comap] at hf
    obtain ⟨s, hs, z, hz, heq⟩ := clear_denom_mem_map_fractionRing Z hf
    have hinj : Function.Injective ι := MvPolynomial.map_injective (algebraMap S K_S) (IsFractionRing.injective S K_S)
    have hsf : MvPolynomial.C s * f ∈ Z := by
      have : ι (MvPolynomial.C s * f) = ι z := by simpa [ι, map_mul, MvPolynomial.map_C] using heq
      rwa [hinj this]
    rcases ‹Z.IsPrime›.mem_or_mem hsf with hs_mem | hf_mem
    · exfalso
      have : s ∈ Z.comap MvPolynomial.C := hs_mem
      rw [hZ_base, Ideal.mem_bot] at this
      exact hs this
    · exact hf_mem
  · exact Ideal.le_comap_map

lemma isPrime_map_fractionRing {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (Z : Ideal (MvPolynomial (Fin d) S)) [Z.IsPrime]
    (hZ_base : Z.comap MvPolynomial.C = ⊥) :
    (Z.map (MvPolynomial.map (algebraMap S (FractionRing S)))).IsPrime := by
  let K_S := FractionRing S
  let ι := MvPolynomial.map (σ := Fin d) (algebraMap S K_S)
  have hcomap : (Z.map ι).comap ι = Z := comap_map_fractionRing_eq Z hZ_base
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin d) S) ∈ Z := by
      rw [← hcomap, Ideal.mem_comap, map_one, htop]; trivial
    exact ‹Z.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Z h1 isUnit_one)
  · intro a b hab
    obtain ⟨sa, hsa, a0, ha0⟩ := mvPoly_fractionRing_clear_denom a
    obtain ⟨sb, hsb, b0, hb0⟩ := mvPoly_fractionRing_clear_denom b
    have hab0 : a0 * b0 ∈ Z := by
      rw [← hcomap, Ideal.mem_comap, map_mul, ← ha0, ← hb0]
      have : MvPolynomial.C (algebraMap S K_S sa) * a * (MvPolynomial.C (algebraMap S K_S sb) * b) =
          (MvPolynomial.C (algebraMap S K_S sa) * MvPolynomial.C (algebraMap S K_S sb)) * (a * b) := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hab
    rcases ‹Z.IsPrime›.mem_or_mem hab0 with ha0Z | hb0Z
    · left
      have h1 : MvPolynomial.C (algebraMap S K_S sa) * a ∈ Z.map ι := by
        rw [ha0]; exact Ideal.mem_map_of_mem ι ha0Z
      have hne : algebraMap S K_S sa ≠ 0 := fun h => hsa (IsFractionRing.injective S K_S (by rw [h, map_zero]))
      have hmul := Ideal.mul_mem_left (Z.map ι) (MvPolynomial.C (algebraMap S K_S sa)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul
    · right
      have h1 : MvPolynomial.C (algebraMap S K_S sb) * b ∈ Z.map ι := by
        rw [hb0]; exact Ideal.mem_map_of_mem ι hb0Z
      have hne : algebraMap S K_S sb ≠ 0 := fun h => hsb (IsFractionRing.injective S K_S (by rw [h, map_zero]))
      have hmul := Ideal.mul_mem_left (Z.map ι) (MvPolynomial.C (algebraMap S K_S sb)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul

lemma minimalPrimes_map_fractionRing {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    {I Z : Ideal (MvPolynomial (Fin d) S)} [Z.IsPrime]
    (hZ_base : Z.comap MvPolynomial.C = ⊥)
    (hZ_min : Z ∈ I.minimalPrimes) :
    Z.map (MvPolynomial.map (algebraMap S (FractionRing S))) ∈
      (I.map (MvPolynomial.map (algebraMap S (FractionRing S)))).minimalPrimes := by
  let K_S := FractionRing S
  let ι := MvPolynomial.map (σ := Fin d) (algebraMap S K_S)
  haveI : (Z.map ι).IsPrime := isPrime_map_fractionRing Z hZ_base
  have hcomap : (Z.map ι).comap ι = Z := comap_map_fractionRing_eq Z hZ_base
  refine ⟨⟨inferInstance, Ideal.map_mono hZ_min.1.2⟩, ?_⟩
  intro P ⟨hP_prime, hI_le_P⟩ hP_le_Z
  haveI := hP_prime
  have hP_over : P.comap ι = Z := by
    have h1 : P.comap ι ≤ Z := by rw [← hcomap]; exact Ideal.comap_mono hP_le_Z
    have h2 : I ≤ P.comap ι := Ideal.map_le_iff_le_comap.mp hI_le_P
    exact le_antisymm h1 (hZ_min.2 ⟨Ideal.IsPrime.comap ι, h2⟩ h1)
  rw [Ideal.map_le_iff_le_comap, hP_over]

/-- **Localization Isomorphism over `FractionRing S` (`locEquiv_mvPoly_fractionRing`):** -/
def locEquiv_mvPoly_fractionRing {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (Z : Ideal (MvPolynomial (Fin d) S)) [Z.IsPrime]
    (hZ_base : Z.comap MvPolynomial.C = ⊥) :
    let K_S := FractionRing S
    let ι : MvPolynomial (Fin d) S →+* MvPolynomial (Fin d) K_S :=
      MvPolynomial.map (algebraMap S K_S)
    haveI : (Z.map ι).IsPrime := isPrime_map_fractionRing Z hZ_base
    Localization.AtPrime Z ≃+* Localization.AtPrime (Z.map ι) := by
  intro K_S ι
  haveI : (Z.map ι).IsPrime := isPrime_map_fractionRing Z hZ_base
  have hcomap : (Z.map ι).comap ι = Z := comap_map_fractionRing_eq Z hZ_base
  let A := Localization.AtPrime Z
  let B := Localization.AtPrime (Z.map ι)
  let fwd : A →+* B :=
    IsLocalization.map (M := Z.primeCompl) (T := (Z.map ι).primeCompl) B ι
      (fun x hx => by change ι x ∉ Z.map ι; rw [← Ideal.mem_comap, hcomap]; exact hx)
  let liftK : K_S →+* A :=
    IsLocalization.lift (M := nonZeroDivisors S)
      (g := (algebraMap (MvPolynomial (Fin d) S) A).comp MvPolynomial.C)
      (fun s => IsLocalization.map_units A ⟨MvPolynomial.C s.1, Ideal.mem_primeCompl_iff.mpr fun hmem => by
        have : s.1 ∈ Z.comap MvPolynomial.C := hmem
        rw [hZ_base, Ideal.mem_bot] at this
        exact nonZeroDivisors.ne_zero s.2 this⟩)
  let liftR : MvPolynomial (Fin d) K_S →+* A :=
    MvPolynomial.eval₂Hom liftK (fun i => algebraMap (MvPolynomial (Fin d) S) A (MvPolynomial.X i))
  have hliftR_ι : ∀ f : MvPolynomial (Fin d) S, liftR (ι f) = algebraMap (MvPolynomial (Fin d) S) A f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C s =>
      simp only [ι, MvPolynomial.map_C, liftR, MvPolynomial.eval₂Hom_C, liftK, IsLocalization.lift_eq]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ι, liftR]
  have hliftR_unit : ∀ r : (Z.map ι).primeCompl, IsUnit (liftR r.1) := by
    intro ⟨r, hr⟩
    obtain ⟨s, hs, r0, hr0⟩ := mvPoly_fractionRing_clear_denom r
    have hr0_notZ : r0 ∉ Z := fun h => hr (by
      have h1 : MvPolynomial.C (algebraMap S K_S s) * r ∈ Z.map ι := by
        rw [hr0]; exact Ideal.mem_map_of_mem ι h
      have hne : algebraMap S K_S s ≠ 0 := fun h0 => hs (IsFractionRing.injective S K_S (by rw [h0, map_zero]))
      have h2 := Ideal.mul_mem_left (Z.map ι) (MvPolynomial.C (algebraMap S K_S s)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2)
    have hmul : liftR (MvPolynomial.C (algebraMap S K_S s)) * liftR r = algebraMap _ A r0 := by
      rw [← map_mul, hr0, hliftR_ι]
    have hu_r0 : IsUnit (algebraMap (MvPolynomial (Fin d) S) A r0) :=
      IsLocalization.map_units A ⟨r0, Ideal.mem_primeCompl_iff.mpr hr0_notZ⟩
    rw [← hmul] at hu_r0
    exact isUnit_of_mul_isUnit_right hu_r0
  let bwd : B →+* A := IsLocalization.lift (M := (Z.map ι).primeCompl) hliftR_unit
  have hfg : bwd.comp fwd = RingHom.id A := by
    apply IsLocalization.ringHom_ext Z.primeCompl
    exact RingHom.ext fun f => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd,
        IsLocalization.map_eq, IsLocalization.lift_eq, hliftR_ι]
  have hgf : fwd.comp bwd = RingHom.id B := by
    apply IsLocalization.ringHom_ext (Z.map ι).primeCompl
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, IsLocalization.lift_eq]
      obtain ⟨⟨u, v⟩, hr_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) r
      dsimp only at hr_eq; subst hr_eq
      have hv_ne : v.1 ≠ 0 := nonZeroDivisors.ne_zero v.2
      have h1 : liftR (MvPolynomial.C (IsLocalization.mk' K_S u v)) = liftK (IsLocalization.mk' K_S u v) := by
        simp [liftR]
      rw [h1]
      have hspec_A : algebraMap (MvPolynomial (Fin d) S) A (MvPolynomial.C v.1) *
          liftK (IsLocalization.mk' K_S u v) =
          algebraMap (MvPolynomial (Fin d) S) A (MvPolynomial.C u) := by
        have := congrArg liftK (IsLocalization.mk'_spec' K_S u v)
        rw [map_mul] at this
        simpa [liftK, IsLocalization.lift_eq] using this
      have hspec_B : algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (algebraMap S K_S v.1)) *
          fwd (liftK (IsLocalization.mk' K_S u v)) =
          algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (algebraMap S K_S u)) := by
        have := congrArg fwd hspec_A
        rw [map_mul] at this
        simpa [fwd, IsLocalization.map_eq, ι, MvPolynomial.map_C] using this
      have hspec_B2 : algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (algebraMap S K_S v.1)) *
          algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (IsLocalization.mk' K_S u v)) =
          algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (algebraMap S K_S u)) := by
        rw [← map_mul, ← map_mul, IsLocalization.mk'_spec']
      have hu_v : IsUnit (algebraMap (MvPolynomial (Fin d) K_S) B (MvPolynomial.C (algebraMap S K_S v.1))) :=
        IsLocalization.map_units B ⟨MvPolynomial.C (algebraMap S K_S v.1),
          Ideal.mem_primeCompl_iff.mpr fun hmem => by
            have hv_mem : MvPolynomial.C v.1 ∈ Z := by
              rw [← hcomap, Ideal.mem_comap]; simpa [ι] using hmem
            have : v.1 ∈ Z.comap MvPolynomial.C := hv_mem
            rw [hZ_base, Ideal.mem_bot] at this
            exact hv_ne this⟩
      exact hu_v.mul_left_cancel (hspec_B.trans hspec_B2.symm)
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, IsLocalization.lift_eq,
        liftR, MvPolynomial.eval₂Hom_X', fwd, IsLocalization.map_eq, ι, MvPolynomial.map_X]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => congrArg (fun h => h x) hfg
      right_inv := fun y => congrArg (fun h => h y) hgf
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

lemma locEquiv_mvPoly_fractionRing_algebraMap {S : Type*} [CommRing S] [IsDomain S] {d : ℕ}
    (Z : Ideal (MvPolynomial (Fin d) S)) [Z.IsPrime]
    (hZ_base : Z.comap MvPolynomial.C = ⊥)
    [(Z.map (MvPolynomial.map (algebraMap S (FractionRing S)))).IsPrime]
    (f : MvPolynomial (Fin d) S) :
    (locEquiv_mvPoly_fractionRing Z hZ_base) (algebraMap (MvPolynomial (Fin d) S) (Localization.AtPrime Z) f) =
      algebraMap (MvPolynomial (Fin d) (FractionRing S))
        (Localization.AtPrime (Z.map (MvPolynomial.map (algebraMap S (FractionRing S)))))
        (MvPolynomial.map (algebraMap S (FractionRing S)) f) := by
  simp only [locEquiv_mvPoly_fractionRing, RingEquiv.coe_mk, Equiv.coe_fn_mk, IsLocalization.map_eq]

/-- Analytic `n → ∞` limit cancelling `n^k / k!` against `Nat.choose (n + k - 1) k`. -/
lemma asymp_choose_limit {k : ℕ} (hk : 1 ≤ k) {L_val R_val : ℝ} (hR_nn : 0 ≤ R_val)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      L_val * ((n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) ≤
        ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * R_val) :
    L_val ≤ R_val := by
  have hchoose_le : ∀ n : ℕ, 1 ≤ n →
      ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) ≤
        ((n + k : ℕ) : ℝ) ^ k := by
    intro n _
    have h1 : Nat.choose (n + k - 1) k * Nat.factorial k = Nat.descFactorial (n + k - 1) k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : Nat.descFactorial (n + k - 1) k ≤ (n + k) ^ k := by
      have hdesc : ∀ a b : ℕ, Nat.descFactorial a b ≤ a ^ b := by
        intro a b; induction b with
        | zero => simp
        | succ b ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (Nat.sub_le a b) ih
      exact (hdesc (n + k - 1) k).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) k)
    exact_mod_cast (h1.symm ▸ h2)
  have hstep : ∀ n : ℕ, 1 ≤ n → L_val ≤ (1 + (k : ℝ) / (n : ℝ)) ^ k * R_val := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfac_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 := hbound n hn
    have h2 : L_val * (n : ℝ) ^ k ≤
        (((Nat.choose (n + k - 1) k : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ)) * R_val := by
      have := mul_le_mul_of_nonneg_right h1 hfac_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hfac_pos.ne'] at this
      linarith
    have h3 : L_val * (n : ℝ) ^ k ≤ ((n + k : ℕ) : ℝ) ^ k * R_val :=
      h2.trans (mul_le_mul_of_nonneg_right (hchoose_le n hn) hR_nn)
    have h4 : ((n + k : ℕ) : ℝ) / (n : ℝ) = 1 + (k : ℝ) / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    have hdiv : L_val ≤ (((n + k : ℕ) : ℝ) / (n : ℝ)) ^ k * R_val := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hn_pos k)]
      exact h3
    rwa [h4] at hdiv
  by_contra hlt
  push Not at hlt
  set ε : ℝ := L_val - R_val
  have hε : 0 < ε := by linarith
  -- Since `(1 + k / n)^k → 1`, for large `n` we have `(1 + k / n)^k * R_val < L_val`.
  have htend : Filter.Tendsto (fun n : ℕ => (1 + (k : ℝ) / (n : ℝ)) ^ k * R_val)
      Filter.atTop (nhds (1 ^ k * R_val)) := by
    refine Filter.Tendsto.mul ?_ tendsto_const_nhds
    refine Filter.Tendsto.pow ?_ k
    have h0 : Filter.Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  rw [one_pow, one_mul] at htend
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (by positivity)
  let n := max 1 N₀
  have hdist := hN₀ n (le_max_right 1 N₀)
  rw [Real.dist_eq, abs_lt] at hdist
  have hle := hstep n (le_max_left 1 N₀)
  linarith

/-- Analytic `D → ∞` limit for `⌊D * c j⌋₊ / D → c j` and `⌈D * B⌉₊ / D → B`. -/
lemma asymp_floor_ceil_limit {d k : ℕ} (c : Fin d → ℝ) (hc : ∀ j, 0 < c j)
    {A_val B_val : ℝ} (hA_nn : 0 ≤ A_val) (hB_pos : 0 < B_val)
    (hbound : ∀ D : ℕ, 1 ≤ D → (∀ j, 1 ≤ Nat.floor ((D : ℝ) * c j)) →
      (∏ j : Fin d, ((Nat.floor ((D : ℝ) * c j) : ℝ) / (D : ℝ))) * A_val ≤
        ((Nat.ceil ((D : ℝ) * B_val) : ℝ) / (D : ℝ)) ^ k) :
    (∏ j : Fin d, c j) * A_val ≤ B_val ^ k := by
  have htend_fl : ∀ j : Fin d,
      Filter.Tendsto (fun D : ℕ => (Nat.floor ((D : ℝ) * c j) : ℝ) / (D : ℝ))
        Filter.atTop (nhds (c j)) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun D : ℕ => c j - 1 / (D : ℝ))
      (h := fun _ : ℕ => c j) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Filter.Tendsto (fun D : ℕ => (1 : ℝ) / (D : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hlt := Nat.lt_floor_add_one ((D : ℝ) * c j)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hDpos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      rw [div_le_iff₀ hDpos, mul_comm (c j)]
      exact Nat.floor_le (mul_nonneg hDpos.le (hc j).le)
  have htend_cl : Filter.Tendsto (fun D : ℕ => (Nat.ceil ((D : ℝ) * B_val) : ℝ) / (D : ℝ))
      Filter.atTop (nhds B_val) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => B_val)
      (h := fun D : ℕ => B_val + 1 / (D : ℝ)) tendsto_const_nhds ?_ ?_ ?_
    · have h0 : Filter.Tendsto (fun D : ℕ => (1 : ℝ) / (D : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      rw [le_div_iff₀ hDpos, mul_comm]
      exact Nat.le_ceil _
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      rw [div_le_iff₀ hDpos, add_mul, div_mul_cancel₀ _ hDpos.ne', mul_comm B_val]
      exact (Nat.ceil_lt_add_one (mul_nonneg hDpos.le hB_pos.le)).le
  have htend_L : Filter.Tendsto
      (fun D : ℕ => (∏ j : Fin d, ((Nat.floor ((D : ℝ) * c j) : ℝ) / (D : ℝ))) * A_val)
      Filter.atTop (nhds ((∏ j : Fin d, c j) * A_val)) :=
    (tendsto_finsetProd Finset.univ fun j _ => htend_fl j).mul tendsto_const_nhds
  have htend_R : Filter.Tendsto
      (fun D : ℕ => ((Nat.ceil ((D : ℝ) * B_val) : ℝ) / (D : ℝ)) ^ k)
      Filter.atTop (nhds (B_val ^ k)) := htend_cl.pow k
  have hev : ∀ᶠ D : ℕ in Filter.atTop,
      (∏ j : Fin d, ((Nat.floor ((D : ℝ) * c j) : ℝ) / (D : ℝ))) * A_val ≤
        ((Nat.ceil ((D : ℝ) * B_val) : ℝ) / (D : ℝ)) ^ k := by
    let D₀ : ℕ := Finset.univ.sup (fun j : Fin d => Nat.ceil (1 / c j)) + 1
    have hD₀ : ∀ D ≥ D₀, ∀ j : Fin d, 1 ≤ Nat.floor ((D : ℝ) * c j) := by
      intro D hD j
      apply Nat.le_floor
      have h1 : (Nat.ceil (1 / c j) : ℝ) ≤ (D : ℝ) := by
        have : Nat.ceil (1 / c j) ≤ D₀ := Nat.le_succ_of_le (Finset.le_sup (f := fun j : Fin d => Nat.ceil (1 / c j)) (Finset.mem_univ j))
        exact_mod_cast this.trans hD
      have h2 : 1 / c j ≤ (D : ℝ) := (Nat.le_ceil _).trans h1
      rw [div_le_iff₀ (hc j)] at h2; rw [Nat.cast_one]; linarith
    filter_upwards [Filter.eventually_ge_atTop D₀] with D hD
    have hD1 : 1 ≤ D := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hD
    exact hbound D hD1 (hD₀ D hD)
  exact le_of_tendsto_of_tendsto htend_L htend_R hev

/-- Construct a `ℂ`-derivation `D : Derivation ℂ K_Z K_Z` from any vector `v : Fin (m + 1) → K_Z`
orthogonal to `rowspace((ringJacobian g).map toK)`. -/
lemma exists_deriv_KZ_of_orth {A B : ℂ} {m n_g : ℕ}
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg : Ideal.span (Set.range g) = Z)
    (v : Fin (m + 1) → FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
    (horth : ∀ r : Fin n_g,
      ∑ a : Fin (m + 1),
        (((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
          (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z))
            (ringJacobian g r a)) * v a = 0) :
    let R := EllipticAffineRing ℂ A B m
    let K_Z := FractionRing (R ⧸ Z)
    let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
    ∃ D : Derivation ℂ K_Z K_Z, ∀ f : R,
      D (toK f) = v 0 * toK (deltaCoeff f) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f) := by
  intro R K_Z toK
  let D_R : R → K_Z := fun f =>
    v 0 * toK (deltaCoeff f) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f)
  have hDR_add : ∀ f₁ f₂, D_R (f₁ + f₂) = D_R f₁ + D_R f₂ := by
    intro f₁ f₂
    dsimp only [D_R]
    rw [deltaCoeff_add, map_add, mul_add]
    simp_rw [map_add, mul_add, Finset.sum_add_distrib]
    ring
  have hDR_smul : ∀ (c : ℂ) f, D_R (c • f) = c • D_R f := by
    intro c f
    have hsm : ∀ p : R, c • p = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) * p := fun p => by
      rw [Algebra.smul_def]; rfl
    have hd : deltaCoeff (c • f) = c • deltaCoeff f := by
      rw [hsm f, deltaCoeff_mul, deltaCoeff_C, WeierstrassCoordRing.delta_ofBase, map_zero, zero_mul,
        zero_add, ← hsm (deltaCoeff f)]
    have hp : ∀ i : Fin m, MvPolynomial.pderiv i (c • f) = c • MvPolynomial.pderiv i f := by
      intro i
      rw [hsm f, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, ← hsm (MvPolynomial.pderiv i f)]
    dsimp only [D_R]; rw [hd, map_smul, mul_smul_comm]
    have hsum_sm : ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i (c • f)) =
        c • ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hp, map_smul, mul_smul_comm]
    rw [hsum_sm, ← smul_add]
  have hDR_mul : ∀ f₁ f₂, D_R (f₁ * f₂) = toK f₁ * D_R f₂ + toK f₂ * D_R f₁ := by
    intro f₁ f₂
    dsimp only [D_R]
    rw [deltaCoeff_mul, map_add, map_mul, map_mul]
    have hpd : ∀ i : Fin m, toK (MvPolynomial.pderiv i (f₁ * f₂)) =
        toK f₁ * toK (MvPolynomial.pderiv i f₂) + toK f₂ * toK (MvPolynomial.pderiv i f₁) := fun i => by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]; ring
    simp_rw [hpd]
    have hsum : ∑ i : Fin m, v i.succ * (toK f₁ * toK (MvPolynomial.pderiv i f₂) + toK f₂ * toK (MvPolynomial.pderiv i f₁)) =
        toK f₁ * ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f₂) +
        toK f₂ * ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f₁) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; ring
  have hDR_Z : ∀ z ∈ Z, D_R z = 0 := by
    intro z hz
    rw [← hg] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, rfl⟩
      have h := horth r
      rw [Fin.sum_univ_succ] at h
      have h0 : ringJacobian g r 0 = deltaCoeff (g r) := rfl
      have hs : ∀ i : Fin m, ringJacobian g r i.succ = MvPolynomial.pderiv i (g r) := fun _ => rfl
      simp only [h0, hs] at h
      calc D_R (g r) = toK (deltaCoeff (g r)) * v 0 + ∑ i : Fin m, toK (MvPolynomial.pderiv i (g r)) * v i.succ := by
            simp only [D_R, mul_comm]
        _ = 0 := h
    · have : D_R 0 = 0 := by
        have h := hDR_add 0 0; rw [add_zero] at h; exact add_left_cancel (h.symm.trans (add_zero _).symm)
      exact this
    · intro x y _ _ hx hy; rw [hDR_add, hx, hy, add_zero]
    · intro r x hx_mem hx
      rw [smul_eq_mul, hDR_mul, hx, mul_zero, zero_add]
      have hxZ : x ∈ Z := by rw [← hg]; exact hx_mem
      have htoK0 : toK x = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z x) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hxZ, map_zero]
      rw [htoK0, zero_mul]
  -- Descend `D_R` to `R ⧸ Z → K_Z`, then extend via quotient rule to `K_Z → K_Z`.
  let D_Q : (R ⧸ Z) → K_Z := Quotient.lift D_R (fun a b hab => by
    have hsub : a - b ∈ Z := by
      have : Ideal.Quotient.mk Z a = Ideal.Quotient.mk Z b := Quotient.sound hab
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, this, sub_self])
    have h0 := hDR_Z (a - b) hsub
    have hsub_eq : D_R (a - b) = D_R a - D_R b := by
      have h := hDR_add (a - b) b; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
    exact sub_eq_zero.mp (hsub_eq.symm.trans h0))
  have hDQ_mk : ∀ f : R, D_Q (Ideal.Quotient.mk Z f) = D_R f := fun _ => rfl
  have hDQ_add : ∀ x y : R ⧸ Z, D_Q (x + y) = D_Q x + D_Q y := fun x y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, hDQ_mk, hDQ_mk, hDQ_mk, hDR_add]
  have hDQ_smul : ∀ (c : ℂ) (x : R ⧸ Z), D_Q (c • x) = c • D_Q x := fun c x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change D_Q (Ideal.Quotient.mk Z (c • a)) = c • D_Q (Ideal.Quotient.mk Z a)
    rw [hDQ_mk, hDQ_mk, hDR_smul]
  have hDQ_mul : ∀ x y : R ⧸ Z, D_Q (x * y) = algebraMap (R ⧸ Z) K_Z x * D_Q y + algebraMap (R ⧸ Z) K_Z y * D_Q x := fun x y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, hDQ_mk, hDQ_mk, hDQ_mk, hDR_mul]; rfl
  -- Extend to `K_Z` via `D(a / b) = (b * D_Q a - a * D_Q b) / b^2`.
  have hfrac_wd : ∀ (a₁ a₂ : R ⧸ Z) (b₁ b₂ : nonZeroDivisors (R ⧸ Z)),
      IsLocalization.mk' K_Z a₁ b₁ = IsLocalization.mk' K_Z a₂ b₂ →
      (algebraMap (R ⧸ Z) K_Z b₁.1 * D_Q a₁ - algebraMap (R ⧸ Z) K_Z a₁ * D_Q b₁.1) /
        (algebraMap (R ⧸ Z) K_Z b₁.1) ^ 2 =
      (algebraMap (R ⧸ Z) K_Z b₂.1 * D_Q a₂ - algebraMap (R ⧸ Z) K_Z a₂ * D_Q b₂.1) /
        (algebraMap (R ⧸ Z) K_Z b₂.1) ^ 2 := by
    intro a₁ a₂ b₁ b₂ heq
    have hb1 : algebraMap (R ⧸ Z) K_Z b₁.1 ≠ 0 := by
      intro h; exact nonZeroDivisors.ne_zero b₁.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    have hb2 : algebraMap (R ⧸ Z) K_Z b₂.1 ≠ 0 := by
      intro h; exact nonZeroDivisors.ne_zero b₂.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    have hcross : a₁ * b₂.1 = a₂ * b₁.1 := by
      have h1 := (IsLocalization.mk'_eq_iff_eq (M := nonZeroDivisors (R ⧸ Z)) (S := K_Z)).mp heq
      exact IsFractionRing.injective (R ⧸ Z) K_Z (by
        have h2 : algebraMap (R ⧸ Z) K_Z a₁ * algebraMap (R ⧸ Z) K_Z b₂.1 =
            algebraMap (R ⧸ Z) K_Z a₂ * algebraMap (R ⧸ Z) K_Z b₁.1 := by
          have := congrArg (fun z => algebraMap (R ⧸ Z) K_Z b₁.1 * (algebraMap (R ⧸ Z) K_Z b₂.1 * z)) heq
          -- Direct computation using `mk'_spec'`
          calc algebraMap (R ⧸ Z) K_Z a₁ * algebraMap (R ⧸ Z) K_Z b₂.1
              = (algebraMap (R ⧸ Z) K_Z b₁.1 * IsLocalization.mk' K_Z a₁ b₁) * algebraMap (R ⧸ Z) K_Z b₂.1 := by
                rw [IsLocalization.mk'_spec']
            _ = algebraMap (R ⧸ Z) K_Z b₁.1 * (algebraMap (R ⧸ Z) K_Z b₂.1 * IsLocalization.mk' K_Z a₂ b₂) := by
                rw [heq]; ring
            _ = algebraMap (R ⧸ Z) K_Z b₁.1 * algebraMap (R ⧸ Z) K_Z a₂ := by rw [IsLocalization.mk'_spec']
            _ = algebraMap (R ⧸ Z) K_Z a₂ * algebraMap (R ⧸ Z) K_Z b₁.1 := by ring
        simpa only [map_mul] using h2)
    have hDcross := congrArg D_Q hcross
    rw [hDQ_mul, hDQ_mul] at hDcross
    have hcrossK : algebraMap (R ⧸ Z) K_Z a₁ * algebraMap (R ⧸ Z) K_Z b₂.1 =
        algebraMap (R ⧸ Z) K_Z a₂ * algebraMap (R ⧸ Z) K_Z b₁.1 := by
      simpa only [map_mul] using congrArg (algebraMap (R ⧸ Z) K_Z) hcross
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination algebraMap (R ⧸ Z) K_Z b₁.1 * algebraMap (R ⧸ Z) K_Z b₂.1 * hDcross -
      (algebraMap (R ⧸ Z) K_Z b₁.1 * D_Q b₂.1 + algebraMap (R ⧸ Z) K_Z b₂.1 * D_Q b₁.1) * hcrossK
  let D_fun : K_Z → K_Z := fun z =>
    let ab := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z)
    (algebraMap (R ⧸ Z) K_Z ab.2.1 * D_Q ab.1 - algebraMap (R ⧸ Z) K_Z ab.1 * D_Q ab.2.1) /
      (algebraMap (R ⧸ Z) K_Z ab.2.1) ^ 2
  have hDfun_mk' : ∀ (a : R ⧸ Z) (b : nonZeroDivisors (R ⧸ Z)),
      D_fun (IsLocalization.mk' K_Z a b) =
        (algebraMap (R ⧸ Z) K_Z b.1 * D_Q a - algebraMap (R ⧸ Z) K_Z a * D_Q b.1) /
          (algebraMap (R ⧸ Z) K_Z b.1) ^ 2 := by
    intro a b
    exact hfrac_wd _ a _ b (Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) (IsLocalization.mk' K_Z a b)))
  have hDfun_alg : ∀ x : R ⧸ Z, D_fun (algebraMap (R ⧸ Z) K_Z x) = D_Q x := by
    intro x
    have h1 : algebraMap (R ⧸ Z) K_Z x = IsLocalization.mk' K_Z x 1 := (IsLocalization.mk'_one (M := nonZeroDivisors (R ⧸ Z)) K_Z x).symm
    rw [h1, hDfun_mk']
    have hD1 : D_Q 1 = 0 := by
      have h := hDQ_mul 1 1; simp only [mul_one, map_one, one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    simp [hD1]
  have hDfun_add : ∀ z₁ z₂ : K_Z, D_fun (z₁ + z₂) = D_fun z₁ + D_fun z₂ := by
    intro z₁ z₂
    obtain ⟨⟨a₁, b₁⟩, h1⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z₁
    obtain ⟨⟨a₂, b₂⟩, h2⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z₂
    dsimp only at h1 h2; subst h1 h2
    rw [← IsLocalization.mk'_add, hDfun_mk', hDfun_mk', hDfun_mk']
    have hb1 : algebraMap (R ⧸ Z) K_Z b₁.1 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero b₁.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    have hb2 : algebraMap (R ⧸ Z) K_Z b₂.1 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero b₂.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    simp only [Submonoid.coe_mul, map_mul, map_add, hDQ_add, hDQ_mul]
    rw [div_add_div _ _ (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb1 hb2)) (mul_ne_zero (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2))]
    ring
  have hDfun_smul : ∀ (c : ℂ) (z : K_Z), D_fun (c • z) = c • D_fun z := by
    intro c z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z
    dsimp only at hz; subst hz
    have hcz : c • IsLocalization.mk' K_Z a b = IsLocalization.mk' K_Z (c • a) b := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (R ⧸ Z) K_Z,
        ← IsLocalization.mk'_one (M := nonZeroDivisors (R ⧸ Z)) K_Z (algebraMap ℂ (R ⧸ Z) c),
        ← IsLocalization.mk'_mul, one_mul, ← Algebra.smul_def]
    have halg_smul : algebraMap (R ⧸ Z) K_Z (c • a) = algebraMap ℂ K_Z c * algebraMap (R ⧸ Z) K_Z a := by
      have hsm : c • a = algebraMap ℂ (R ⧸ Z) c * a := Algebra.smul_def c a
      rw [hsm, map_mul, ← IsScalarTower.algebraMap_apply ℂ (R ⧸ Z) K_Z]
    rw [hcz, hDfun_mk', hDfun_mk', hDQ_smul, halg_smul, Algebra.smul_def, Algebra.smul_def]
    ring
  have hDfun_mul : ∀ z₁ z₂ : K_Z, D_fun (z₁ * z₂) = z₁ * D_fun z₂ + z₂ * D_fun z₁ := by
    intro z₁ z₂
    obtain ⟨⟨a₁, b₁⟩, h1⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z₁
    obtain ⟨⟨a₂, b₂⟩, h2⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) z₂
    dsimp only at h1 h2; subst h1 h2
    rw [← IsLocalization.mk'_mul, hDfun_mk', hDfun_mk', hDfun_mk']
    have hb1 : algebraMap (R ⧸ Z) K_Z b₁.1 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero b₁.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    have hb2 : algebraMap (R ⧸ Z) K_Z b₂.1 ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero b₂.2 (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h, map_zero]))
    have hz1 : IsLocalization.mk' K_Z a₁ b₁ = algebraMap (R ⧸ Z) K_Z a₁ / algebraMap (R ⧸ Z) K_Z b₁.1 := by
      rw [eq_div_iff hb1, mul_comm, IsLocalization.mk'_spec']
    have hz2 : IsLocalization.mk' K_Z a₂ b₂ = algebraMap (R ⧸ Z) K_Z a₂ / algebraMap (R ⧸ Z) K_Z b₂.1 := by
      rw [eq_div_iff hb2, mul_comm, IsLocalization.mk'_spec']
    rw [hz1, hz2]
    simp only [Submonoid.coe_mul, map_mul, hDQ_mul]
    rw [div_mul_div_comm, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero hb1 (pow_ne_zero 2 hb2)) (mul_ne_zero hb2 (pow_ne_zero 2 hb1)),
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb1 hb2))
        (mul_ne_zero (mul_ne_zero hb1 (pow_ne_zero 2 hb2)) (mul_ne_zero hb2 (pow_ne_zero 2 hb1)))]
    ring
  refine ⟨{
    toFun := D_fun
    map_add' := hDfun_add
    map_smul' := hDfun_smul
    map_one_eq_zero' := by
      change D_fun 1 = 0
      rw [← map_one (algebraMap (R ⧸ Z) K_Z), hDfun_alg]
      have h := hDQ_mul 1 1; simp only [mul_one, map_one, one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    leibniz' := fun z₁ z₂ => by
      change D_fun (z₁ * z₂) = z₁ • D_fun z₂ + z₂ • D_fun z₁
      simp only [smul_eq_mul, hDfun_mul]
  }, fun f => ?_⟩
  change D_fun (algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z f)) = D_R f
  rw [hDfun_alg, hDQ_mk]

/-- For a matrix `M` in descending RREF with pivots `piv`, every non-pivot column `j ∉ pivSet`
defines an explicit kernel vector `v` with `v j' = δ_{j', j}` on non-pivot columns. -/
lemma exists_orth_free_col {K : Type*} [Field K] {m k : ℕ}
    {M : Matrix (Fin k) (Fin (m + 1)) K} {piv : Fin k → Fin (m + 1)}
    (hRREF : IsDescRREF M piv) (j : Fin (m + 1)) (hj : j ∉ Finset.univ.image piv) :
    ∃ v : Fin (m + 1) → K,
      (∀ r : Fin k, ∑ a : Fin (m + 1), M r a * v a = 0) ∧
      (∀ j' : Fin (m + 1), j' ∉ Finset.univ.image piv → v j' = if j' = j then 1 else 0) := by
  let pivSet : Finset (Fin (m + 1)) := Finset.univ.image piv
  let v : Fin (m + 1) → K := fun a =>
    if h : a ∈ pivSet then
      -(M (Classical.choose (Finset.mem_image.mp h)) j)
    else
      if a = j then 1 else 0
  have hv_piv : ∀ r : Fin k, v (piv r) = -M r j := by
    intro r
    have hmem : piv r ∈ pivSet := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    simp only [v, dite_eq_left hmem]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
    have hreq : Classical.choose (Finset.mem_image.mp hmem) = r := hRREF.piv_injective hspec.2
    rw [hreq]
  have hv_free : ∀ j' : Fin (m + 1), j' ∉ pivSet → v j' = if j' = j then 1 else 0 := by
    intro j' hj'
    simp only [v, dite_eq_right hj']
  refine ⟨v, fun r => ?_, hv_free⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ pivSet)]
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => a ∈ pivSet), M r a * v a = -M r j := by
    have hfilt : Finset.univ.filter (fun a => a ∈ pivSet) = pivSet := by ext a; simp
    rw [hfilt, Finset.sum_image (fun x _ y _ hxy => hRREF.piv_injective hxy)]
    rw [Finset.sum_eq_single r]
    · rw [hRREF.pivot_one r, one_mul, hv_piv r]
    · intro r' _ hr'r
      rw [hRREF.pivot_col_zero r r' hr'r.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ pivSet), M r a * v a = M r j := by
    rw [Finset.sum_eq_single j]
    · rw [hv_free j hj, if_pos rfl, mul_one]
    · intro a ha haj
      have ha_not : a ∉ pivSet := (Finset.mem_filter.mp ha).2
      rw [hv_free a ha_not, if_neg haj, mul_zero]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h
  rw [h1, h2, neg_add_cancel]

/-- Smooth Weierstrass discriminant identity in `WeierstrassCoordRing ℂ A B`:
`-(4 A^3 + 27 B^2) = 3 (2 A x - 3 B) (3 y^2 - x (3 x^2 + A)) - 4 A^2 (3 x^2 + A)`. -/
lemma weierstrass_disc_identity (A B : ℂ) :
    let x := WeierstrassCoordRing.xGen (R := ℂ) A B
    let y := WeierstrassCoordRing.yGen (R := ℂ) A B
    let cA := WeierstrassCoordRing.ofBase (R := ℂ) A B A
    let cB := WeierstrassCoordRing.ofBase (R := ℂ) A B B
    WeierstrassCoordRing.ofBase (R := ℂ) A B (-(4 * A ^ 3 + 27 * B ^ 2)) =
      3 * (2 * cA * x - 3 * cB) * (3 * y ^ 2 - x * (3 * x ^ 2 + cA)) -
        4 * cA ^ 2 * (3 * x ^ 2 + cA) := by
  intro x y cA cB
  have hysq : y ^ 2 = x ^ 3 + cA * x + cB := WeierstrassCoordRing.yGen_sq A B
  rw [hysq]
  have hmap : WeierstrassCoordRing.ofBase (R := ℂ) A B (-(4 * A ^ 3 + 27 * B ^ 2)) =
      -(4 * cA ^ 3 + 27 * cB ^ 2) := by
    simp only [cA, cB, WeierstrassCoordRing.ofBase]
    apply WeierstrassCoordRing.ext <;> simp [pow_two, pow_three, map_neg, map_add, map_mul, map_pow, map_ofNat]
  rw [hmap]
  ring

/-- In `K_Z` (`hΔ : 4 A^3 + 27 B^2 ≠ 0`), `2 * yGen` and `3 * xGen^2 + A` cannot both vanish. -/
lemma weierstrass_derivs_not_both_zero {A B : ℂ} {m : ℕ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime] :
    let R := EllipticAffineRing ℂ A B m
    let K_Z := FractionRing (R ⧸ Z)
    let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
    toK (MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B)) ≠ 0 ∨
      toK (MvPolynomial.C (3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A)) ≠ 0 := by
  intro R K_Z toK
  by_contra hboth
  push Not at hboth
  obtain ⟨hy0, hdx0⟩ := hboth
  haveI : CharZero K_Z := charZero_of_injective_algebraMap (algebraMap ℂ K_Z).injective
  have hy : toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)) = 0 := by
    have h2 : (2 : K_Z) * toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)) = 0 := by
      simpa only [map_mul, map_ofNat] using hy0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hid := congrArg (fun u => toK (MvPolynomial.C u)) (weierstrass_disc_identity A B)
  simp only [map_sub, map_mul, map_pow, map_add, map_ofNat] at hid hdx0
  rw [hy, zero_pow two_ne_zero, mul_zero, hdx0, mul_zero, sub_zero, mul_zero, mul_zero, sub_zero] at hid
  have hne : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (-(4 * A ^ 3 + 27 * B ^ 2)))) ≠ 0 := by
    have heq : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (-(4 * A ^ 3 + 27 * B ^ 2)))) =
        algebraMap ℂ K_Z (-(4 * A ^ 3 + 27 * B ^ 2)) := toK.commutes _
    rw [heq]
    exact fun h => neg_ne_zero.mpr hΔ ((algebraMap ℂ K_Z).injective (by rw [h, map_zero]))
  exact hne hid

set_option maxHeartbeats 800000 in
/-- Every nonzero prime `Z` of `EllipticAffineRing ℂ A B m` (`4 A^3 + 27 B^2 ≠ 0`) has nonzero
Jacobian row space over `K_Z`. -/
lemma ringJacobian_span_ne_bot_of_ne_bot {A B : ℂ} {m n_g : ℕ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime] (hZ_ne : Z ≠ ⊥)
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg : Ideal.span (Set.range g) = Z) :
    let R := EllipticAffineRing ℂ A B m
    let K_Z := FractionRing (R ⧸ Z)
    let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
    Submodule.span K_Z (Set.range ((ringJacobian g).map toK.toRingHom)) ≠ ⊥ := by
  intro R K_Z toK hbot
  have hgen_zero : ∀ r : Fin n_g, ∀ a : Fin (m + 1), toK (ringJacobian g r a) = 0 := by
    intro r a
    have hmem : ((ringJacobian g).map toK.toRingHom) r ∈ (⊥ : Submodule K_Z _) := by
      rw [← hbot]; exact Submodule.subset_span ⟨r, rfl⟩
    have := congrFun ((Submodule.mem_bot _).mp hmem) a
    simpa using this
  have hpderiv_Z : ∀ z ∈ Z, ∀ i : Fin m, MvPolynomial.pderiv i z ∈ Z := by
    intro z hz i
    rw [← hg] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, rfl⟩
      have h0 := hgen_zero r i.succ
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (MvPolynomial.pderiv i (g r))) = 0 at h0
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h0, map_zero]))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Z.add_mem hx hy
    · intro r x hx_mem hx
      rw [smul_eq_mul, MvPolynomial.pderiv_mul]
      have hxZ : x ∈ Z := by rw [← hg]; exact hx_mem
      first | exact Z.add_mem (Ideal.mul_mem_left Z _ hx) (Ideal.mul_mem_left Z _ hxZ) | exact Z.add_mem (Ideal.mul_mem_left Z _ hxZ) (Ideal.mul_mem_left Z _ hx) | exact Z.add_mem (Ideal.mul_mem_right _ Z hxZ) (Ideal.mul_mem_left Z _ hx) | exact Z.add_mem (Ideal.mul_mem_left Z _ hx) (Ideal.mul_mem_right _ Z hxZ)
  have hdelta_Z : ∀ z ∈ Z, deltaCoeff z ∈ Z := by
    intro z hz
    rw [← hg] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, rfl⟩
      have h0 := hgen_zero r 0
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (deltaCoeff (g r))) = 0 at h0
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [h0, map_zero]))
    · have : deltaCoeff (0 : R) = 0 := by
        have h := deltaCoeff_add (0 : R) (0 : R); rw [add_zero] at h
        exact add_right_cancel (by simpa using h.symm : deltaCoeff (0 : R) + deltaCoeff (0 : R) = 0 + deltaCoeff (0 : R))
      rw [this]; exact Z.zero_mem
    · intro x y _ _ hx hy; rw [deltaCoeff_add]; exact Z.add_mem hx hy
    · intro r x hx_mem hx
      rw [smul_eq_mul, deltaCoeff_mul]
      have hxZ : x ∈ Z := by rw [← hg]; exact hx_mem
      first | exact Z.add_mem (Ideal.mul_mem_left Z _ hx) (Ideal.mul_mem_left Z _ hxZ) | exact Z.add_mem (Ideal.mul_mem_left Z _ hxZ) (Ideal.mul_mem_left Z _ hx) | exact Z.add_mem (Ideal.mul_mem_right _ Z hxZ) (Ideal.mul_mem_left Z _ hx) | exact Z.add_mem (Ideal.mul_mem_left Z _ hx) (Ideal.mul_mem_right _ Z hxZ)
  -- Pick nonzero `z ∈ Z` of minimal `totalDegree`.
  have hex : ∃ d : ℕ, ∃ z ∈ Z, z ≠ 0 ∧ z.totalDegree = d := by
    have hne_bot : ∃ z ∈ Z, z ≠ 0 := by
      by_contra h; push Not at h
      exact hZ_ne (eq_bot_iff.mpr fun z hz => h z hz)
    obtain ⟨z, hz, hz_ne⟩ := hne_bot
    exact ⟨z.totalDegree, z, hz, hz_ne, rfl⟩
  let d_min := Nat.find hex
  obtain ⟨z, hzZ, hz_ne, hz_deg⟩ := Nat.find_spec hex
  by_cases hd0 : d_min = 0
  · -- `z` has totalDegree 0, so `z = C u` for some nonzero `u ∈ WeierstrassCoordRing ℂ A B`.
    have hz0 : z.totalDegree = 0 := hz_deg.trans hd0
    let u := z.coeff 0
    have hz_eq : z = MvPolynomial.C u := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz0
    have hu_ne : u ≠ 0 := fun h => hz_ne (by rw [hz_eq, h, map_zero])
    -- Since `C u ∈ Z`, `toK (C u) = 0`, so `WeierstrassCoordRing.xGen` is algebraic over `ℂ` in `K_Z`!
    -- Wait: even simpler, `u = p(x) + y q(x)` has norm `p(x)^2 - (x^3 + A x + B) q(x)^2 ∈ ℂ[x] \ {0}` in `Z`!
    let u_conj : WeierstrassCoordRing ℂ A B := ⟨u.p, -u.q⟩
    let P_x : Polynomial ℂ := u.p ^ 2 - weierstrassCubic A B * u.q ^ 2
    have hnorm : u * u_conj = ⟨P_x, 0⟩ := by
      apply WeierstrassCoordRing.ext
      · simp only [WeierstrassCoordRing.mul_p, u_conj, P_x, pow_two]; ring
      · change u.p * (-u.q) + u.q * u.p = 0; ring
    have hPx_ne : P_x ≠ 0 := by
      intro h0
      have hmul0 : u * u_conj = 0 := by
        rw [hnorm, h0]; apply WeierstrassCoordRing.ext <;> rfl
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact hu_ne h1
      · apply hu_ne
        apply WeierstrassCoordRing.ext
        · exact (congrArg WeierstrassCoordRing.p h2 : u.p = 0)
        · have hq0 : -u.q = 0 := congrArg WeierstrassCoordRing.q h2
          exact neg_eq_zero.mp hq0
    -- Pick a nonzero polynomial `Q : Polynomial ℂ` of minimal degree with `C ⟨Q, 0⟩ ∈ Z`.
    have hexQ : ∃ deg : ℕ, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree = deg ∧
        MvPolynomial.C (⟨Q, 0⟩ : WeierstrassCoordRing ℂ A B) ∈ Z := by
      refine ⟨P_x.natDegree, P_x, hPx_ne, rfl, ?_⟩
      rw [← hnorm, map_mul, ← hz_eq]
      exact Ideal.mul_mem_right _ Z hzZ
    let degQ := Nat.find hexQ
    obtain ⟨Q, hQ_ne, hQ_deg, hQ_mem⟩ := Nat.find_spec hexQ
    have hQ_pos : 0 < degQ := by
      by_contra h0
      have hd : Q.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd
      have hc_ne : c ≠ 0 := fun h => hQ_ne (by rw [← hc, h, map_zero])
      have hC_in : MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∈ Z := by
        have heq : (⟨Q, 0⟩ : WeierstrassCoordRing ℂ A B) = WeierstrassCoordRing.ofBase A B c := by
          apply WeierstrassCoordRing.ext <;> simp [← hc, WeierstrassCoordRing.ofBase]
        rwa [← heq]
      have hunit : IsUnit (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) : R) := by
        refine ⟨⟨MvPolynomial.C (WeierstrassCoordRing.ofBase A B c),
          MvPolynomial.C (WeierstrassCoordRing.ofBase A B c⁻¹), ?_, ?_⟩, rfl⟩
        · rw [← map_mul]; change MvPolynomial.C (WeierstrassCoordRing.ofBase A B c * WeierstrassCoordRing.ofBase A B c⁻¹) = 1
          have : WeierstrassCoordRing.ofBase A B c * WeierstrassCoordRing.ofBase A B c⁻¹ = 1 := by
            apply WeierstrassCoordRing.ext
            · change Polynomial.C c * Polynomial.C c⁻¹ + _ = 1
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne]; simp
            · change Polynomial.C c * 0 + 0 * Polynomial.C c⁻¹ = 0; simp
          rw [this, map_one]
        · rw [← map_mul]; change MvPolynomial.C (WeierstrassCoordRing.ofBase A B c⁻¹ * WeierstrassCoordRing.ofBase A B c) = 1
          have : WeierstrassCoordRing.ofBase A B c⁻¹ * WeierstrassCoordRing.ofBase A B c = 1 := by
            apply WeierstrassCoordRing.ext
            · change Polynomial.C c⁻¹ * Polynomial.C c + _ = 1
              rw [← Polynomial.C_mul, inv_mul_cancel₀ hc_ne]; simp
            · change Polynomial.C c⁻¹ * 0 + 0 * Polynomial.C c = 0; simp
          rw [this, map_one]
      exact ‹Z.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Z hC_in hunit)
    -- Apply `deltaCoeff` to `C ⟨Q, 0⟩ ∈ Z`: `delta ⟨Q, 0⟩ = ⟨0, 2 * Q'⟩ = (2 * yGen) * ⟨Q', 0⟩ ∈ Z`!
    have hdel := hdelta_Z _ hQ_mem
    have hdel_eq : deltaCoeff (MvPolynomial.C (⟨Q, 0⟩ : WeierstrassCoordRing ℂ A B) : R) =
        (MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B) : R) *
          (MvPolynomial.C (⟨Q.derivative, 0⟩ : WeierstrassCoordRing ℂ A B) : R) := by
      rw [deltaCoeff_C, ← map_mul]
      congr 1
      rw [two_mul]
      apply WeierstrassCoordRing.ext
      · simp [WeierstrassCoordRing.yGen, WeierstrassCoordRing.delta_p]
      · change 2 * Q.derivative = (0 + 0) * 0 + (1 + 1) * Q.derivative; ring
    rw [hdel_eq] at hdel
    have hQ'_ne : Q.derivative ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h0
      omega
    have hQ'_notZ : MvPolynomial.C (⟨Q.derivative, 0⟩ : WeierstrassCoordRing ℂ A B) ∉ Z := by
      intro hmem
      have hlt : Q.derivative.natDegree < degQ := by
        change Q.derivative.natDegree < Nat.find hexQ
        rw [← hQ_deg]; exact Polynomial.natDegree_derivative_lt (by rw [hQ_deg]; exact hQ_pos.ne')
      exact Nat.find_min hexQ hlt ⟨Q.derivative, hQ'_ne, rfl, hmem⟩
    have hy_inZ : MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B) ∈ Z :=
      (‹Z.IsPrime›.mem_or_mem hdel).resolve_right hQ'_notZ
    -- Apply `deltaCoeff` again to `2 * yGen ∈ Z`: `delta (2 * yGen) = 2 * (3 x^2 + A) ∈ Z`!
    have hdy := hdelta_Z _ hy_inZ
    have hdy_eq : deltaCoeff (MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B) : R) =
        (MvPolynomial.C (WeierstrassCoordRing.ofBase A B 2) : R) *
          (MvPolynomial.C (3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A) : R) := by
      rw [deltaCoeff_C, ← map_mul]
      congr 1
      rw [show WeierstrassCoordRing.ofBase A B (2 : ℂ) = 2 from map_ofNat _ 2,
        two_mul, two_mul, WeierstrassCoordRing.delta_add, WeierstrassCoordRing.delta_yGen]
    rw [hdy_eq] at hdy
    have h2_notZ : MvPolynomial.C (WeierstrassCoordRing.ofBase A B (2 : ℂ)) ∉ Z := by
      intro hmem
      have h0 : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (2 : ℂ))) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem, map_zero]
      have : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (2 : ℂ))) = algebraMap ℂ K_Z 2 :=
        toK.commutes 2
      rw [this] at h0
      exact two_ne_zero ((algebraMap ℂ K_Z).injective (by rw [h0, map_zero]))
    have hdx_inZ : MvPolynomial.C (3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A) ∈ Z :=
      (‹Z.IsPrime›.mem_or_mem hdy).resolve_left h2_notZ
    rcases weierstrass_derivs_not_both_zero hΔ Z with hy_ne | hdx_ne
    · exact hy_ne (by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hy_inZ, map_zero])
    · exact hdx_ne (by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hdx_inZ, map_zero])
  · -- `d_min > 0`: pick a monomial `α ∈ z.support` with `α.sum (fun _ k => k) = d_min > 0`,
    -- find `i` with `α i > 0`; then `pderiv i z ≠ 0`, `pderiv i z ∈ Z`, and `totalDegree < d_min`!
    have hd_pos : 0 < z.totalDegree := by omega
    obtain ⟨α, hα_mem, hα_sum⟩ : ∃ α ∈ z.support, α.sum (fun _ k => k) = z.totalDegree := by
      unfold MvPolynomial.totalDegree
      have hne_s : z.support.Nonempty := MvPolynomial.support_nonempty.mpr hz_ne
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup z.support hne_s (fun s => s.sum fun _ k => k)
      exact ⟨α, hα, hmax.symm⟩
    have hex_i : ∃ i : Fin m, 0 < α i := by
      by_contra h; push Not at h
      have h0 : α.sum (fun _ k => k) = 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (h i)
      omega
    obtain ⟨i, hi_pos⟩ := hex_i
    have hpd_ne : MvPolynomial.pderiv i z ≠ 0 := by
      intro h0
      let α' : Fin m →₀ ℕ := α - Finsupp.single i 1
      have hc := congrArg (fun p => p.coeff α') h0
      rw [MvPolynomial.coeff_pderiv] at hc
      have hc0 : z.coeff (α' + Finsupp.single i 1) *
          ((α' i : WeierstrassCoordRing ℂ A B) + 1) = 0 := by
        simpa [MvPolynomial.coeff_zero] using hc
      have hadd : α' + Finsupp.single i 1 = α := by
        ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hj
        · subst hj; omega
        · omega
      have hnat_eq : ((α' i : WeierstrassCoordRing ℂ A B) + 1) = ((α i : ℕ) : WeierstrassCoordRing ℂ A B) := by
        have h1 : α' i + 1 = α i := by simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← Nat.cast_one, ← Nat.cast_add, h1]
      rw [hadd, hnat_eq] at hc0
      have hnat_ne : ((α i : ℕ) : WeierstrassCoordRing ℂ A B) ≠ 0 := by
        intro h
        have h1 : WeierstrassCoordRing.ofBase A B (α i : ℂ) = 0 := by
          rw [map_natCast]; exact h
        have hp : Polynomial.C (α i : ℂ) = 0 := congrArg WeierstrassCoordRing.p h1
        exact (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.C_eq_zero.mp hp)
      have hcz_ne : z.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_mem
      exact mul_ne_zero hcz_ne hnat_ne hc0
    have hpd_deg : (MvPolynomial.pderiv i z).totalDegree < d_min := by
      change (MvPolynomial.pderiv i z).totalDegree < Nat.find hex
      rw [← hz_deg]
      have hle : (MvPolynomial.pderiv i z).totalDegree ≤ z.totalDegree - 1 := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun β hβ => ?_
        have hne : (MvPolynomial.pderiv i z).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
        rw [MvPolynomial.coeff_pderiv] at hne
        have hsupp : β + Finsupp.single i 1 ∈ z.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
        have hsup := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hsupp
        have hsum_add : (β + Finsupp.single i 1).sum (fun _ k => k) = β.sum (fun _ k => k) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        omega
      omega
    exact Nat.find_min hex hpd_deg ⟨MvPolynomial.pderiv i z, hpderiv_Z z hzZ i, hpd_ne, rfl⟩

/-- Given `M_Z` spanning `rowspace((ringJacobian g).map toK)` over `K_Z` and a frame normal basis
`B_set` with `eB : Fin (k' + 1) ≃ B_set`, extract `g_sub : Fin (k' + 1) → R` in `Z` whose
frame-derivative matrix on `B_set` has nonzero determinant over `K_Z`. -/
lemma exists_g_sub_det_ne_zero {A B : ℂ} {m n_g k' : ℕ}
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg : Ideal.span (Set.range g) = Z)
    (M_Z : Matrix (Fin (k' + 1)) (Fin (m + 1)) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
    (hspan_M : Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (Set.range ((ringJacobian g).map
          ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
            (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)).toRingHom)))
    (B_set : Finset (Fin (m + 1))) (eB : Fin (k' + 1) ≃ B_set)
    (hB : IsFrameNormalBasis M_Z B_set) :
    let R := EllipticAffineRing ℂ A B m
    let K_Z := FractionRing (R ⧸ Z)
    let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
    ∃ g_sub : Fin (k' + 1) → R,
      (∀ r, g_sub r ∈ Z) ∧
      (Matrix.of fun r j : Fin (k' + 1) => toK (frameD (eB j).1 (g_sub r))).det ≠ 0 := by
  intro R K_Z toK
  let J_Z : Matrix (Fin n_g) (Fin (m + 1)) K_Z := (ringJacobian g).map toK.toRingHom
  have hrow_comb : ∀ r : Fin (k' + 1), ∃ c : Fin n_g → K_Z, M_Z r = ∑ t : Fin n_g, c t • J_Z t := by
    intro r
    have hmem : M_Z r ∈ Submodule.span K_Z (Set.range J_Z) := by
      rw [← hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun (R := K_Z) (v := (J_Z : Fin n_g → Fin (m + 1) → K_Z))] at hmem
    obtain ⟨c, hc⟩ := hmem; exact ⟨c, hc.symm⟩
  choose c hc using hrow_comb
  have hfrac : ∀ (r : Fin (k' + 1)) (t : Fin n_g), ∃ (num den : R),
      den ∉ Z ∧ toK den * c r t = toK num := by
    intro r t
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) (c r t)
    obtain ⟨num, hnum⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨den, hden⟩ := Ideal.Quotient.mk_surjective b.1
    refine ⟨num, den, ?_, ?_⟩
    · intro hmem
      have hb0 : b.1 = 0 := by rw [← hden]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      exact nonZeroDivisors.ne_zero b.2 hb0
    · rw [← hab]
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z den) * IsLocalization.mk' K_Z a b =
        algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z num)
      rw [hden, hnum, IsLocalization.mk'_spec']
  choose num den hden_notZ hden_eq using hfrac
  let s_row : Fin (k' + 1) → R := fun r => ∏ t : Fin n_g, den r t
  have hs_ne : ∀ r, toK (s_row r) ≠ 0 := by
    intro r h0
    have hmem : s_row r ∈ Z := (Ideal.Quotient.eq_zero_iff_mem).mp
      (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact h0))
    have hprod_ne : s_row r ∉ Z := by
      have hgen : ∀ s : Finset (Fin n_g), ∏ t ∈ s, den r t ∉ Z := by
        intro s
        induction s using Finset.induction with
        | empty => exact fun h => ‹Z.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Z (by simpa using h) isUnit_one)
        | insert t s ht ih =>
          rw [Finset.prod_insert ht]
          intro hmem'
          rcases ‹Z.IsPrime›.mem_or_mem hmem' with h1 | h2
          · exact hden_notZ r t h1
          · exact ih h2
      exact hgen Finset.univ
    exact hprod_ne hmem
  let num' : Fin (k' + 1) → Fin n_g → R := fun r t =>
    num r t * ∏ t' ∈ Finset.univ.erase t, den r t'
  let g_sub : Fin (k' + 1) → R := fun r => ∑ t : Fin n_g, num' r t * g t
  have hg_mem : ∀ t : Fin n_g, g t ∈ Z := fun t => by rw [← hg]; exact Ideal.subset_span ⟨t, rfl⟩
  have hgsub_mem : ∀ r, g_sub r ∈ Z := fun r =>
    Ideal.sum_mem Z fun t _ => Ideal.mul_mem_left Z _ (hg_mem t)
  have hframe_eq : ∀ (r : Fin (k' + 1)) (b : Fin (m + 1)),
      toK (frameD b (g_sub r)) = toK (s_row r) * evalFrame M_Z r b := by
    intro r b
    have hD_sum : frameD b (g_sub r) = ∑ t : Fin n_g, frameD b (num' r t * g t) := by
      simp only [g_sub]
      induction (Finset.univ : Finset (Fin n_g)) using Finset.induction with
      | empty => simp [frameD_zero]
      | insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, frameD_add, ih]
    rw [hD_sum, map_sum]
    have hterm : ∀ t : Fin n_g, toK (frameD b (num' r t * g t)) =
        toK (s_row r) * (c r t * evalFrame J_Z t b) := by
      intro t
      rw [frameD_mul, map_add, map_mul toK (num' r t), map_mul toK (g t)]
      have hgt0 : toK (g t) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (g t)) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (hg_mem t), map_zero]
      rw [hgt0, zero_mul, add_zero]
      have hnum'_eq : toK (num' r t) = toK (s_row r) * c r t := by
        have hs_split : s_row r = den r t * ∏ t' ∈ Finset.univ.erase t, den r t' := by
          simp only [s_row]
          rw [← Finset.mul_prod_erase Finset.univ (fun t' => den r t') (Finset.mem_univ t)]
        conv_rhs => rw [hs_split, map_mul]
        calc toK (num' r t) = toK (num r t) * toK (∏ t' ∈ Finset.univ.erase t, den r t') := by
              simp only [num', map_mul]
          _ = (toK (den r t) * c r t) * toK (∏ t' ∈ Finset.univ.erase t, den r t') := by rw [hden_eq r t]
          _ = toK (den r t) * toK (∏ t' ∈ Finset.univ.erase t, den r t') * c r t := by ring
      have hframe_J : toK (frameD b (g t)) = evalFrame J_Z t b := by
        refine Fin.cases ?_ (fun i => ?_) b
        · rw [evalFrame_zero, Fin.sum_univ_succ]
          change toK (deltaCoeff (g t) + ∑ i : Fin m, MvPolynomial.pderiv i (g t)) = _
          rw [map_add, map_sum]; rfl
        · rw [evalFrame_of_ne_zero J_Z t (Fin.succ_ne_zero i)]; rfl
      rw [hnum'_eq, hframe_J, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hM : ∀ j, M_Z r j = ∑ t : Fin n_g, c r t * J_Z t j := fun j => by
      have := congrFun (hc r) j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [evalFrame, hM, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨g_sub, hgsub_mem, ?_⟩
  let N_mat : Matrix (Fin (k' + 1)) (Fin (k' + 1)) K_Z :=
    Matrix.of fun r j => evalFrame M_Z r (eB j).1
  have hN_det : N_mat.det ≠ 0 := (isFrameNormalBasis_iff_det_ne_zero M_Z B_set hB.1 eB).mp hB
  have hmat_eq : Matrix.of (fun r j : Fin (k' + 1) => toK (frameD (eB j).1 (g_sub r))) =
      Matrix.diagonal (fun r => toK (s_row r)) * N_mat := by
    ext r j
    rw [Matrix.of_apply, Matrix.diagonal_mul, hframe_eq r (eB j).1]
    rfl
  rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => hs_ne r) hN_det

/-- If `R_base` is a `K_base`-algebra, `Z_base` is a prime ideal of `R_base`, and `R_base ⧸ Z_base`
embeds via a `K_base`-algebra map into a field `K_Z` algebraic over `K_base`, then `Z_base` is maximal. -/
lemma isMaximal_of_injective_into_algebraic_field {K_base K_Z R_base : Type*}
    [Field K_base] [Field K_Z] [CommRing R_base]
    [Algebra K_base K_Z] [Algebra K_base R_base]
    (halg : Algebra.IsAlgebraic K_base K_Z)
    (Z_base : Ideal R_base) [Z_base.IsPrime]
    (emb : (R_base ⧸ Z_base) →ₐ[K_base] K_Z) (hemb : Function.Injective emb) :
    Z_base.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  haveI : IsDomain (R_base ⧸ Z_base) := Ideal.Quotient.isDomain Z_base
  refine ⟨⟨1, 0, one_ne_zero⟩, mul_comm, fun {x} hx => ?_⟩
  have hex : ∃ n : ℕ, ∃ q : Polynomial K_base,
      q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.aeval x q = 0 := by
    obtain ⟨p, hp_ne, hp_eval⟩ := halg.isAlgebraic (emb x)
    refine ⟨p.natDegree, p, hp_ne, rfl, hemb ?_⟩
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hp_eval
  let n_min := Nat.find hex
  obtain ⟨q, hq_ne, hq_deg, hq_eval⟩ := Nat.find_spec hex
  have hq0_ne : q.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q₁, hq_eq⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq₁_ne : q₁ ≠ 0 := fun h => hq_ne (by rw [hq_eq, h, mul_zero])
    have hq₁_deg : q₁.natDegree < n_min := by
      change q₁.natDegree < Nat.find hex
      rw [← hq_deg, hq_eq, Polynomial.natDegree_X_mul hq₁_ne]; omega
    have hq₁_eval : Polynomial.aeval x q₁ = 0 := by
      rw [hq_eq, map_mul, Polynomial.aeval_X] at hq_eval
      exact (mul_eq_zero.mp hq_eval).resolve_left hx
    exact Nat.find_min hex hq₁_deg ⟨q₁, hq₁_ne, rfl, hq₁_eval⟩
  let q₁ := Polynomial.divX q
  have hq_split : q = Polynomial.C (q.coeff 0) + Polynomial.X * q₁ := by
    simpa [q₁, add_comm] using (Polynomial.X_mul_divX_add q).symm
  have h0_split : algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0) + x * Polynomial.aeval x q₁ = 0 := by
    have := hq_eval
    rw [hq_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
    exact this
  refine ⟨-(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ * Polynomial.aeval x q₁), ?_⟩
  have hinv : algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ *
      algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hq0_ne, map_one]
  have hmul : x * Polynomial.aeval x q₁ = -(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)) :=
    eq_neg_of_add_eq_zero_right h0_split
  calc x * -(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ * Polynomial.aeval x q₁)
      = -(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ * (x * Polynomial.aeval x q₁)) := by ring
    _ = -(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ *
          -(algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0))) := by rw [hmul]
    _ = algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0)⁻¹ *
          algebraMap K_base (R_base ⧸ Z_base) (q.coeff 0) := by ring
    _ = 1 := hinv

/-- Localization ring isomorphism induced by a ring equivalence `e : R₁ ≃+* R₂` mapping `P₁` to `P₂`. -/
def locEquiv_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (P₁ : Ideal R₁) [P₁.IsPrime] (P₂ : Ideal R₂) [P₂.IsPrime]
    (hP : P₂.comap e.toRingHom = P₁) :
    Localization.AtPrime P₁ ≃+* Localization.AtPrime P₂ := by
  have hP_symm : P₁.comap e.symm.toRingHom = P₂ := by
    ext x; simp only [Ideal.mem_comap]
    rw [← hP, Ideal.mem_comap]; simp
  let fwd : Localization.AtPrime P₁ →+* Localization.AtPrime P₂ :=
    IsLocalization.map (M := P₁.primeCompl) (T := P₂.primeCompl) (Localization.AtPrime P₂) e.toRingHom
      (fun x hx => fun h => hx (by rw [← hP]; exact h))
  let bwd : Localization.AtPrime P₂ →+* Localization.AtPrime P₁ :=
    IsLocalization.map (M := P₂.primeCompl) (T := P₁.primeCompl) (Localization.AtPrime P₁) e.symm.toRingHom
      (fun x hx => fun h => hx (by rw [← hP_symm]; exact h))
  exact ringEquivOfHomInv fwd bwd
    (IsLocalization.ringHom_ext P₁.primeCompl (RingHom.ext fun x => by simp [fwd, bwd, IsLocalization.map_eq]))
    (IsLocalization.ringHom_ext P₂.primeCompl (RingHom.ext fun x => by simp [fwd, bwd, IsLocalization.map_eq]))

lemma locEquiv_of_ringEquiv_algebraMap {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (P₁ : Ideal R₁) [P₁.IsPrime] (P₂ : Ideal R₂) [P₂.IsPrime]
    (hP : P₂.comap e.toRingHom = P₁) (f : R₁) :
    (locEquiv_of_ringEquiv e P₁ P₂ hP) (algebraMap R₁ (Localization.AtPrime P₁) f) =
      algebraMap R₂ (Localization.AtPrime P₂) (e f) := by
  simp only [locEquiv_of_ringEquiv, ringEquivOfHomInv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact IsLocalization.map_eq _ f

/-- **Core Weighted-Bézout Step over `K_Z` for `MvPolynomial (Fin k) K_Z` (`unweighted_bezout_weighted_step_case1`):**
Given `I_KZ` generated by `G_KZ` with weighted degree `≤ L_deg` (w.r.t. `w_piv > 0`),
`originIdeal K_Z k ∈ I_KZ.minimalPrimes`, and a lower bound
`(strictWeightedSimplex vB hvB (n * M₀)).card ≤ Module.length A₀ (A₀ ⧸ I_loc ^ n)` for all `n ≥ 1`,
concludes `∏ r, w_piv r ≤ (L_deg / M₀)^k * ∏ j, vB j`. -/
lemma weighted_bezout_limit_from_origin {K : Type*} [Field K] [Infinite K] {k' : ℕ}
    (w_piv vB : Fin (k' + 1) → ℝ) (hw : ∀ r, 0 < w_piv r) (hv : ∀ j, 0 < vB j)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    (I_orig : Ideal (MvPolynomial (Fin (k' + 1)) K))
    (G_orig : Set (MvPolynomial (Fin (k' + 1)) K))
    (hI_span : I_orig = Ideal.span G_orig)
    (hG_wdeg : ∀ f ∈ G_orig, ∀ α ∈ f.support, ∑ r : Fin (k' + 1), w_piv r * (α r : ℝ) ≤ L_deg)
    (hmin : originIdeal K (k' + 1) ∈ I_orig.minimalPrimes)
    (hlow : ∀ n : ℕ, 1 ≤ n →
      let A₀ := Localization.AtPrime (originIdeal K (k' + 1))
      ((strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ∞) ≤
        Module.length A₀ (A₀ ⧸ (I_orig.map (algebraMap _ A₀)) ^ n)) :
    ∏ r : Fin (k' + 1), w_piv r ≤ (L_deg / M₀) ^ (k' + 1) * ∏ j : Fin (k' + 1), vB j := by
  let k := k' + 1
  let R := MvPolynomial (Fin k) K
  let A₀ := Localization.AtPrime (originIdeal K k)
  let I_loc : Ideal A₀ := I_orig.map (algebraMap R A₀)
  have hD_step : ∀ D : ℕ, 1 ≤ D → (∀ r : Fin k, 1 ≤ Nat.floor ((D : ℝ) * (w_piv r / L_deg))) →
      (∏ r : Fin k, ((Nat.floor ((D : ℝ) * (w_piv r / L_deg)) : ℝ) / (D : ℝ))) *
        (M₀ ^ k / ∏ j : Fin k, vB j) ≤ ((Nat.ceil ((D : ℝ) * (1 : ℝ)) : ℝ) / (D : ℝ)) ^ k := by
    intro D hD_pos_nat hD_ge
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    let e : Fin k → ℕ := fun r => Nat.floor ((D : ℝ) * (w_piv r / L_deg))
    let ψR := powerSubstAlgHom (K := K) e
    let ψ := powerSubstLoc (K := K) e hD_ge
    have hG_deg : ∀ g ∈ ψR.toRingHom '' G_orig, g.totalDegree ≤ D := by
      rintro _ ⟨f, hf, rfl⟩
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun β hβ => ?_
      -- Expand `ψR f = ∑ α ∈ f.support, monomial (α * e) (f.coeff α)`!
      have hsum : ψR f = ∑ α ∈ f.support,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => α r * e r) (f.coeff α) := by
        conv_lhs => rw [f.as_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        have hrhs : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => α r * e r) (f.coeff α) =
            MvPolynomial.C (f.coeff α) * ∏ r : Fin k, (MvPolynomial.X r : R) ^ (α r * e r) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; congr 1
        rw [hrhs]
        have hC : ψR (MvPolynomial.C (f.coeff α)) = MvPolynomial.C (f.coeff α) := MvPolynomial.aeval_C _ _
        rw [hC]; congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [map_pow]
        change (MvPolynomial.aeval (fun a => (MvPolynomial.X a : R) ^ (e a)) (MvPolynomial.X r)) ^ (α r) = _
        rw [MvPolynomial.aeval_X, ← pow_mul, mul_comm]
      have hne : (ψR f).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      rw [hsum, MvPolynomial.coeff_sum] at hne
      obtain ⟨α, hα, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.coeff_monomial] at hα_ne
      have hβ_eq : (Finsupp.equivFunOnFinite.symm fun r => α r * e r) = β := by
        by_contra hne_eq; exact hα_ne (if_neg hne_eq)
      rw [← hβ_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hle_real : ((∑ r : Fin k, α r * e r : ℕ) : ℝ) ≤ (D : ℝ) := by
        push_cast
        calc ∑ r : Fin k, (α r : ℝ) * (e r : ℝ)
            ≤ ∑ r : Fin k, (α r : ℝ) * ((D : ℝ) * (w_piv r / L_deg)) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                (Nat.floor_le (mul_nonneg hD_pos.le (div_nonneg (hw r).le hL.le))) (Nat.cast_nonneg _)
          _ = ((D : ℝ) / L_deg) * ∑ r : Fin k, w_piv r * (α r : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ ((D : ℝ) / L_deg) * L_deg :=
              mul_le_mul_of_nonneg_left (hG_wdeg f hf α hα) (by positivity)
          _ = (D : ℝ) := div_mul_cancel₀ _ hL.ne'
      exact_mod_cast hle_real
    have hmin_ψ : originIdeal K k ∈ (I_orig.map ψR.toRingHom).minimalPrimes :=
      minimalPrimes_origin_powerSubst e hD_ge hmin
    have hI_ψ_span : I_orig.map ψR.toRingHom = Ideal.span (ψR.toRingHom '' G_orig) := by
      rw [hI_span, Ideal.map_span]
    have hbound_n : ∀ n : ℕ, 1 ≤ n →
        ((∏ r : Fin k, (e r : ℝ)) * (M₀ ^ k / ∏ j : Fin k, vB j)) *
          ((n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D : ℝ) ^ k := by
      intro n hn
      have h1 := hlow n hn
      have h2 := powerSubst_length_mul_le (K := K) e hD_ge (I_loc ^ n)
      have hmap_pow : (I_loc ^ n).map ψ = ((I_orig.map ψR.toRingHom).map (algebraMap R A₀)) ^ n := by
        rw [Ideal.map_pow]
        congr 1
        simp only [I_loc]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : ψ.comp (algebraMap R A₀) = (algebraMap R A₀).comp ψR.toRingHom :=
          RingHom.ext fun f => powerSubstLoc_algebraMap e hD_ge f
        rw [hcomp]
      rw [hmap_pow] at h2
      have h3 := unweighted_bezout_multiplicity_le (K := K) (k := k) (by omega) D hD_pos_nat
        (I_orig.map ψR.toRingHom) (ψR.toRingHom '' G_orig) hI_ψ_span hG_deg hmin_ψ n
      have hnat_enat : (((∏ r : Fin k, e r) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ) : ℕ∞) ≤
          ((Nat.choose (n + k - 1) k * D ^ k : ℕ) : ℕ∞) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left h1 bot_le).trans (h2.trans h3)
      have hnat : (∏ r : Fin k, e r) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card ≤
          Nat.choose (n + k - 1) k * D ^ k := by exact_mod_cast hnat_enat
      have hreal : (∏ r : Fin k, (e r : ℝ)) * ((strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℝ) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D : ℝ) ^ k := by
        have : (((∏ r : Fin k, e r) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ) : ℝ) ≤
            ((Nat.choose (n + k - 1) k * D ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using this
      have hsimp := strictWeightedSimplex_card_ge k' vB hv (mul_nonneg (Nat.cast_nonneg n) hM₀.le)
      have hprod_nn : 0 ≤ ∏ r : Fin k, (e r : ℝ) := Finset.prod_nonneg fun r _ => Nat.cast_nonneg _
      have hmul_simp : (∏ r : Fin k, (e r : ℝ)) *
          (((n : ℝ) * M₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) * ∏ j : Fin k, vB j)) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left hsimp hprod_nn).trans hreal
      refine le_trans (le_of_eq ?_) hmul_simp
      rw [mul_pow]; ring
    have hlim_n := asymp_choose_limit (k := k) (by omega) (by positivity) hbound_n
    -- Divide both sides by `D^k`!
    have hprod_div : ∏ r : Fin k, ((e r : ℝ) / (D : ℝ)) = (∏ r : Fin k, (e r : ℝ)) / (D : ℝ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hceil1 : ((Nat.ceil ((D : ℝ) * (1 : ℝ)) : ℝ) / (D : ℝ)) = 1 := by
      rw [mul_one, Nat.ceil_natCast, div_self hD_pos.ne']
    rw [hprod_div, hceil1, one_pow, div_mul_eq_mul_div, div_le_one (pow_pos hD_pos k)]
    exact hlim_n
  have hlim_D := asymp_floor_ceil_limit (k := k) (fun r => w_piv r / L_deg)
    (fun r => div_pos (hw r) hL) (div_nonneg (pow_nonneg hM₀.le k) (Finset.prod_nonneg fun j _ => (hv j).le)) zero_lt_one hD_step
  rw [one_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlim_D
  have hprodV_pos : 0 < ∏ j : Fin k, vB j := Finset.prod_pos fun j _ => hv j
  have hL_pow_pos : 0 < L_deg ^ k := pow_pos hL k
  have hM_pow_pos : 0 < M₀ ^ k := pow_pos hM₀ k
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hM_pow_pos]
  rw [div_mul_div_comm, div_le_one (mul_pos hL_pow_pos hprodV_pos)] at hlim_D
  linarith

set_option maxHeartbeats 800000 in
/-- **Section 5b — Case 1 (`0 ∉ pivSet`) of `transverse_weight_product_bound_over_KZ`:** -/
theorem transverse_weight_product_bound_case1 {A B : ℂ} {m n_g k' : ℕ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 < vFull a)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    {I : Ideal (EllipticAffineRing ℂ A B m)} {G_I : Set (EllipticAffineRing ℂ A B m)}
    (hI_span : I = Ideal.span G_I)
    (hG_pol : ∀ f ∈ G_I, InPolarSectionSpace w₀ w L_deg f)
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (hZ_min : Z ∈ I.minimalPrimes)
    (hI_van : ∀ f ∈ I, ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β f ∈ Z)
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg_span : Ideal.span (Set.range g) = Z)
    (M_Z : Matrix (Fin (k' + 1)) (Fin (m + 1)) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
    (piv : Fin (k' + 1) → Fin (m + 1))
    (hRREF : IsDescRREF M_Z piv)
    (hspan_M : Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (Set.range ((ringJacobian g).map
          ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
            (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)).toRingHom)))
    (h0_not_piv : (0 : Fin (m + 1)) ∉ Finset.univ.image piv)
    (B_set : Finset (Fin (m + 1))) (hB : IsFrameNormalBasis M_Z B_set) :
    ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
      (L_deg / M₀) ^ (k' + 1) * ∏ b ∈ B_set, vFull b := by
  let R := EllipticAffineRing ℂ A B m
  let W := WeierstrassCoordRing ℂ A B
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  haveI : Infinite K_Z := Infinite.of_injective (algebraMap ℂ K_Z) (RingHom.injective _)
  let k := k' + 1
  let pivSet : Finset (Fin (m + 1)) := Finset.univ.image piv
  have hpiv_ne0 : ∀ r : Fin k, piv r ≠ 0 := fun r h =>
    h0_not_piv (h ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  let piv_aff : Fin k → Fin m := fun r => (piv r).pred (hpiv_ne0 r)
  have hpiv_aff_succ : ∀ r : Fin k, (piv_aff r).succ = piv r := fun r => Fin.succ_pred (piv r) (hpiv_ne0 r)
  let Q_aff : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.succ ∉ pivSet)
  let S_base := MvPolynomial Q_aff W
  let toSplit : R →ₐ[W] MvPolynomial (Fin k) S_base :=
    MvPolynomial.aeval fun i : Fin m =>
      if h : i.succ ∈ pivSet then
        MvPolynomial.X (Classical.choose (Finset.mem_image.mp h))
      else
        MvPolynomial.C (MvPolynomial.X ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
  let fromS : S_base →ₐ[W] R := MvPolynomial.rename Subtype.val
  let fromSplit : MvPolynomial (Fin k) S_base →+* R :=
    MvPolynomial.eval₂Hom fromS.toRingHom (fun r : Fin k => MvPolynomial.X (piv_aff r))
  have htoSplit_piv : ∀ r : Fin k, toSplit (MvPolynomial.X (piv_aff r)) = MvPolynomial.X r := by
    intro r
    have hmem : (piv_aff r).succ ∈ pivSet := by
      rw [hpiv_aff_succ]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    dsimp only [toSplit]
    rw [MvPolynomial.aeval_X, dite_eq_left hmem]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
    rw [hRREF.piv_injective (hspec.2.trans (hpiv_aff_succ r))]
  have htoSplit_nonpiv : ∀ q : Q_aff, toSplit (MvPolynomial.X q.1) = MvPolynomial.C (MvPolynomial.X q) := by
    intro q
    have hnot : q.1.succ ∉ pivSet := (Finset.mem_filter.mp q.2).2
    dsimp only [toSplit]
    rw [MvPolynomial.aeval_X, dite_eq_right hnot]
  have hfromSplit_toSplit : ∀ f : R, fromSplit (toSplit f) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u =>
      have hC : toSplit (MvPolynomial.C u) = MvPolynomial.C (MvPolynomial.C u) := toSplit.commutes u
      rw [hC, show fromSplit (MvPolynomial.C (MvPolynomial.C u)) = fromS (MvPolynomial.C u) from MvPolynomial.eval₂Hom_C _ _ _,
        show fromS (MvPolynomial.C u) = MvPolynomial.C u from MvPolynomial.rename_C _ _]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      by_cases h : i.succ ∈ pivSet
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        have hi : i = piv_aff r := Fin.succ_injective _ (by rw [hpiv_aff_succ, hr])
        rw [hi, htoSplit_piv, show fromSplit (MvPolynomial.X r) = MvPolynomial.X (piv_aff r) from MvPolynomial.eval₂Hom_X' _ _ _]
      · let q : Q_aff := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        change f * fromSplit (toSplit (MvPolynomial.X q.1)) = f * MvPolynomial.X q.1
        rw [htoSplit_nonpiv q,
          show fromSplit (MvPolynomial.C (MvPolynomial.X q)) = fromS (MvPolynomial.X q) from MvPolynomial.eval₂Hom_C _ _ _,
          show fromS (MvPolynomial.X q) = MvPolynomial.X q.1 from MvPolynomial.rename_X _ _]
  have htoSplit_fromSplit : ∀ p : MvPolynomial (Fin k) S_base, toSplit (fromSplit p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C s =>
      rw [MvPolynomial.eval₂Hom_C]
      induction s using MvPolynomial.induction_on with
      | C u =>
        have h1 : fromS.toRingHom (MvPolynomial.C u) = MvPolynomial.C u := MvPolynomial.rename_C _ _
        rw [h1]; exact toSplit.commutes u
      | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, ← MvPolynomial.C_add]
      | mul_X s q hs =>
        have hXq : fromS.toRingHom (MvPolynomial.X q) = MvPolynomial.X q.1 := MvPolynomial.rename_X _ _
        rw [map_mul, map_mul, hs, hXq, htoSplit_nonpiv q, ← MvPolynomial.C_mul]
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X p r hp =>
      rw [map_mul, map_mul, hp]
      have hXr : fromSplit (MvPolynomial.X r) = MvPolynomial.X (piv_aff r) := MvPolynomial.eval₂Hom_X' _ _ _
      rw [hXr, htoSplit_piv r]
  let splitEquiv : R ≃+* MvPolynomial (Fin k) S_base :=
    ringEquivOfHomInv toSplit.toRingHom fromSplit
      (RingHom.ext hfromSplit_toSplit) (RingHom.ext htoSplit_fromSplit)
  let Z_S : Ideal (MvPolynomial (Fin k) S_base) := Z.map splitEquiv.toRingHom
  let I_S : Ideal (MvPolynomial (Fin k) S_base) := I.map splitEquiv.toRingHom
  have hZ_S_comap : Z_S.comap splitEquiv.toRingHom = Z := by
    ext x; simp only [Z_S, Ideal.mem_comap]
    constructor
    · intro hx
      have := Ideal.mem_map_of_mem splitEquiv.symm.toRingHom hx
      rw [Ideal.map_map] at this
      have hc : splitEquiv.symm.toRingHom.comp splitEquiv.toRingHom = RingHom.id R := RingHom.ext fun y => splitEquiv.symm_apply_apply y
      rw [hc, Ideal.map_id] at this; simpa using this
    · exact fun hx => Ideal.mem_map_of_mem _ hx
  have hZ_S_eq_comap : Z_S = Z.comap splitEquiv.symm.toRingHom := by
    ext p; simp only [Z_S, Ideal.mem_comap]
    constructor
    · intro hp
      have := Ideal.mem_map_of_mem splitEquiv.symm.toRingHom hp
      rw [Ideal.map_map] at this
      have hc : splitEquiv.symm.toRingHom.comp splitEquiv.toRingHom = RingHom.id R := RingHom.ext fun y => splitEquiv.symm_apply_apply y
      rw [hc, Ideal.map_id] at this; exact this
    · intro hp
      have := Ideal.mem_map_of_mem splitEquiv.toRingHom hp
      simpa using this
  haveI : Z_S.IsPrime := by rw [hZ_S_eq_comap]; exact Ideal.IsPrime.comap _
  have hZ_S_min : Z_S ∈ I_S.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.map_mono hZ_min.1.2⟩, ?_⟩
    intro P ⟨hP_prime, hIS_le_P⟩ hP_le_ZS
    haveI := hP_prime
    have hP_comap_le : P.comap splitEquiv.toRingHom ≤ Z := by
      rw [← hZ_S_comap]; exact Ideal.comap_mono hP_le_ZS
    have hI_le_comap : I ≤ P.comap splitEquiv.toRingHom := Ideal.map_le_iff_le_comap.mp hIS_le_P
    have hZ_le_comap := hZ_min.2 ⟨Ideal.IsPrime.comap _, hI_le_comap⟩ hP_comap_le
    exact Ideal.map_le_iff_le_comap.mpr hZ_le_comap
  have hfrom_memZ : ∀ t : S_base, t ∈ Z_S.comap MvPolynomial.C ↔ fromS t ∈ Z := by
    intro t; simp only [Ideal.mem_comap, hZ_S_eq_comap]
    have h1 : splitEquiv.symm.toRingHom (MvPolynomial.C t) = fromS t :=
      MvPolynomial.eval₂Hom_C fromS.toRingHom (fun r : Fin k => (MvPolynomial.X (piv_aff r) : R)) t
    rw [h1]
  -- Step 1: `Z_S ∩ S_base = ⊥`
  have hZ_S_base : Z_S.comap MvPolynomial.C = ⊥ := by
    rw [eq_bot_iff]; intro s hs; rw [Ideal.mem_bot]; by_contra hs_ne
    have hex : ∃ d : ℕ, ∃ s₀ : S_base, s₀ ∈ Z_S.comap MvPolynomial.C ∧ s₀ ≠ 0 ∧ s₀.totalDegree = d :=
      ⟨s.totalDegree, s, hs, hs_ne, rfl⟩
    let d_min := Nat.find hex
    obtain ⟨s₀, hs₀_mem, hs₀_ne, hs₀_deg⟩ := Nat.find_spec hex
    have hex_D : ∀ j : Fin (m + 1), j ∉ pivSet →
        ∃ D : Derivation ℂ K_Z K_Z, ∃ v : Fin (m + 1) → K_Z,
          (∀ j' ∉ pivSet, v j' = if j' = j then 1 else 0) ∧
          (∀ f : R, D (toK f) = v 0 * toK (deltaCoeff f) + ∑ i : Fin m, v i.succ * toK (MvPolynomial.pderiv i f)) := by
      intro j hj
      obtain ⟨v, hv_orth, hv_free⟩ := exists_orth_free_col hRREF j hj
      have horth_J : ∀ r : Fin n_g, ∑ a : Fin (m + 1), toK (ringJacobian g r a) * v a = 0 := by
        intro r
        have hmem : ((ringJacobian g).map toK.toRingHom) r ∈ Submodule.span K_Z (Set.range M_Z) := by
          rw [hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun (R := K_Z) (v := (M_Z : Fin k → Fin (m + 1) → K_Z))] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hrow : ∀ a, toK (ringJacobian g r a) = ∑ t : Fin k, c t * M_Z t a := by
          intro a; have := congrFun hc a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at this
          exact this.symm
        have hstep1 : ∑ a : Fin (m + 1), toK (ringJacobian g r a) * v a =
            ∑ a : Fin (m + 1), ∑ t : Fin k, c t * (M_Z t a * v a) :=
          Finset.sum_congr rfl fun a _ => by rw [hrow a, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
        rw [hstep1, Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ => by rw [← Finset.mul_sum, hv_orth t, mul_zero]
      obtain ⟨D, hD⟩ := exists_deriv_KZ_of_orth Z g hg_span v horth_J
      exact ⟨D, v, hv_free, hD⟩
    by_cases hd0 : d_min = 0
    · have hs₀0 : s₀.totalDegree = 0 := hs₀_deg.trans hd0
      let u := s₀.coeff 0
      have hs₀_eq : s₀ = MvPolynomial.C u := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hs₀0
      have hu_ne : u ≠ 0 := fun h => hs₀_ne (by rw [hs₀_eq, h, map_zero])
      have hCu_Z : MvPolynomial.C u ∈ Z := by
        have h1 := (hfrom_memZ s₀).mp hs₀_mem; rw [hs₀_eq] at h1
        rwa [show fromS (MvPolynomial.C u) = MvPolynomial.C u from MvPolynomial.rename_C _ _] at h1
      obtain ⟨D₀, v₀, hv₀_free, hD₀⟩ := hex_D 0 h0_not_piv
      have hv₀_0 : v₀ 0 = 1 := by simpa using hv₀_free 0 h0_not_piv
      have hD₀_W : ∀ w_el : W, D₀ (toK (MvPolynomial.C w_el)) = toK (MvPolynomial.C (WeierstrassCoordRing.delta w_el)) := by
        intro w_el; rw [hD₀, hv₀_0, one_mul, deltaCoeff_C]; simp
      let u_conj : W := ⟨u.p, -u.q⟩
      let P_x : Polynomial ℂ := u.p ^ 2 - weierstrassCubic A B * u.q ^ 2
      have hnorm : u * u_conj = ⟨P_x, 0⟩ := by
        apply WeierstrassCoordRing.ext
        · change u.p * u.p + weierstrassCubic A B * u.q * (-u.q) = u.p ^ 2 - weierstrassCubic A B * u.q ^ 2; ring
        · change u.p * (-u.q) + u.q * u.p = 0; ring
      have hPx_ne : P_x ≠ 0 := by
        intro h0
        have hmul0 : u * u_conj = 0 := by rw [hnorm, h0]; apply WeierstrassCoordRing.ext <;> rfl
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact hu_ne h1
        · apply hu_ne; apply WeierstrassCoordRing.ext
          · exact (congrArg WeierstrassCoordRing.p h2 : u.p = 0)
          · exact neg_eq_zero.mp (congrArg WeierstrassCoordRing.q h2)
      have hexQ : ∃ deg : ℕ, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree = deg ∧
          MvPolynomial.C (⟨Q, 0⟩ : W) ∈ Z := by
        refine ⟨P_x.natDegree, P_x, hPx_ne, rfl, ?_⟩
        rw [← hnorm, map_mul]; exact Ideal.mul_mem_right _ Z hCu_Z
      let degQ := Nat.find hexQ
      obtain ⟨Q, hQ_ne, hQ_deg, hQ_mem⟩ := Nat.find_spec hexQ
      have hQ_pos : 0 < degQ := by
        by_contra h0
        have hd : Q.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd
        have hc_ne : c ≠ 0 := fun h => hQ_ne (by rw [← hc, h, map_zero])
        have h0K : toK (MvPolynomial.C (⟨Q, 0⟩ : W)) = 0 := by
          change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hQ_mem, map_zero]
        have hQ_ofBase : (⟨Q, 0⟩ : W) = WeierstrassCoordRing.ofBase A B c := by
          apply WeierstrassCoordRing.ext <;> simp [← hc, WeierstrassCoordRing.ofBase]
        rw [hQ_ofBase] at h0K
        have hcomm : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = algebraMap ℂ K_Z c := toK.commutes c
        rw [hcomm] at h0K
        exact hc_ne ((algebraMap ℂ K_Z).injective (by rw [h0K, map_zero]))
      have hdel0 : toK (MvPolynomial.C (WeierstrassCoordRing.delta (⟨Q, 0⟩ : W))) = 0 := by
        rw [← hD₀_W]
        have h0K : toK (MvPolynomial.C (⟨Q, 0⟩ : W)) = 0 := by
          change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hQ_mem, map_zero]
        rw [h0K, map_zero]
      have hdel_mem : MvPolynomial.C (WeierstrassCoordRing.delta (⟨Q, 0⟩ : W)) ∈ Z :=
        (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact hdel0))
      have hdel_eq : (MvPolynomial.C (WeierstrassCoordRing.delta (⟨Q, 0⟩ : W)) : R) =
          (MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B) : R) * (MvPolynomial.C (⟨Q.derivative, 0⟩ : W) : R) := by
        rw [← map_mul]; congr 1; rw [two_mul]; apply WeierstrassCoordRing.ext
        · simp [WeierstrassCoordRing.yGen, WeierstrassCoordRing.delta_p]
        · change 2 * Q.derivative = (0 + 0) * 0 + (1 + 1) * Q.derivative; ring
      rw [hdel_eq] at hdel_mem
      have hQ'_ne : Q.derivative ≠ 0 := fun h0 => by
        have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h0; omega
      have hQ'_notZ : MvPolynomial.C (⟨Q.derivative, 0⟩ : W) ∉ Z := fun hmem =>
        Nat.find_min hexQ (by change Q.derivative.natDegree < Nat.find hexQ; rw [← hQ_deg]; exact Polynomial.natDegree_derivative_lt (by rw [hQ_deg]; exact hQ_pos.ne'))
          ⟨Q.derivative, hQ'_ne, rfl, hmem⟩
      have hy_inZ : MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B) ∈ Z :=
        (‹Z.IsPrime›.mem_or_mem hdel_mem).resolve_right hQ'_notZ
      have hdy0 : toK (MvPolynomial.C (WeierstrassCoordRing.delta (2 * WeierstrassCoordRing.yGen A B))) = 0 := by
        rw [← hD₀_W]
        have h0K : toK (MvPolynomial.C (2 * WeierstrassCoordRing.yGen A B)) = 0 := by
          change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hy_inZ, map_zero]
        rw [h0K, map_zero]
      have hdy_eq : WeierstrassCoordRing.delta (2 * WeierstrassCoordRing.yGen A B) =
          WeierstrassCoordRing.ofBase A B 2 * (3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A) := by
        rw [show WeierstrassCoordRing.ofBase A B (2 : ℂ) = 2 from map_ofNat _ 2,
          two_mul, two_mul, WeierstrassCoordRing.delta_add, WeierstrassCoordRing.delta_yGen]
      rw [hdy_eq, map_mul, map_mul, show toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (2 : ℂ))) = algebraMap ℂ K_Z 2 from toK.commutes 2] at hdy0
      have hdx0 : toK (MvPolynomial.C (3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A)) = 0 :=
        (mul_eq_zero.mp hdy0).resolve_left (by simp)
      rcases weierstrass_derivs_not_both_zero hΔ Z with hy_ne | hdx_ne
      · exact hy_ne (by
          change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hy_inZ, map_zero])
      · exact hdx_ne hdx0
    · have hd_pos : 0 < s₀.totalDegree := by omega
      obtain ⟨α, hα_mem, hα_sum⟩ : ∃ α ∈ s₀.support, α.sum (fun _ c => c) = s₀.totalDegree := by
        unfold MvPolynomial.totalDegree
        obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup s₀.support (MvPolynomial.support_nonempty.mpr hs₀_ne) (fun s => s.sum fun _ c => c)
        exact ⟨α, hα, hmax.symm⟩
      have hex_q : ∃ q : Q_aff, 0 < α q := by
        by_contra h; push Not at h
        have h0 : α.sum (fun _ c => c) = 0 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_eq_zero fun q _ => Nat.le_zero.mp (h q)
        omega
      obtain ⟨q, hq_pos⟩ := hex_q
      have hq_not_piv : q.1.succ ∉ pivSet := (Finset.mem_filter.mp q.2).2
      obtain ⟨Dq, vq, hvq_free, hDq⟩ := hex_D q.1.succ hq_not_piv
      have hDq_fromS : ∀ t : S_base, Dq (toK (fromS t)) = toK (fromS (MvPolynomial.pderiv q t)) := by
        intro t
        have hv0 : vq 0 = 0 := by
          have := hvq_free 0 h0_not_piv
          have hne : (0 : Fin (m + 1)) ≠ q.1.succ := (Fin.succ_ne_zero q.1).symm
          simpa [hne] using this
        have hpderiv_fromS : ∀ i : Fin m, MvPolynomial.pderiv i (fromS t) =
            if h : i ∈ Q_aff then fromS (MvPolynomial.pderiv ⟨i, h⟩ t) else 0 := by
          intro i
          induction t using MvPolynomial.induction_on with
          | C u =>
            have h1 : fromS (MvPolynomial.C u) = MvPolynomial.C u := MvPolynomial.rename_C _ _
            rw [h1, MvPolynomial.pderiv_C]; split_ifs <;> simp
          | add t₁ t₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
            split_ifs with h
            · rw [map_add, map_add]
            · rw [add_zero]
          | mul_X t q' ht =>
            have hXq' : fromS (MvPolynomial.X q') = MvPolynomial.X q'.1 := MvPolynomial.rename_X _ _
            rw [map_mul, hXq', MvPolynomial.pderiv_mul, ht, MvPolynomial.pderiv_X]
            split_ifs with h1
            · by_cases h2 : i = q'.1
              · have hqeq : q' = ⟨i, h1⟩ := Subtype.ext h2.symm
                subst hqeq; rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hXq']
                simp
              · have hqne : q' ≠ ⟨i, h1⟩ := fun h => h2 (congrArg Subtype.val h).symm
                rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hXq']
                simp [hqne, Ne.symm h2, Ne.symm hqne]
            · have h2 : i ≠ q'.1 := fun h => h1 (h ▸ q'.2)
              simp [Ne.symm h2]
        have hDq_f := hDq (fromS t)
        rw [hv0, zero_mul, zero_add] at hDq_f; rw [hDq_f]
        rw [Finset.sum_eq_single q.1]
        · have hvq1 : vq q.1.succ = 1 := by simpa using hvq_free q.1.succ hq_not_piv
          rw [hvq1, one_mul, hpderiv_fromS q.1, dite_eq_left q.2]
        · intro i _ hiq
          by_cases hiQ : i ∈ Q_aff
          · have hi_not : i.succ ∉ pivSet := (Finset.mem_filter.mp hiQ).2
            have hvi0 : vq i.succ = 0 := by
              have := hvq_free i.succ hi_not
              have hne : i.succ ≠ q.1.succ := fun h => hiq (Fin.succ_injective _ h)
              simpa [hne] using this
            rw [hvi0, zero_mul]
          · rw [hpderiv_fromS i, dite_eq_right hiQ, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q.1) h
      have hpds₀_mem : MvPolynomial.pderiv q s₀ ∈ Z_S.comap MvPolynomial.C := by
        rw [hfrom_memZ]
        have h0 : toK (fromS (MvPolynomial.pderiv q s₀)) = 0 := by
          rw [← hDq_fromS]
          have h0K : toK (fromS s₀) = 0 := by
            change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
            rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ((hfrom_memZ s₀).mp hs₀_mem), map_zero]
          rw [h0K, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact h0))
      have hpds₀_ne : MvPolynomial.pderiv q s₀ ≠ 0 := by
        intro h0
        let α' : Q_aff →₀ ℕ := α - Finsupp.single q 1
        have hc := congrArg (fun p => p.coeff α') h0
        rw [MvPolynomial.coeff_pderiv] at hc
        have hc0 : s₀.coeff (α' + Finsupp.single q 1) *
            ((α' q : W) + 1) = 0 := by
          simpa [MvPolynomial.coeff_zero] using hc
        have hadd : α' + Finsupp.single q 1 = α := by
          ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hj
          · subst hj; omega
          · omega
        have hnat_eq : ((α' q : W) + 1) = ((α q : ℕ) : W) := by
          have h1 : α' q + 1 = α q := by simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          rw [← Nat.cast_one, ← Nat.cast_add, h1]
        rw [hadd, hnat_eq] at hc0
        have hnat_ne : ((α q : ℕ) : W) ≠ 0 := by
          intro h
          have h1 : WeierstrassCoordRing.ofBase A B (α q : ℂ) = 0 := by rw [map_natCast]; exact h
          exact (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.C_eq_zero.mp (congrArg WeierstrassCoordRing.p h1))
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα_mem) hnat_ne hc0
      have hpds₀_deg : (MvPolynomial.pderiv q s₀).totalDegree < d_min := by
        change (MvPolynomial.pderiv q s₀).totalDegree < Nat.find hex
        rw [← hs₀_deg]
        have hle : (MvPolynomial.pderiv q s₀).totalDegree ≤ s₀.totalDegree - 1 := by
          unfold MvPolynomial.totalDegree
          refine Finset.sup_le fun β hβ => ?_
          have hne : (MvPolynomial.pderiv q s₀).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
          rw [MvPolynomial.coeff_pderiv] at hne
          have hsupp : β + Finsupp.single q 1 ∈ s₀.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hsup := Finset.le_sup (f := fun s : Q_aff →₀ ℕ => s.sum fun _ c => c) hsupp
          have hsum_add : (β + Finsupp.single q 1).sum (fun _ c => c) = β.sum (fun _ c => c) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          omega
        omega
      exact Nat.find_min hex hpds₀_deg ⟨MvPolynomial.pderiv q s₀, hpds₀_mem, hpds₀_ne, rfl⟩
  -- Step 2: Embed `K_base = FractionRing S_base` into `K_Z`, prove `Algebra.IsAlgebraic K_base K_Z`,
  -- and deduce `Z_base.IsMaximal`!
  let K_base := FractionRing S_base
  let ι : MvPolynomial (Fin k) S_base →+* MvPolynomial (Fin k) K_base :=
    MvPolynomial.map (algebraMap S_base K_base)
  let Z_base : Ideal (MvPolynomial (Fin k) K_base) := Z_S.map ι
  let I_base : Ideal (MvPolynomial (Fin k) K_base) := I_S.map ι
  haveI : Z_base.IsPrime := isPrime_map_fractionRing Z_S hZ_S_base
  have hZ_base_min : Z_base ∈ I_base.minimalPrimes := minimalPrimes_map_fractionRing hZ_S_base hZ_S_min
  let sToKZ : S_base →+* K_Z := toK.toRingHom.comp fromS.toRingHom
  have hsToKZ_inj : Function.Injective sToKZ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hmemZ : fromS s ∈ Z := (Ideal.Quotient.eq_zero_iff_mem).mp
      (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact hs))
    have hmemS : s ∈ Z_S.comap MvPolynomial.C := (hfrom_memZ s).mpr hmemZ
    rw [hZ_S_base, Ideal.mem_bot] at hmemS
    exact hmemS
  let kBaseToKZ : K_base →+* K_Z :=
    IsLocalization.lift (M := nonZeroDivisors S_base) (g := sToKZ) (fun s =>
      isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (hsToKZ_inj (by rw [h0, map_zero])))
  letI : Algebra K_base K_Z := kBaseToKZ.toAlgebra
  haveI : IsScalarTower ℂ K_base K_Z := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ K_Z c = kBaseToKZ (algebraMap ℂ K_base c)
    rw [IsScalarTower.algebraMap_apply ℂ S_base K_base]
    have halgS : algebraMap ℂ S_base c = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) := rfl
    rw [halgS]
    change algebraMap ℂ K_Z c = kBaseToKZ (algebraMap S_base K_base (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)))
    rw [IsLocalization.lift_eq]
    change algebraMap ℂ K_Z c = toK (fromS (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)))
    rw [show fromS (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) from MvPolynomial.rename_C _ _]
    exact (toK.commutes c).symm
  have halg_KZ : Algebra.IsAlgebraic K_base K_Z := by
    constructor; intro u
    let S_gens : Finset K_Z :=
      insert (toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B)))
        (insert (toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)))
          (Finset.univ.image fun i : Fin m => toK (MvPolynomial.X i)))
    have hS_top_C : IntermediateField.adjoin ℂ (S_gens : Set K_Z) = ⊤ := adjoin_gens_eq_top_KZ Z
    have hS_top_Kbase : IntermediateField.adjoin K_base (S_gens : Set K_Z) = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hz : z ∈ IntermediateField.adjoin ℂ (S_gens : Set K_Z) := by rw [hS_top_C]; trivial
      have hle : IntermediateField.adjoin ℂ (S_gens : Set K_Z) ≤
          (IntermediateField.adjoin K_base (S_gens : Set K_Z)).restrictScalars ℂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs; exact IntermediateField.subset_adjoin K_base (S_gens : Set K_Z) hs
      exact hle hz
    refine isAlgebraic_of_forall_deriv_zero (F := K_base) S_gens hS_top_Kbase ?_
    intro D hD_Kbase
    obtain ⟨v, hform, horth⟩ := deriv_KZ_frame_decomp hΔ g hg_span D
    have hD_fromS : ∀ s : S_base, D (toK (fromS s)) = 0 := by
      intro s
      have heq : toK (fromS s) = algebraMap K_base K_Z (algebraMap S_base K_base s) := by
        change sToKZ s = kBaseToKZ (algebraMap S_base K_base s)
        exact (IsLocalization.lift_eq _ s).symm
      rw [heq]; exact hD_Kbase _
    have hv0 : v 0 = 0 := by
      have hx0 : D (toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B))) = 0 := by
        have h := hD_fromS (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
        rwa [show fromS (MvPolynomial.C (WeierstrassCoordRing.xGen A B)) = MvPolynomial.C (WeierstrassCoordRing.xGen A B) from MvPolynomial.rename_C _ _] at h
      have hy0 : D (toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B))) = 0 := by
        have h := hD_fromS (MvPolynomial.C (WeierstrassCoordRing.yGen A B))
        rwa [show fromS (MvPolynomial.C (WeierstrassCoordRing.yGen A B)) = MvPolynomial.C (WeierstrassCoordRing.yGen A B) from MvPolynomial.rename_C _ _] at h
      rw [hform] at hx0 hy0
      simp only [deltaCoeff_C, MvPolynomial.pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hx0 hy0
      have hdx : WeierstrassCoordRing.delta (WeierstrassCoordRing.xGen (R := ℂ) A B) = 2 * WeierstrassCoordRing.yGen A B :=
        WeierstrassCoordRing.delta_xGen A B
      have hdy : WeierstrassCoordRing.delta (WeierstrassCoordRing.yGen (R := ℂ) A B) =
          3 * WeierstrassCoordRing.xGen A B ^ 2 + WeierstrassCoordRing.ofBase A B A :=
        WeierstrassCoordRing.delta_yGen A B
      rw [hdx] at hx0; rw [hdy] at hy0
      rcases weierstrass_derivs_not_both_zero hΔ Z with h1 | h2
      · exact (mul_eq_zero.mp hx0).resolve_right h1
      · exact (mul_eq_zero.mp hy0).resolve_right h2
    have hv_free : ∀ j : Fin (m + 1), j ∉ pivSet → v j = 0 := by
      intro j hj
      refine Fin.cases (fun _ => hv0) (fun i hi => ?_) j hj
      have hiQ : i ∈ Q_aff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hXi0 : D (toK (MvPolynomial.X i)) = 0 := by
        have h := hD_fromS (MvPolynomial.X ⟨i, hiQ⟩)
        rwa [show fromS (MvPolynomial.X ⟨i, hiQ⟩) = MvPolynomial.X i from MvPolynomial.rename_X _ _] at h
      rw [hform] at hXi0
      simp only [hv0, zero_mul, zero_add, MvPolynomial.pderiv_X] at hXi0
      rw [Finset.sum_eq_single i] at hXi0
      · simpa using hXi0
      · intro i' _ hi'i; simp [Pi.single_eq_of_ne (Ne.symm hi'i)]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv_all : ∀ a : Fin (m + 1), v a = 0 := by
      intro a
      by_cases ha : a ∈ pivSet
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
        have hMr_mem : M_Z r ∈ Submodule.span K_Z (Set.range ((ringJacobian g).map toK.toRingHom)) := by
          rw [← hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
        have h0 := horth (M_Z r) hMr_mem
        rw [Finset.sum_eq_single (piv r)] at h0
        · rw [hRREF.pivot_one r, one_mul] at h0; exact h0
        · intro b _ hbpiv
          by_cases hb : b ∈ pivSet
          · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hb
            have hne : r' ≠ r := fun h => hbpiv (by rw [h])
            rw [hRREF.pivot_col_zero r r' hne.symm, zero_mul]
          · rw [hv_free b hb, mul_zero]
        · intro h; exact absurd (Finset.mem_univ (piv r)) h
      · exact hv_free a ha
    -- Since `v = 0`, `D (toK f) = 0` for all `f : R`, hence `D u = 0`!
    obtain ⟨⟨a_u, b_u⟩, hu_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) u
    obtain ⟨fa, hfa⟩ := Ideal.Quotient.mk_surjective a_u
    obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b_u.1
    have hDfa : D (toK fa) = 0 := by rw [hform]; simp [hv_all]
    have hDfb : D (toK fb) = 0 := by rw [hform]; simp [hv_all]
    have hfb_ne : toK fb ≠ 0 := by
      intro h0
      have hb0 : b_u.1 = 0 := by rw [← hfb]; exact IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact h0)
      exact nonZeroDivisors.ne_zero b_u.2 hb0
    have hspec : toK fb * u = toK fa := by
      rw [← hu_eq]
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z fb) * IsLocalization.mk' K_Z a_u b_u =
        algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z fa)
      rw [hfb, hfa, IsLocalization.mk'_spec']
    have hDspec := congrArg D hspec
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDfa, hDfb, mul_zero, add_zero] at hDspec
    exact (mul_eq_zero.mp hDspec).resolve_left hfb_ne
  -- Step 3: `Z_base` is maximal and lies under `𝔪_ξ = ker (eval ξ)`!
  let ξ : Fin k → K_Z := fun r => toK (MvPolynomial.X (piv_aff r))
  let φ : MvPolynomial (Fin k) K_base →+* MvPolynomial (Fin k) K_Z := MvPolynomial.map (algebraMap K_base K_Z)
  let ev_base : MvPolynomial (Fin k) K_base →ₐ[K_base] K_Z := MvPolynomial.aeval ξ
  have hev_base_ker : RingHom.ker ev_base.toRingHom = Z_base := by
    ext p
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    obtain ⟨s, hs_ne, p0, hp0⟩ := mvPoly_fractionRing_clear_denom p
    have hsK_ne : algebraMap K_base K_Z (algebraMap S_base K_base s) ≠ 0 := by
      intro h0
      have h1 : sToKZ s = 0 := by
        have := IsLocalization.lift_eq (M := nonZeroDivisors S_base) (S := K_base) (g := sToKZ) (fun t =>
          isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero t.2 (hsToKZ_inj (by rw [h, map_zero]))) s
        exact this.symm.trans h0
      exact hs_ne (hsToKZ_inj (by rw [h1, map_zero]))
    have hev_ι : ∀ q : MvPolynomial (Fin k) S_base, ev_base (ι q) = toK (fromSplit q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C t =>
        simp only [ι, MvPolynomial.map_C, ev_base, MvPolynomial.aeval_C]
        rw [show fromSplit (MvPolynomial.C t) = fromS t from MvPolynomial.eval₂Hom_C _ _ _]
        change kBaseToKZ (algebraMap S_base K_base t) = sToKZ t
        exact IsLocalization.lift_eq _ t
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X q r hq =>
        rw [map_mul, map_mul, map_mul, map_mul, hq]
        simp [ι, ev_base, fromSplit, ξ]
    have hmul_ev : algebraMap K_base K_Z (algebraMap S_base K_base s) * ev_base p = toK (fromSplit p0) := by
      have := congrArg ev_base hp0
      rw [map_mul, MvPolynomial.aeval_C, hev_ι] at this
      exact this
    constructor
    · intro hp0_ev
      rw [hp0_ev, mul_zero] at hmul_ev
      have hp0_Z : fromSplit p0 ∈ Z := (Ideal.Quotient.eq_zero_iff_mem).mp
        (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact hmul_ev.symm))
      have hp0_ZS : p0 ∈ Z_S := by rw [hZ_S_eq_comap, Ideal.mem_comap]; exact hp0_Z
      have h1 : MvPolynomial.C (algebraMap S_base K_base s) * p ∈ Z_base := by
        rw [hp0]; exact Ideal.mem_map_of_mem ι hp0_ZS
      have hs_inv_ne : algebraMap S_base K_base s ≠ 0 := fun h =>
        hs_ne (IsFractionRing.injective S_base K_base (by rw [h, map_zero]))
      have h2 := Ideal.mul_mem_left Z_base (MvPolynomial.C (algebraMap S_base K_base s)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs_inv_ne, map_one, one_mul] at h2
    · intro hp_Zbase
      have hp0_ZS : p0 ∈ Z_S := by
        rw [← comap_map_fractionRing_eq Z_S hZ_S_base, Ideal.mem_comap, ← hp0]
        exact Ideal.mul_mem_left Z_base _ hp_Zbase
      have hp0_Z : fromSplit p0 ∈ Z := by rw [hZ_S_eq_comap, Ideal.mem_comap] at hp0_ZS; exact hp0_ZS
      have htoK0 : toK (fromSplit p0) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hp0_Z, map_zero]
      rw [htoK0] at hmul_ev
      exact (mul_eq_zero.mp hmul_ev).resolve_left hsK_ne
  have hZ_base_max : Z_base.IsMaximal := by
    let emb : (MvPolynomial (Fin k) K_base ⧸ Z_base) →ₐ[K_base] K_Z :=
      Ideal.Quotient.liftₐ Z_base ev_base (fun p hp => by rw [← hev_base_ker] at hp; exact hp)
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : p ∈ Z_base := by rw [← hev_base_ker]; exact hx
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
    exact isMaximal_of_injective_into_algebraic_field halg_KZ Z_base emb hemb_inj
  -- Step 4: Chain of length inequalities from `Localization.AtPrime Z` to `Localization.AtPrime (originIdeal K_Z k)`!
  let 𝔪_ξ : Ideal (MvPolynomial (Fin k) K_Z) := RingHom.ker (MvPolynomial.eval ξ)
  haveI : 𝔪_ξ.IsMaximal := by
    dsimp only [𝔪_ξ]; rw [← comap_originIdeal_coordShiftEquiv ξ]
    have heq : (originIdeal K_Z k).comap (coordShiftEquiv ξ).toRingHom =
        (originIdeal K_Z k).map (coordShiftEquiv ξ).symm.toRingHom := by
      ext f; simp only [Ideal.mem_comap]
      constructor
      · intro hf; simpa using Ideal.mem_map_of_mem (coordShiftEquiv ξ).symm.toRingHom hf
      · intro hf
        have := Ideal.mem_map_of_mem (coordShiftEquiv ξ).toRingHom hf
        rw [Ideal.map_map] at this
        have hc : (coordShiftEquiv ξ).toRingHom.comp (coordShiftEquiv ξ).symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun y => (coordShiftEquiv ξ).apply_symm_apply y
        rw [hc, Ideal.map_id] at this; exact this
    haveI := originIdeal_isMaximal (K := K_Z) k
    haveI := originIdeal_isMaximal (K := K_Z) (k' + 2)
    rw [heq]
    exact Ideal.map_isMaximal_of_equiv (coordShiftEquiv ξ).symm.toRingEquiv
  have h𝔪_over : 𝔪_ξ.comap φ = Z_base := by
    ext p
    simp only [Ideal.mem_comap, 𝔪_ξ, RingHom.mem_ker, ← hev_base_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change MvPolynomial.eval ξ (MvPolynomial.map (algebraMap K_base K_Z) p) = 0 ↔ MvPolynomial.aeval ξ p = 0
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  let T := coordShiftEquiv ξ
  let I_KZ : Ideal (MvPolynomial (Fin k) K_Z) := I_base.map φ
  let I_orig : Ideal (MvPolynomial (Fin k) K_Z) := I_KZ.map T.toRingHom
  have hmin_KZ : 𝔪_ξ ∈ I_KZ.minimalPrimes :=
    minimalPrimes_map_of_isAlgebraic halg_KZ hZ_base_max hZ_base_min h𝔪_over
  have hmin_orig : originIdeal K_Z k ∈ I_orig.minimalPrimes := by
    refine ⟨⟨(originIdeal_isMaximal (K := K_Z) k).isPrime, ?_⟩, ?_⟩
    · rw [Ideal.map_le_iff_le_comap, comap_originIdeal_coordShiftEquiv]; exact hmin_KZ.1.2
    · intro P ⟨hP_prime, hIo_le_P⟩ hP_le_orig
      haveI := hP_prime
      have h1 : P.comap T.toRingHom ≤ 𝔪_ξ := by
        dsimp only [𝔪_ξ]; rw [← comap_originIdeal_coordShiftEquiv]; exact Ideal.comap_mono hP_le_orig
      have h2 : I_KZ ≤ P.comap T.toRingHom := Ideal.map_le_iff_le_comap.mp hIo_le_P
      have h3 := hmin_KZ.2 ⟨Ideal.IsPrime.comap _, h2⟩ h1
      have h4 : (originIdeal K_Z k).comap T.toRingHom ≤ P.comap T.toRingHom := by
        rw [comap_originIdeal_coordShiftEquiv]; exact h3
      intro f hf
      have := h4 (by simpa [Ideal.mem_comap] using hf : T.symm f ∈ (originIdeal K_Z k).comap T.toRingHom)
      simpa [Ideal.mem_comap] using this
  -- Generators of `I_orig` and their weighted-degree bound `≤ L_deg`!
  let G_orig : Set (MvPolynomial (Fin k) K_Z) :=
    (fun f : R => T (φ (ι (splitEquiv f)))) '' G_I
  have hI_orig_span : I_orig = Ideal.span G_orig := by
    simp only [I_orig, I_KZ, I_base, I_S, hI_span, Ideal.map_span, G_orig]
    congr 1; ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨φ (ι (splitEquiv f)), ⟨ι (splitEquiv f), ⟨splitEquiv f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  let w_piv : Fin k → ℝ := fun r => w (piv_aff r)
  have hG_wdeg : ∀ f_orig ∈ G_orig, ∀ β ∈ f_orig.support, ∑ r : Fin k, w_piv r * (β r : ℝ) ≤ L_deg := by
    rintro _ ⟨f, hf, rfl⟩
    apply coordShiftEquiv_weightedDeg_le ξ (fun r => (hw (piv_aff r)).le)
    intro α hα
    -- `α ∈ (φ (ι (splitEquiv f))).support` implies `α ∈ (splitEquiv f).support`!
    have hα_S : α ∈ (splitEquiv f).support := by
      have hne : (φ (ι (splitEquiv f))).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hne
      exact MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero, map_zero])
    -- Expand `f = ∑ d ∈ f.support, C (f.coeff d) * ∏ i, X i ^ d i`: every monomial in `splitEquiv f` comes from some `d ∈ f.support` with `α r = d (piv_aff r)`!
    have hsplit_mon : ∀ (d : Fin m →₀ ℕ) (u : W),
        ∀ γ ∈ (splitEquiv (MvPolynomial.monomial d u)).support, ∀ r : Fin k, γ r = d (piv_aff r) := by
      intro d u
      have hmon_eq : splitEquiv (MvPolynomial.monomial d u) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => d (piv_aff r))
            (MvPolynomial.C u * ∏ q : Q_aff, MvPolynomial.X q ^ d q.1) := by
        have hse : splitEquiv (MvPolynomial.monomial d u) = toSplit (MvPolynomial.monomial d u) := rfl
        rw [hse]
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        have hC : toSplit (MvPolynomial.C u) = MvPolynomial.C (MvPolynomial.C u) := toSplit.commutes u
        rw [hC, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.succ ∈ pivSet)]
        have hP : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.succ ∈ pivSet), toSplit (MvPolynomial.X i ^ d i) =
            ∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) S_base) ^ d (piv_aff r) := by
          have hfilt : Finset.univ.filter (fun i : Fin m => i.succ ∈ pivSet) = Finset.univ.image piv_aff := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, pivSet]
            constructor
            · rintro ⟨r, hr⟩; exact ⟨r, Fin.succ_injective _ (by rw [hpiv_aff_succ, hr])⟩
            · rintro ⟨r, rfl⟩; exact ⟨r, (hpiv_aff_succ r).symm⟩
          rw [hfilt, Finset.prod_image (fun r₁ _ r₂ _ h => hRREF.piv_injective (by rw [← hpiv_aff_succ r₁, ← hpiv_aff_succ r₂, h]))]
          refine Finset.prod_congr rfl fun r _ => by rw [map_pow, htoSplit_piv r]
        have hQ : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.succ ∉ pivSet), toSplit (MvPolynomial.X i ^ d i) =
            MvPolynomial.C (∏ q : Q_aff, (MvPolynomial.X q : S_base) ^ d q.1) := by
          rw [map_prod, ← Finset.prod_coe_sort Q_aff]
          refine Finset.prod_congr rfl fun q _ => by rw [map_pow, htoSplit_nonpiv q, map_pow]
        rw [hP, hQ, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul]
        have hprod_eq : ∏ a : Fin k, (MvPolynomial.X a : MvPolynomial (Fin k) S_base) ^
            ((Finsupp.equivFunOnFinite.symm fun r => d (piv_aff r)) a) =
            ∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) S_base) ^ d (piv_aff r) :=
          Finset.prod_congr rfl fun r _ => rfl
        rw [hprod_eq]; ring
      rw [hmon_eq]
      intro γ hγ r
      have hγ_eq : γ = Finsupp.equivFunOnFinite.symm (fun r => d (piv_aff r)) :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
      rw [hγ_eq]; rfl
    have hsum : splitEquiv f = ∑ d ∈ f.support, splitEquiv (MvPolynomial.monomial d (f.coeff d)) := by
      conv_lhs => rw [f.as_sum, map_sum]
    have hne : (splitEquiv f).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_S
    rw [hsum, MvPolynomial.coeff_sum] at hne
    obtain ⟨d, hd, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hα_d := hsplit_mon d (f.coeff d) α (MvPolynomial.mem_support_iff.mpr hd_ne)
    have hpol := hG_pol f hf d (MvPolynomial.mem_support_iff.mp hd)
    have hsum_le : ∑ r : Fin k, w_piv r * (α r : ℝ) ≤ ∑ i : Fin m, w i * (d i : ℝ) := by
      simp_rw [w_piv, hα_d]
      rw [← Finset.sum_image (f := fun i : Fin m => w i * (d i : ℝ))
        (fun r₁ _ r₂ _ h => hRREF.piv_injective (by rw [← hpiv_aff_succ r₁, ← hpiv_aff_succ r₂, h]))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
    have h0_nn : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) :=
      mul_nonneg hw₀.le (Nat.cast_nonneg _)
    linarith
  -- Step 5: Lower bound at `originIdeal K_Z k` from Section 3 (`length_atPrime_ge_strictWeightedSimplex`)!
  let eB : Fin k ≃ B_set := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB.1])).symm
  let vB : Fin k → ℝ := fun j => vFull (eB j).1
  obtain ⟨g_sub, hgsub_mem, hgsub_det⟩ := exists_g_sub_det_ne_zero Z g hg_span M_Z hspan_M B_set eB hB
  have hlow_orig : ∀ n : ℕ, 1 ≤ n →
      let A₀ := Localization.AtPrime (originIdeal K_Z k)
      ((strictWeightedSimplex vB (fun j => hv (eB j).1) ((n : ℝ) * M₀)).card : ℕ∞) ≤
        Module.length A₀ (A₀ ⧸ (I_orig.map (algebraMap _ A₀)) ^ n) := by
    intro n _ A₀
    have hlow_Z := length_atPrime_ge_strictWeightedSimplex Z B_set eB hv hM₀.le hZ_min.1.2 hI_van g_sub hgsub_mem hgsub_det n
    let e_split_loc : Localization.AtPrime Z ≃+* Localization.AtPrime Z_S :=
      locEquiv_of_ringEquiv splitEquiv Z Z_S hZ_S_comap
    let e_frac_loc : Localization.AtPrime Z_S ≃+* Localization.AtPrime Z_base :=
      locEquiv_mvPoly_fractionRing Z_S hZ_S_base
    let e_shift_loc : Localization.AtPrime 𝔪_ξ ≃+* A₀ :=
      locEquiv_of_ringEquiv T.toRingEquiv 𝔪_ξ (originIdeal K_Z k) (comap_originIdeal_coordShiftEquiv ξ)
    letI : CommRing (Localization.AtPrime Z_S) := inferInstanceAs (CommRing (Localization Z_S.primeCompl))
    letI : CommRing (Localization.AtPrime Z_base) := inferInstanceAs (CommRing (Localization Z_base.primeCompl))
    letI : CommRing (Localization.AtPrime 𝔪_ξ) := inferInstanceAs (CommRing (Localization 𝔪_ξ.primeCompl))
    have hlen1 : Module.length (Localization.AtPrime Z) (Localization.AtPrime Z ⧸ (I ^ n).map (algebraMap R (Localization.AtPrime Z))) =
        Module.length (Localization.AtPrime Z_S) (Localization.AtPrime Z_S ⧸ (I_S ^ n).map (algebraMap _ (Localization.AtPrime Z_S))) := by
      rw [length_quot_ringEquiv e_split_loc, Ideal.map_map]
      have hcomp : e_split_loc.toRingHom.comp (algebraMap R (Localization.AtPrime Z)) =
          (algebraMap _ (Localization.AtPrime Z_S)).comp splitEquiv.toRingHom :=
        RingHom.ext fun f => locEquiv_of_ringEquiv_algebraMap splitEquiv Z Z_S hZ_S_comap f
      rw [hcomp, ← Ideal.map_map, Ideal.map_pow]
    have hlen2 : Module.length (Localization.AtPrime Z_S) (Localization.AtPrime Z_S ⧸ (I_S ^ n).map (algebraMap _ (Localization.AtPrime Z_S))) =
        Module.length (Localization.AtPrime Z_base) (Localization.AtPrime Z_base ⧸ (I_base ^ n).map (algebraMap _ (Localization.AtPrime Z_base))) := by
      rw [length_quot_ringEquiv e_frac_loc, Ideal.map_map]
      have hcomp : e_frac_loc.toRingHom.comp (algebraMap _ (Localization.AtPrime Z_S)) =
          (algebraMap _ (Localization.AtPrime Z_base)).comp ι :=
        RingHom.ext fun f => locEquiv_mvPoly_fractionRing_algebraMap Z_S hZ_S_base f
      rw [hcomp, ← Ideal.map_map, Ideal.map_pow]
    have hlen3 : Module.length (Localization.AtPrime Z_base) (Localization.AtPrime Z_base ⧸ (I_base ^ n).map (algebraMap _ (Localization.AtPrime Z_base))) ≤
        Module.length (Localization.AtPrime 𝔪_ξ) (Localization.AtPrime 𝔪_ξ ⧸ (I_KZ ^ n).map (algebraMap _ (Localization.AtPrime 𝔪_ξ))) := by
      have hpow : (I_base ^ n).map (MvPolynomial.map (algebraMap K_base K_Z)) = I_KZ ^ n := Ideal.map_pow _ I_base n
      have h3 := baseChange_length_le_of_field Z_base 𝔪_ξ h𝔪_over (I_base ^ n)
      rwa [hpow] at h3
    have hlen4 : Module.length (Localization.AtPrime 𝔪_ξ) (Localization.AtPrime 𝔪_ξ ⧸ (I_KZ ^ n).map (algebraMap _ (Localization.AtPrime 𝔪_ξ))) =
        Module.length A₀ (A₀ ⧸ (I_orig.map (algebraMap _ A₀)) ^ n) := by
      rw [length_quot_ringEquiv e_shift_loc, Ideal.map_map]
      have hcomp : e_shift_loc.toRingHom.comp (algebraMap _ (Localization.AtPrime 𝔪_ξ)) =
          (algebraMap _ A₀).comp T.toRingHom :=
        RingHom.ext fun f => locEquiv_of_ringEquiv_algebraMap T.toRingEquiv 𝔪_ξ (originIdeal K_Z k) (comap_originIdeal_coordShiftEquiv ξ) f
      rw [hcomp, ← Ideal.map_map, Ideal.map_pow, Ideal.map_pow]
    exact hlow_Z.trans (by rw [← Ideal.map_pow, hlen1, hlen2, ← hlen4]; exact hlen3)
  -- Step 6: Apply `weighted_bezout_limit_from_origin` and rewrite products!
  have hbd := weighted_bezout_limit_from_origin w_piv vB (fun r => hw (piv_aff r)) (fun j => hv (eB j).1)
    hL hM₀ I_orig G_orig hI_orig_span hG_wdeg hmin_orig hlow_orig
  have hprod_piv : ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a = ∏ r : Fin k, w_piv r := by
    rw [Finset.prod_image (fun r₁ _ r₂ _ h => hRREF.piv_injective h)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← hpiv_aff_succ r]; rfl
  have hprod_B : ∏ j : Fin k, vB j = ∏ b ∈ B_set, vFull b := by
    rw [← Finset.prod_coe_sort B_set vFull]
    exact Fintype.prod_equiv eB vB (fun b => vFull b.1) (fun _ => rfl)
  rw [hprod_piv, ← hprod_B]
  exact hbd

/-- Power substitution `powerSubstAlgHom e` is injective whenever `∀ a, 1 ≤ e a`. -/
lemma powerSubstAlgHom_injective {K : Type*} [Field K] {d : ℕ}
    (e : Fin d → ℕ) (he : ∀ a, 1 ≤ e a) :
    Function.Injective (powerSubstAlgHom (K := K) e) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext α
  change f.coeff α = 0
  have hsum : powerSubstAlgHom e f = ∑ γ ∈ f.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => γ a * e a) (f.coeff γ) := by
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    have hrhs : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => γ a * e a) (f.coeff γ) =
        MvPolynomial.C (f.coeff γ) * ∏ a : Fin d, (MvPolynomial.X a : MvPolynomial (Fin d) K) ^ (γ a * e a) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; congr 1
    rw [hrhs]
    have hC : powerSubstAlgHom e (MvPolynomial.C (f.coeff γ)) = MvPolynomial.C (f.coeff γ) := MvPolynomial.aeval_C _ _
    rw [hC]; congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]
    change (MvPolynomial.aeval (fun b => (MvPolynomial.X b : MvPolynomial (Fin d) K) ^ (e b)) (MvPolynomial.X a)) ^ (γ a) = _
    rw [MvPolynomial.aeval_X, ← pow_mul, mul_comm]
  have hc := congrArg (fun p => p.coeff (Finsupp.equivFunOnFinite.symm fun a => α a * e a)) hf
  rw [hsum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
  simp_rw [MvPolynomial.coeff_monomial] at hc
  by_cases hα : α ∈ f.support
  · rw [Finset.sum_eq_single α] at hc
    · simp only [↓reduceIte] at hc; exact hc
    · intro γ _ hγα
      rw [ite_eq_right_iff]; intro h
      exfalso; apply hγα; ext a
      have ha := congrArg (fun (g : Fin d →₀ ℕ) => g a) h
      change γ a * e a = α a * e a at ha
      exact Nat.eq_of_mul_eq_mul_right (by have := he a; omega) ha
    · intro h; exact absurd hα h
  · exact MvPolynomial.notMem_support_iff.mp hα

/-- **Core Weighted-Bézout Step Mod One Hypersurface over `K_Z` (`weighted_bezout_limit_from_origin_mod_one`):** -/
lemma weighted_bezout_limit_from_origin_mod_one {K : Type*} [Field K] [Infinite K] {k' : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) (w_aff : Fin k' → ℝ) (hw : ∀ j, 0 < w_aff j)
    (vB : Fin (k' + 1) → ℝ) (hv : ∀ j, 0 < vB j)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    (E_orig : MvPolynomial (Fin (k' + 2)) K) (hE_ne : E_orig ≠ 0)
    (hE_wdeg : ∀ α ∈ E_orig.support, 2 * α 0 + 3 * α 1 ≤ 6 ∧ ∀ j : Fin k', α j.succ.succ = 0)
    (I_orig : Ideal (MvPolynomial (Fin (k' + 2)) K))
    (G_orig : Set (MvPolynomial (Fin (k' + 2)) K))
    (hI_span : I_orig = Ideal.span G_orig)
    (hG_wdeg : ∀ f ∈ G_orig, ∀ α ∈ f.support,
      w₀ * ((2 * α 0 + 3 * α 1 : ℕ) : ℝ) + ∑ j : Fin k', w_aff j * (α j.succ.succ : ℝ) ≤ L_deg)
    (hmin : originIdeal K (k' + 2) ∈ (Ideal.span {E_orig} ⊔ I_orig).minimalPrimes)
    (hlow : ∀ n : ℕ, 1 ≤ n →
      let A₀ := Localization.AtPrime (originIdeal K (k' + 2))
      ((strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ∞) ≤
        Module.length A₀ (A₀ ⧸ (Ideal.span {algebraMap _ A₀ E_orig} ⊔ (I_orig.map (algebraMap _ A₀)) ^ n))) :
    w₀ * ∏ j : Fin k', w_aff j ≤ (L_deg / M₀) ^ (k' + 1) * ∏ j : Fin (k' + 1), vB j := by
  let k := k' + 1
  let R := MvPolynomial (Fin (k + 1)) K
  let A₀ := Localization.AtPrime (originIdeal K (k + 1))
  let I_loc : Ideal A₀ := I_orig.map (algebraMap R A₀)
  have hD_step : ∀ D : ℕ, 1 ≤ D → (∀ j : Fin k', 1 ≤ Nat.floor ((D : ℝ) * (w_aff j / w₀))) →
      (∏ j : Fin k', ((Nat.floor ((D : ℝ) * (w_aff j / w₀)) : ℝ) / (D : ℝ))) *
        (M₀ ^ k / ∏ j : Fin k, vB j) ≤ ((Nat.ceil ((D : ℝ) * (L_deg / w₀)) : ℝ) / (D : ℝ)) ^ k := by
    intro D hD_pos_nat hD_ge
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    let e_aff : Fin k' → ℕ := fun j => Nat.floor ((D : ℝ) * (w_aff j / w₀))
    let e : Fin (k + 1) → ℕ := Fin.cons (2 * D) (Fin.cons (3 * D) e_aff)
    have he : ∀ a : Fin (k + 1), 1 ≤ e a := fun a =>
      Fin.cases (by simp only [e, Fin.cons_zero]; omega)
        (fun b => Fin.cases (by simp only [e, Fin.cons_succ, Fin.cons_zero]; omega) (fun j => hD_ge j) b) a
    let ψR := powerSubstAlgHom (K := K) e
    let ψ := powerSubstLoc (K := K) e he
    have hψR_sum : ∀ f : R, ψR f = ∑ α ∈ f.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => α a * e a) (f.coeff α) := by
      intro f
      conv_lhs => rw [f.as_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      have hrhs : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a => α a * e a) (f.coeff α) =
          MvPolynomial.C (f.coeff α) * ∏ a : Fin (k + 1), (MvPolynomial.X a : R) ^ (α a * e a) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; congr 1
      rw [hrhs]
      have hC : ψR (MvPolynomial.C (f.coeff α)) = MvPolynomial.C (f.coeff α) := MvPolynomial.aeval_C _ _
      rw [hC]; congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_pow]
      change (MvPolynomial.aeval (fun b => (MvPolynomial.X b : R) ^ (e b)) (MvPolynomial.X a)) ^ (α a) = _
      rw [MvPolynomial.aeval_X, ← pow_mul, mul_comm]
    have hE_ψ_ne : ψR E_orig ≠ 0 := fun h0 =>
      hE_ne (powerSubstAlgHom_injective e he (by rw [h0, map_zero]))
    have hE_ψ_deg : (ψR E_orig).totalDegree ≤ 6 * D := by
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun β hβ => ?_
      have hne : (ψR E_orig).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      rw [hψR_sum E_orig, MvPolynomial.coeff_sum] at hne
      obtain ⟨α, hα, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.coeff_monomial] at hα_ne
      have hβ_eq : (Finsupp.equivFunOnFinite.symm fun a => α a * e a) = β := by
        by_contra hne_eq; exact hα_ne (ite_eq_right_iff.mpr (fun h => absurd h hne_eq))
      rw [← hβ_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ a : Fin (k + 1), α a * e a ≤ 6 * D
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin k', α j.succ.succ * e j.succ.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [(hE_wdeg α hα).2 j, zero_mul]
      rw [hrest, add_zero]
      have h01 := (hE_wdeg α hα).1
      change α 0 * (2 * D) + α 1 * (3 * D) ≤ 6 * D
      nlinarith
    let D_I : ℕ := Nat.ceil ((D : ℝ) * (L_deg / w₀))
    have hG_ψ_deg : ∀ g ∈ ψR.toRingHom '' G_orig, g.totalDegree ≤ D_I := by
      rintro _ ⟨f, hf, rfl⟩
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun β hβ => ?_
      have hne : (ψR f).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      rw [hψR_sum f, MvPolynomial.coeff_sum] at hne
      obtain ⟨α, hα, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.coeff_monomial] at hα_ne
      have hβ_eq : (Finsupp.equivFunOnFinite.symm fun a => α a * e a) = β := by
        by_contra hne_eq; exact hα_ne (ite_eq_right_iff.mpr (fun h => absurd h hne_eq))
      rw [← hβ_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change ∑ a : Fin (k + 1), α a * e a ≤ D_I
      have hle_real : ((∑ a : Fin (k + 1), α a * e a : ℕ) : ℝ) ≤ (D_I : ℝ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        push_cast
        have hsum_le : (α 0 : ℝ) * (2 * (D : ℝ)) + (α 1 : ℝ) * (3 * (D : ℝ)) +
            ∑ j : Fin k', (α j.succ.succ : ℝ) * (e_aff j : ℝ) ≤ (D : ℝ) * (L_deg / w₀) := by
          calc (α 0 : ℝ) * (2 * (D : ℝ)) + (α 1 : ℝ) * (3 * (D : ℝ)) +
                ∑ j : Fin k', (α j.succ.succ : ℝ) * (e_aff j : ℝ)
              ≤ (α 0 : ℝ) * (2 * (D : ℝ)) + (α 1 : ℝ) * (3 * (D : ℝ)) +
                ∑ j : Fin k', (α j.succ.succ : ℝ) * ((D : ℝ) * (w_aff j / w₀)) := by
                gcongr with j _
                exact Nat.floor_le (mul_nonneg hD_pos.le (div_nonneg (hw j).le hw₀.le))
            _ = ((D : ℝ) / w₀) * (w₀ * ((2 * α 0 + 3 * α 1 : ℕ) : ℝ) +
                  ∑ j : Fin k', w_aff j * (α j.succ.succ : ℝ)) := by
                rw [mul_add, Finset.mul_sum]; push_cast
                have h1 : ((D : ℝ) / w₀) * (w₀ * (2 * (α 0 : ℝ) + 3 * (α 1 : ℝ))) =
                    (α 0 : ℝ) * (2 * (D : ℝ)) + (α 1 : ℝ) * (3 * (D : ℝ)) := by
                  field_simp [hw₀.ne']
                rw [h1]; congr 1
                refine Finset.sum_congr rfl fun j _ => by field_simp [hw₀.ne']
            _ ≤ ((D : ℝ) / w₀) * L_deg :=
                mul_le_mul_of_nonneg_left (hG_wdeg f hf α hα) (div_nonneg hD_pos.le hw₀.le)
            _ = (D : ℝ) * (L_deg / w₀) := by ring
        have hcast : (α 0 : ℝ) * (e 0 : ℝ) + ((α (Fin.succ 0) : ℝ) * (e (Fin.succ 0) : ℝ) +
            ∑ j : Fin k', (α j.succ.succ : ℝ) * (e j.succ.succ : ℝ)) =
            (α 0 : ℝ) * (2 * (D : ℝ)) + (α 1 : ℝ) * (3 * (D : ℝ)) +
            ∑ j : Fin k', (α j.succ.succ : ℝ) * (e_aff j : ℝ) := by
          simp only [e, Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, Nat.cast_ofNat]
          change (α 0 : ℝ) * (2 * (D : ℝ)) + ((α 1 : ℝ) * (3 * (D : ℝ)) + _) = _
          ring
        rw [hcast]
        exact hsum_le.trans (Nat.le_ceil _)
      exact_mod_cast hle_real
    have hmin_ψ : originIdeal K (k + 1) ∈ (Ideal.span {ψR E_orig} ⊔ I_orig.map ψR.toRingHom).minimalPrimes := by
      have hsup : (Ideal.span {E_orig} ⊔ I_orig).map ψR.toRingHom =
          Ideal.span {ψR E_orig} ⊔ I_orig.map ψR.toRingHom := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
      rw [← hsup]
      exact minimalPrimes_origin_powerSubst e he hmin
    have hI_ψ_span : I_orig.map ψR.toRingHom = Ideal.span (ψR.toRingHom '' G_orig) := by
      rw [hI_span, Ideal.map_span]
    have hprod_e : ∏ a : Fin (k + 1), e a = 6 * D * (D * ∏ j : Fin k', e_aff j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      change (2 * D) * ((3 * D) * ∏ j : Fin k', e_aff j) = _
      ring
    have hbound_n : ∀ n : ℕ, 1 ≤ n →
        (((D : ℝ) * ∏ j : Fin k', (e_aff j : ℝ)) * (M₀ ^ k / ∏ j : Fin k, vB j)) *
          ((n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D_I : ℝ) ^ k := by
      intro n hn
      have h1 := hlow n hn
      have h2 := powerSubst_length_mul_le (K := K) e he
        (Ideal.span {algebraMap R A₀ E_orig} ⊔ I_loc ^ n)
      have hmap_J : (Ideal.span {algebraMap R A₀ E_orig} ⊔ I_loc ^ n).map ψ =
          Ideal.span {algebraMap R A₀ (ψR E_orig)} ⊔ ((I_orig.map ψR.toRingHom).map (algebraMap R A₀)) ^ n := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, powerSubstLoc_algebraMap e he E_orig,
          Ideal.map_pow]
        congr 2
        simp only [I_loc]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : ψ.comp (algebraMap R A₀) = (algebraMap R A₀).comp ψR.toRingHom :=
          RingHom.ext fun f => powerSubstLoc_algebraMap e he f
        rw [hcomp]
      rw [hmap_J] at h2
      have h3 := unweighted_bezout_mod_one_two_deg (K := K) (k := k) (by omega)
        (6 * D) D_I (ψR E_orig) hE_ψ_ne hE_ψ_deg (I_orig.map ψR.toRingHom)
        (ψR.toRingHom '' G_orig) hI_ψ_span hG_ψ_deg hmin_ψ n
      have hnat_enat : (((∏ a : Fin (k + 1), e a) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ) : ℕ∞) ≤
          ((Nat.choose (n + k - 1) k * (6 * D * D_I ^ k) : ℕ) : ℕ∞) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left h1 bot_le).trans (h2.trans h3)
      have hnat : (∏ a : Fin (k + 1), e a) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card ≤
          Nat.choose (n + k - 1) k * (6 * D * D_I ^ k) := by exact_mod_cast hnat_enat
      rw [hprod_e] at hnat
      have hnat_cancel : (D * ∏ j : Fin k', e_aff j) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card ≤
          Nat.choose (n + k - 1) k * D_I ^ k := by
        have h6D : 0 < 6 * D := by omega
        have hmul : (6 * D) * ((D * ∏ j : Fin k', e_aff j) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card) ≤
            (6 * D) * (Nat.choose (n + k - 1) k * D_I ^ k) := by linarith
        exact Nat.le_of_mul_le_mul_left hmul h6D
      have hreal : ((D : ℝ) * ∏ j : Fin k', (e_aff j : ℝ)) *
          ((strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℝ) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D_I : ℝ) ^ k := by
        have : (((D * ∏ j : Fin k', e_aff j) * (strictWeightedSimplex vB hv ((n : ℝ) * M₀)).card : ℕ) : ℝ) ≤
            ((Nat.choose (n + k - 1) k * D_I ^ k : ℕ) : ℝ) := by exact_mod_cast hnat_cancel
        simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using this
      have hsimp := strictWeightedSimplex_card_ge k' vB hv (mul_nonneg (Nat.cast_nonneg n) hM₀.le)
      have hprod_nn : 0 ≤ (D : ℝ) * ∏ j : Fin k', (e_aff j : ℝ) :=
        mul_nonneg hD_pos.le (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
      have hmul_simp : ((D : ℝ) * ∏ j : Fin k', (e_aff j : ℝ)) *
          (((n : ℝ) * M₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) * ∏ j : Fin k, vB j)) ≤
          ((Nat.choose (n + k - 1) k : ℕ) : ℝ) * (D_I : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left hsimp hprod_nn).trans hreal
      refine le_trans (le_of_eq ?_) hmul_simp
      rw [mul_pow]; ring
    have hlim_n := asymp_choose_limit (k := k) (by omega) (by positivity) hbound_n
    have hprod_div : ∏ j : Fin k', ((e_aff j : ℝ) / (D : ℝ)) =
        (∏ j : Fin k', (e_aff j : ℝ)) / (D : ℝ) ^ k' := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, div_pow, div_mul_eq_mul_div]
    rw [div_le_div_iff₀ (pow_pos hD_pos k') (pow_pos hD_pos k)]
    have hpow_split : (D : ℝ) ^ k = (D : ℝ) * (D : ℝ) ^ k' := pow_succ' (D : ℝ) k'
    calc (∏ j : Fin k', (e_aff j : ℝ)) * (M₀ ^ k / ∏ j : Fin k, vB j) * (D : ℝ) ^ k
        = ((D : ℝ) * ∏ j : Fin k', (e_aff j : ℝ)) * (M₀ ^ k / ∏ j : Fin k, vB j) * (D : ℝ) ^ k' := by
          rw [hpow_split]; ring
      _ ≤ (D_I : ℝ) ^ k * (D : ℝ) ^ k' :=
          mul_le_mul_of_nonneg_right hlim_n (pow_nonneg hD_pos.le k')
  have hlim_D := asymp_floor_ceil_limit (k := k) (fun j : Fin k' => w_aff j / w₀)
    (fun j => div_pos (hw j) hw₀)
    (div_nonneg (pow_nonneg hM₀.le k) (Finset.prod_nonneg fun j _ => (hv j).le))
    (div_pos hL hw₀) hD_step
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow] at hlim_D
  have hprodV_pos : 0 < ∏ j : Fin k, vB j := Finset.prod_pos fun j _ => hv j
  have hw0_k_pos : 0 < w₀ ^ k := pow_pos hw₀ k
  have hw0_k'_pos : 0 < w₀ ^ k' := pow_pos hw₀ k'
  have hM_pow_pos : 0 < M₀ ^ k := pow_pos hM₀ k
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hw0_k'_pos hprodV_pos) hw0_k_pos] at hlim_D
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hM_pow_pos]
  have hw0_split : w₀ ^ k = w₀ * w₀ ^ k' := pow_succ' w₀ k'
  rw [hw0_split] at hlim_D
  have hcancel : w₀ ^ k' * ((w₀ * ∏ j : Fin k', w_aff j) * M₀ ^ k) ≤
      w₀ ^ k' * (L_deg ^ k * ∏ j : Fin k, vB j) := by linarith
  exact le_of_mul_le_mul_left hcancel hw0_k'_pos

set_option maxHeartbeats 3200000 in
/-- **Section 5b — Case 2 (`0 ∈ pivSet`) of `transverse_weight_product_bound_over_KZ`:**
When `0 ∈ pivSet`, lifts `R = EllipticAffineRing ℂ A B m` to `R_poly_S = MvPolynomial (Fin (k + 1)) S_base`
modulo the Weierstrass equation `E_W = y^2 - x^3 - A x - B` (with `S_base = MvPolynomial Q_aff ℂ`),
localizes over `K_base = FractionRing S_base`, base-changes to `K_Z`, shifts to `originIdeal K_Z (k + 1)`,
and applies `weighted_bezout_limit_from_origin_mod_one`. -/
theorem transverse_weight_product_bound_case2 {A B : ℂ} {m n_g k' : ℕ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 < vFull a)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    {I : Ideal (EllipticAffineRing ℂ A B m)} {G_I : Set (EllipticAffineRing ℂ A B m)}
    (hI_span : I = Ideal.span G_I)
    (hG_pol : ∀ f ∈ G_I, InPolarSectionSpace w₀ w L_deg f)
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (hZ_min : Z ∈ I.minimalPrimes)
    (hI_van : ∀ f ∈ I, ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β f ∈ Z)
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg_span : Ideal.span (Set.range g) = Z)
    (M_Z : Matrix (Fin (k' + 1)) (Fin (m + 1)) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
    (piv : Fin (k' + 1) → Fin (m + 1))
    (hRREF : IsDescRREF M_Z piv)
    (hspan_M : Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (Set.range ((ringJacobian g).map
          ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
            (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)).toRingHom)))
    (h0_piv : (0 : Fin (m + 1)) ∈ Finset.univ.image piv)
    (B_set : Finset (Fin (m + 1))) (hB : IsFrameNormalBasis M_Z B_set) :
    ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
      (L_deg / M₀) ^ (k' + 1) * ∏ b ∈ B_set, vFull b := by
  let R := EllipticAffineRing ℂ A B m
  let W := WeierstrassCoordRing ℂ A B
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  haveI : Infinite K_Z := Infinite.of_injective (algebraMap ℂ K_Z) (RingHom.injective _)
  let k := k' + 1
  let pivSet : Finset (Fin (m + 1)) := Finset.univ.image piv
  let P_aff : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.succ ∈ pivSet)
  let Q_aff : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.succ ∉ pivSet)
  have hP_card : P_aff.card = k' := by
    have hcard_piv : pivSet.card = k' + 1 := by
      rw [Finset.card_image_of_injective _ hRREF.piv_injective, Finset.card_univ, Fintype.card_fin]
    have hbij : pivSet.erase 0 = P_aff.image Fin.succ := by
      ext a; simp only [Finset.mem_erase, Finset.mem_image, P_aff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha0, ha_piv⟩
        exact ⟨a.pred ha0, by rwa [Fin.succ_pred], Fin.succ_pred a ha0⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Fin.succ_ne_zero i, hi⟩
    have h1 := congrArg Finset.card hbij
    rw [Finset.card_erase_of_mem h0_piv, hcard_piv, Finset.card_image_of_injective _ (Fin.succ_injective m)] at h1
    omega
  let eP : Fin k' ≃ P_aff := (Fintype.equivFinOfCardEq (by simp [hP_card])).symm
  let S_base := MvPolynomial Q_aff ℂ
  let R_poly_S := MvPolynomial (Fin (k' + 2)) S_base
  -- Surjective ring hom `π_poly : R_poly_S →+* R` with kernel `Ideal.span {E_W}`!
  let fromQ : S_base →+* R :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A B))
      (fun q : Q_aff => MvPolynomial.X q.1)
  let varMap : Fin (k' + 2) → R :=
    Fin.cons (MvPolynomial.C (WeierstrassCoordRing.xGen A B))
      (Fin.cons (MvPolynomial.C (WeierstrassCoordRing.yGen A B))
        (fun j : Fin k' => MvPolynomial.X (eP j).1))
  let π_poly : R_poly_S →+* R := MvPolynomial.eval₂Hom fromQ varMap
  let E_W : R_poly_S :=
    MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C (MvPolynomial.C A) * MvPolynomial.X 0 - MvPolynomial.C (MvPolynomial.C B)
  have hfromQ_C : ∀ c : ℂ, fromQ (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) := fun c => by
    dsimp only [fromQ]; rw [MvPolynomial.eval₂Hom_C]; rfl
  have hπ_X0 : π_poly (MvPolynomial.X 0) = MvPolynomial.C (WeierstrassCoordRing.xGen A B) := by
    dsimp only [π_poly]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hπ_X1 : π_poly (MvPolynomial.X 1) = MvPolynomial.C (WeierstrassCoordRing.yGen A B) := by
    dsimp only [π_poly]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hπ_Xj : ∀ j : Fin k', π_poly (MvPolynomial.X j.succ.succ) = MvPolynomial.X (eP j).1 := fun j => by
    dsimp only [π_poly]; rw [MvPolynomial.eval₂Hom_X']; rfl
  have hπ_EW : π_poly E_W = 0 := by
    dsimp only [E_W]
    rw [map_sub, map_sub, map_sub, map_pow, map_pow, map_mul, hπ_X1, hπ_X0,
      show π_poly (MvPolynomial.C (MvPolynomial.C A)) = fromQ (MvPolynomial.C A) from MvPolynomial.eval₂Hom_C _ _ _,
      show π_poly (MvPolynomial.C (MvPolynomial.C B)) = fromQ (MvPolynomial.C B) from MvPolynomial.eval₂Hom_C _ _ _,
      hfromQ_C A, hfromQ_C B, ← map_pow, ← map_pow, ← map_mul, WeierstrassCoordRing.yGen_sq A B]
    simp only [map_add]; ring
  -- Lift `u : W` to `R_poly_S` and `f : R` to `R_poly_S`!
  let liftW : W → R_poly_S := fun u =>
    Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0) u.p +
      MvPolynomial.X 1 * Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0) u.q
  have hπ_liftW : ∀ u : W, π_poly (liftW u) = MvPolynomial.C u := by
    intro u
    have heval : ∀ P : Polynomial ℂ,
        π_poly (Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0) P) =
          MvPolynomial.C (⟨P, 0⟩ : W) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ =>
        rw [Polynomial.eval₂_add, map_add, h₁, h₂, ← map_add]
        congr 1; apply WeierstrassCoordRing.ext <;> simp
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, map_mul, map_pow]
        have h1 : π_poly ((MvPolynomial.C.comp MvPolynomial.C) c) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) := by
          rw [RingHom.comp_apply, show π_poly (MvPolynomial.C (MvPolynomial.C c)) = fromQ (MvPolynomial.C c) from MvPolynomial.eval₂Hom_C _ _ _, hfromQ_C c]
        have h2 : π_poly (MvPolynomial.X 0) = MvPolynomial.C (WeierstrassCoordRing.xGen A B) := hπ_X0
        rw [h1, h2, ← map_pow, ← map_mul]
        congr 1
        have hxn : WeierstrassCoordRing.xGen (R := ℂ) A B ^ n = ⟨Polynomial.X ^ n, 0⟩ := by
          induction n with
          | zero => apply WeierstrassCoordRing.ext <;> rfl
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            apply WeierstrassCoordRing.ext
            · change Polynomial.X ^ n * Polynomial.X + _ = Polynomial.X ^ n * Polynomial.X; simp
            · change Polynomial.X ^ n * 0 + 0 * Polynomial.X = 0; simp
        rw [hxn]
        apply WeierstrassCoordRing.ext
        · change Polynomial.C c * Polynomial.X ^ n + _ = Polynomial.monomial n c
          rw [Polynomial.C_mul_X_pow_eq_monomial]; simp
        · change Polynomial.C c * 0 + 0 * Polynomial.X ^ n = 0; simp
    simp only [liftW, map_add, map_mul, heval]
    have hX1 : π_poly (MvPolynomial.X 1) = MvPolynomial.C (WeierstrassCoordRing.yGen A B) := hπ_X1
    rw [hX1, ← map_mul, ← map_add]
    congr 1; apply WeierstrassCoordRing.ext
    · simp [WeierstrassCoordRing.add_p, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.yGen]
    · simp [WeierstrassCoordRing.add_q, WeierstrassCoordRing.mul_q, WeierstrassCoordRing.yGen]
  let liftPoly : R → R_poly_S := fun f =>
    ∑ d ∈ f.support, liftW (f.coeff d) *
      (∏ j : Fin k', MvPolynomial.X j.succ.succ ^ d (eP j).1) *
      MvPolynomial.C (∏ q : Q_aff, MvPolynomial.X q ^ d q.1)
  have hπ_liftPoly : ∀ f : R, π_poly (liftPoly f) = f := by
    intro f
    conv_rhs => rw [f.as_sum]
    simp only [liftPoly, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, hπ_liftW, map_prod]
    have hQ_prod : π_poly (MvPolynomial.C (∏ q : Q_aff, (MvPolynomial.X q : S_base) ^ d q.1)) =
        ∏ q : Q_aff, (MvPolynomial.X q.1 : R) ^ d q.1 := by
      rw [show π_poly (MvPolynomial.C _) = fromQ _ from MvPolynomial.eval₂Hom_C _ _ _, map_prod]
      refine Finset.prod_congr rfl fun q _ => by
        rw [map_pow]; congr 1; exact MvPolynomial.eval₂Hom_X' _ _ q
    have hP_prod : ∏ j : Fin k', π_poly ((MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1) =
        ∏ p : P_aff, (MvPolynomial.X p.1 : R) ^ d p.1 := by
      have hterm : ∀ j : Fin k', π_poly ((MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1) =
          (MvPolynomial.X (eP j).1 : R) ^ d (eP j).1 := fun j => by
        rw [map_pow, hπ_Xj j]
      simp_rw [hterm]
      exact Fintype.prod_equiv eP _ (fun p : P_aff => (MvPolynomial.X p.1 : R) ^ d p.1) (fun _ => rfl)
    rw [hQ_prod, hP_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
    congr 1
    rw [Finset.prod_coe_sort P_aff (fun i : Fin m => (MvPolynomial.X i : R) ^ d i),
      Finset.prod_coe_sort Q_aff (fun i : Fin m => (MvPolynomial.X i : R) ^ d i),
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.succ ∈ pivSet)]
  have hπ_surj : Function.Surjective π_poly := fun f => ⟨liftPoly f, hπ_liftPoly f⟩
  -- Prove `RingHom.ker π_poly = Ideal.span {E_W}`!
  have hker_π : RingHom.ker π_poly = Ideal.span {E_W} := by
    apply le_antisymm
    · intro F hF
      rw [RingHom.mem_ker] at hF
      -- Reduce `F` modulo `E_W` to `F_red = A_0 + X 1 * A_1` (where `X 1` does not appear in `A_0, A_1`)!
      have hred : ∀ G : R_poly_S, ∃ (A₀ A₁ : R_poly_S),
          (∀ α ∈ A₀.support, α 1 = 0) ∧ (∀ α ∈ A₁.support, α 1 = 0) ∧
          G - (A₀ + MvPolynomial.X 1 * A₁) ∈ Ideal.span {E_W} := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C s =>
          refine ⟨MvPolynomial.C s, 0, ?_, by simp, by simp⟩
          intro α hα; have h0 := Finset.mem_singleton.mp (mvPoly_support_C_subset hα); simp [h0]
        | add G₁ G₂ h₁ h₂ =>
          obtain ⟨A₀, A₁, hA₀, hA₁, hm₁⟩ := h₁
          obtain ⟨B₀, B₁, hB₀, hB₁, hm₂⟩ := h₂
          refine ⟨A₀ + B₀, A₁ + B₁, ?_, ?_, ?_⟩
          · intro α hα; rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
            · exact hA₀ α h
            · exact hB₀ α h
          · intro α hα; rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
            · exact hA₁ α h
            · exact hB₁ α h
          · have : (G₁ + G₂) - (A₀ + B₀ + MvPolynomial.X 1 * (A₁ + B₁)) =
                (G₁ - (A₀ + MvPolynomial.X 1 * A₁)) + (G₂ - (B₀ + MvPolynomial.X 1 * B₁)) := by ring
            rw [this]; exact Ideal.add_mem _ hm₁ hm₂
        | mul_X G a hG =>
          obtain ⟨A₀, A₁, hA₀, hA₁, hm⟩ := hG
          by_cases ha : a = 1
          · subst ha
            let C_cub : R_poly_S := MvPolynomial.X 0 ^ 3 + MvPolynomial.C (MvPolynomial.C A) * MvPolynomial.X 0 + MvPolynomial.C (MvPolynomial.C B)
            have hC_no1 : ∀ α ∈ C_cub.support, α 1 = 0 := by
              intro α hα
              have hX0_no1 : ∀ n : ℕ, ∀ β ∈ ((MvPolynomial.X 0 : R_poly_S) ^ n).support, β 1 = 0 := by
                intro n β hβ
                have hmon : (MvPolynomial.X 0 : R_poly_S) ^ n = MvPolynomial.monomial (Finsupp.single 0 n) 1 := by
                  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
                rw [hmon] at hβ
                have hβeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)
                rw [hβeq, Finsupp.single_apply]
                exact ite_eq_right_iff.mpr fun h => absurd (congrArg Fin.val h) (by simp)
              rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h12 | h3
              · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
                · exact hX0_no1 3 α h1
                · have hne : (MvPolynomial.C (MvPolynomial.C A) * (MvPolynomial.X 0 : R_poly_S)).coeff α ≠ 0 :=
                    MvPolynomial.mem_support_iff.mp h2
                  rw [MvPolynomial.coeff_C_mul] at hne
                  exact hX0_no1 1 α (by rw [pow_one]; exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
              · have hne : (MvPolynomial.C (MvPolynomial.C B) : R_poly_S).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp h3
                rw [MvPolynomial.coeff_C] at hne
                have hα0 : α = 0 := by by_contra hne0; exact hne (ite_eq_right_iff.mpr fun h => absurd h.symm hne0)
                rw [hα0]; rfl
            refine ⟨C_cub * A₁, A₀, ?_, hA₀, ?_⟩
            · intro α hα
              have hne : (C_cub * A₁).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
              rw [MvPolynomial.coeff_mul] at hne
              obtain ⟨⟨β, γ⟩, hmem, hprod_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmem, Finsupp.add_apply,
                hC_no1 β (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hprod_ne)),
                hA₁ γ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hprod_ne))]
            · have heq : G * MvPolynomial.X 1 - (C_cub * A₁ + MvPolynomial.X 1 * A₀) =
                  (G - (A₀ + MvPolynomial.X 1 * A₁)) * MvPolynomial.X 1 + A₁ * E_W := by
                simp only [C_cub, E_W]; ring
              rw [heq]
              exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hm) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self E_W))
          · refine ⟨A₀ * MvPolynomial.X a, A₁ * MvPolynomial.X a, ?_, ?_, ?_⟩
            · intro α hα
              have hne : (show MvPolynomial (Fin (k' + 2)) S_base from A₀ * MvPolynomial.X a).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
              rw [MvPolynomial.coeff_mul_X'] at hne
              split_ifs at hne with hle
              · have h1 := hA₀ (α - Finsupp.single a 1) (MvPolynomial.mem_support_iff.mpr hne)
                have : (α - Finsupp.single a 1 : Fin (k' + 2) →₀ ℕ) 1 = α 1 := by
                  simp [Finsupp.tsub_apply, Finsupp.single_apply, ha]
                omega
              · exact absurd rfl hne
            · intro α hα
              have hne : (show MvPolynomial (Fin (k' + 2)) S_base from A₁ * MvPolynomial.X a).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
              rw [MvPolynomial.coeff_mul_X'] at hne
              split_ifs at hne with hle
              · have h1 := hA₁ (α - Finsupp.single a 1) (MvPolynomial.mem_support_iff.mpr hne)
                have : (α - Finsupp.single a 1 : Fin (k' + 2) →₀ ℕ) 1 = α 1 := by
                  simp [Finsupp.tsub_apply, Finsupp.single_apply, ha]
                omega
              · exact absurd rfl hne
            · have : G * MvPolynomial.X a - (A₀ * MvPolynomial.X a + MvPolynomial.X 1 * (A₁ * MvPolynomial.X a)) =
                  (G - (A₀ + MvPolynomial.X 1 * A₁)) * MvPolynomial.X a := by ring
              rw [this]; exact Ideal.mul_mem_right _ _ hm
      obtain ⟨A₀, A₁, hA₀, hA₁, hF_red⟩ := hred F
      have hπ_red0 : π_poly (A₀ + MvPolynomial.X 1 * A₁) = 0 := by
        have hdiff0 : π_poly (F - (A₀ + MvPolynomial.X 1 * A₁)) = 0 := by
          have hmem : F - (A₀ + MvPolynomial.X 1 * A₁) ∈ RingHom.ker π_poly := by
            have hle : Ideal.span {E_W} ≤ RingHom.ker π_poly := by
              rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hπ_EW
            exact hle hF_red
          exact hmem
        rw [map_sub, hF, zero_sub, neg_eq_zero] at hdiff0
        exact hdiff0
      -- Show `A₀ = 0` and `A₁ = 0` from `π_poly (A₀ + X 1 * A₁) = 0`!
      -- Define `toR_no1 : R_poly_S → R_poly_S`? Even simpler: compute `coeff d (π_poly G)` for `G` with `α 1 = 0`!
      have hno1_pq : ∀ G : R_poly_S, (∀ α ∈ G.support, α 1 = 0) →
          (∀ d : Fin m →₀ ℕ, ((π_poly G).coeff d).q = 0) ∧
          (π_poly G = 0 → G = 0) := by
        intro G hG
        -- Decompose `G` as a polynomial in `X 0` and the other variables: each monomial `C s * X 0 ^ a * ∏ X_{j+2}^b_j` maps to `⟨X^a, 0⟩ * ...`!
        -- In fact, we can directly compute `((π_poly G).coeff d).p.coeff n` = `(G.coeff α).coeff β`!
        let toExp : (Fin (k' + 2) →₀ ℕ) → (Q_aff →₀ ℕ) → (Fin m →₀ ℕ) := fun α β =>
          Finsupp.equivFunOnFinite.symm fun i : Fin m =>
            if h : i ∈ P_aff then α (eP.symm ⟨i, h⟩).succ.succ
            else β ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)⟩⟩
        have hmon_map : ∀ (α : Fin (k' + 2) →₀ ℕ) (β : Q_aff →₀ ℕ) (c : ℂ), α 1 = 0 →
            π_poly (MvPolynomial.monomial α (MvPolynomial.monomial β c)) =
              MvPolynomial.monomial (toExp α β) (⟨Polynomial.monomial (α 0) c, 0⟩ : W) := by
          intro α β c hα1
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
          have hC : π_poly (MvPolynomial.C (MvPolynomial.monomial β c)) =
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i =>
                if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) (WeierstrassCoordRing.ofBase A B c) := by
            rw [show π_poly (MvPolynomial.C _) = fromQ _ from MvPolynomial.eval₂Hom_C _ _ _]
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
            have hCc : fromQ (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) := hfromQ_C c
            rw [hCc, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            congr 1
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ Q_aff)]
            have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ Q_aff),
                (MvPolynomial.X i : R) ^ ((Finsupp.equivFunOnFinite.symm fun i => if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) i) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hnot : i ∉ Q_aff := (Finset.mem_filter.mp hi).2
                change (MvPolynomial.X i : R) ^ (if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) = 1
                rw [dite_eq_right hnot, pow_zero]
            rw [h1, mul_one]
            have hQeq : Finset.univ.filter (fun i : Fin m => i ∈ Q_aff) = Q_aff := by ext i; simp
            rw [hQeq, ← Finset.prod_coe_sort Q_aff]
            refine Finset.prod_congr rfl fun q _ => ?_
            rw [map_pow, show fromQ (MvPolynomial.X q) = MvPolynomial.X q.1 from MvPolynomial.eval₂Hom_X' _ _ _]
            change (MvPolynomial.X q.1 : R) ^ β q = (MvPolynomial.X q.1 : R) ^ (if h : q.1 ∈ Q_aff then β ⟨q.1, h⟩ else 0)
            rw [dite_eq_left q.2]
          rw [hC, Fin.prod_univ_succ, Fin.prod_univ_succ, show (Fin.succ 0 : Fin (k' + 2)) = 1 from rfl, hα1, pow_zero, map_one, one_mul]
          have hX0 : π_poly ((MvPolynomial.X 0 : R_poly_S) ^ α 0) =
              MvPolynomial.C (⟨Polynomial.X ^ α 0, 0⟩ : W) := by
            rw [map_pow, hπ_X0, ← map_pow]
            congr 1
            induction (α 0) with
            | zero => apply WeierstrassCoordRing.ext <;> rfl
            | succ n ih =>
              rw [pow_succ, ih, pow_succ]
              apply WeierstrassCoordRing.ext
              · change Polynomial.X ^ n * Polynomial.X + _ = Polynomial.X ^ n * Polynomial.X; simp
              · change Polynomial.X ^ n * 0 + 0 * Polynomial.X = 0; simp
          rw [hX0, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          have hcoeff_mul : (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) : R) *
              (MvPolynomial.C (⟨Polynomial.X ^ α 0, 0⟩ : W) : R) =
              (MvPolynomial.C (⟨Polynomial.monomial (α 0) c, 0⟩ : W) : R) := by
            rw [← map_mul]; congr 1; apply WeierstrassCoordRing.ext
            · change Polynomial.C c * Polynomial.X ^ α 0 + _ = Polynomial.monomial (α 0) c
              rw [Polynomial.C_mul_X_pow_eq_monomial]; simp
            · change Polynomial.C c * 0 + 0 * Polynomial.X ^ α 0 = 0; simp
          have hP_prod : ∏ j : Fin k', π_poly ((MvPolynomial.X j.succ.succ : R_poly_S) ^ α j.succ.succ) =
              ∏ i ∈ P_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i) := by
            rw [← Finset.prod_coe_sort P_aff]
            refine (Fintype.prod_equiv eP _ _ fun j => ?_)
            rw [map_pow, hπ_Xj j]
            change (MvPolynomial.X (eP j).1 : R) ^ α j.succ.succ = (MvPolynomial.X (eP j).1 : R) ^ (if h : (eP j).1 ∈ P_aff then α (eP.symm ⟨(eP j).1, h⟩).succ.succ else _)
            rw [dite_eq_left (eP j).2, Equiv.symm_apply_apply]
          have hQ_prod : (∏ i : Fin m, (MvPolynomial.X i : R) ^ ((Finsupp.equivFunOnFinite.symm fun i => if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) i)) =
              ∏ i ∈ Q_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ Q_aff)]
            have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i ∉ Q_aff),
                (MvPolynomial.X i : R) ^ ((Finsupp.equivFunOnFinite.symm fun i => if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) i) = 1 :=
              Finset.prod_eq_one fun i hi => by
                change (MvPolynomial.X i : R) ^ (if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) = 1
                rw [dite_eq_right (Finset.mem_filter.mp hi).2, pow_zero]
            rw [h1, mul_one]
            have hQeq : Finset.univ.filter (fun i : Fin m => i ∈ Q_aff) = Q_aff := by ext i; simp
            rw [hQeq]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi_notP : i ∉ P_aff := fun hp => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hp).2
            change (MvPolynomial.X i : R) ^ (if h : i ∈ Q_aff then β ⟨i, h⟩ else 0) =
              (MvPolynomial.X i : R) ^ (if h : i ∈ P_aff then _ else β _)
            rw [dite_eq_left hi, dite_eq_right hi_notP]
          have hPQ_split : ∏ i : Fin m, (MvPolynomial.X i : R) ^ ((toExp α β) i) =
              (∏ i ∈ P_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i)) *
              (∏ i ∈ Q_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.succ ∈ pivSet)]
          rw [hP_prod, hQ_prod, hPQ_split]
          calc MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) *
                (∏ i ∈ Q_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i)) *
                (MvPolynomial.C (⟨Polynomial.X ^ α 0, 0⟩ : W) *
                  ∏ i ∈ P_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i))
              = (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) *
                  MvPolynomial.C (⟨Polynomial.X ^ α 0, 0⟩ : W)) *
                ((∏ i ∈ P_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i)) *
                  ∏ i ∈ Q_aff, (MvPolynomial.X i : R) ^ ((toExp α β) i)) := by ring
            _ = _ := by rw [hcoeff_mul]
        have hG_expand : π_poly G = ∑ α ∈ G.support, ∑ β ∈ (G.coeff α).support,
            MvPolynomial.monomial (toExp α β) (⟨Polynomial.monomial (α 0) ((G.coeff α).coeff β), 0⟩ : W) := by
          conv_lhs => rw [G.as_sum, map_sum]
          refine Finset.sum_congr rfl fun α hα => ?_
          conv_lhs => rw [(G.coeff α).as_sum, map_sum (MvPolynomial.monomial α), map_sum]
          refine Finset.sum_congr rfl fun β _ => hmon_map α β ((G.coeff α).coeff β) (hG α hα)
        constructor
        · intro d
          rw [hG_expand, MvPolynomial.coeff_sum]
          have hsum_q : ∀ (s : Finset (Fin (k' + 2) →₀ ℕ)) (f : (Fin (k' + 2) →₀ ℕ) → W),
              (∀ x ∈ s, (f x).q = 0) → (∑ x ∈ s, f x).q = 0 := by
            intro s f hf
            induction s using Finset.induction with
            | empty => rfl
            | insert x s hx ih =>
              rw [Finset.sum_insert hx]
              change (f x).q + (∑ y ∈ s, f y).q = 0
              rw [hf x (Finset.mem_insert_self x s), ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)), add_zero]
          refine hsum_q _ _ fun α _ => ?_
          rw [MvPolynomial.coeff_sum]
          have hsum_q2 : ∀ (s : Finset (Q_aff →₀ ℕ)) (f : (Q_aff →₀ ℕ) → W),
              (∀ x ∈ s, (f x).q = 0) → (∑ x ∈ s, f x).q = 0 := by
            intro s f hf
            induction s using Finset.induction with
            | empty => rfl
            | insert x s hx ih =>
              rw [Finset.sum_insert hx]
              change (f x).q + (∑ y ∈ s, f y).q = 0
              rw [hf x (Finset.mem_insert_self x s), ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)), add_zero]
          refine hsum_q2 _ _ fun β _ => ?_
          rw [MvPolynomial.coeff_monomial]; split_ifs <;> rfl
        · intro hG0
          ext α β
          simp only [MvPolynomial.coeff_zero]; change (G.coeff α).coeff β = 0
          by_contra hc_ne
          have hα_supp : α ∈ G.support := MvPolynomial.mem_support_iff.mpr fun h0 => hc_ne (by rw [h0]; simp)
          have hβ_supp : β ∈ (G.coeff α).support := MvPolynomial.mem_support_iff.mpr hc_ne
          have hd0 : ((π_poly G).coeff (toExp α β)).p.coeff (α 0) = 0 := by rw [hG0]; simp
          rw [hG_expand, MvPolynomial.coeff_sum] at hd0
          have hp_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → W), (∑ x ∈ s, f x).p = ∑ x ∈ s, (f x).p := by
            intro ι s f; induction s using Finset.induction with
            | empty => rfl
            | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; change (f x).p + (∑ y ∈ s, f y).p = _; rw [ih]
          rw [hp_sum G.support (fun α' => (∑ β' ∈ (G.coeff α').support, MvPolynomial.monomial (toExp α' β') (⟨Polynomial.monomial (α' 0) ((G.coeff α').coeff β'), 0⟩ : W)).coeff (toExp α β)), Polynomial.finsetSum_coeff] at hd0
          have hsingle : ∑ α' ∈ G.support,
              ((∑ β' ∈ (G.coeff α').support,
                MvPolynomial.monomial (toExp α' β') (⟨Polynomial.monomial (α' 0) ((G.coeff α').coeff β'), 0⟩ : W)).coeff (toExp α β)).p.coeff (α 0) =
              (G.coeff α).coeff β := by
            rw [Finset.sum_eq_single α]
            · rw [MvPolynomial.coeff_sum, hp_sum, Polynomial.finsetSum_coeff]
              rw [Finset.sum_eq_single β]
              · simp [MvPolynomial.coeff_monomial]
              · intro β' _ hβ'β
                have hne : toExp α β' ≠ toExp α β := by
                  intro heq; apply hβ'β; ext q
                  have hq := congrArg (fun (g : Fin m →₀ ℕ) => g q.1) heq
                  have hnotP : q.1 ∉ P_aff := fun hp => (Finset.mem_filter.mp q.2).2 (Finset.mem_filter.mp hp).2
                  change (if h : q.1 ∈ P_aff then _ else β' _) = (if h : q.1 ∈ P_aff then _ else β _) at hq
                  rw [dite_eq_right hnotP, dite_eq_right hnotP] at hq; exact hq
                rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
              · intro h; exact absurd hβ_supp h
            · intro α' hα' hα'α
              rw [MvPolynomial.coeff_sum, hp_sum, Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun β' _ => ?_
              by_cases hte : toExp α' β' = toExp α β
              · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd hte h)]
                have h0_ne : α' 0 ≠ α 0 := by
                  intro h0eq; apply hα'α; ext a
                  refine Fin.cases h0eq (fun b => Fin.cases (by change α' 1 = α 1; rw [hG α' hα', hG α hα_supp]) (fun j => ?_) b) a
                  have hj := congrArg (fun (g : Fin m →₀ ℕ) => g (eP j).1) hte
                  change (if h : (eP j).1 ∈ P_aff then α' (eP.symm ⟨(eP j).1, h⟩).succ.succ else _) =
                    (if h : (eP j).1 ∈ P_aff then α (eP.symm ⟨(eP j).1, h⟩).succ.succ else _) at hj
                  rw [dite_eq_left (eP j).2, dite_eq_left (eP j).2, Equiv.symm_apply_apply] at hj
                  exact hj
                simp [Polynomial.coeff_monomial, h0_ne]
              · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hte)]; simp
            · intro h; exact absurd hα_supp h
          rw [hsingle] at hd0
          exact hc_ne hd0
      have hπA0_q : ∀ d, ((π_poly A₀).coeff d).q = 0 := (hno1_pq A₀ hA₀).1
      have hπA1_q : ∀ d, ((π_poly A₁).coeff d).q = 0 := (hno1_pq A₁ hA₁).1
      have hπA0_0 : π_poly A₀ = 0 := by
        apply MvPolynomial.ext; intro d
        have hd := congrArg (fun p : R => p.coeff d) hπ_red0
        rw [map_add, map_mul, MvPolynomial.coeff_add,
          hπ_X1,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hd
        apply WeierstrassCoordRing.ext
        · have hp := congrArg WeierstrassCoordRing.p hd
          simp only [WeierstrassCoordRing.add_p, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.yGen,
            hπA1_q d, zero_mul, mul_zero, add_zero] at hp
          simpa using hp
        · exact hπA0_q d
      have hπA1_0 : π_poly A₁ = 0 := by
        apply MvPolynomial.ext; intro d
        have hd := congrArg (fun p : R => p.coeff d) hπ_red0
        rw [map_add, map_mul, MvPolynomial.coeff_add,
          hπ_X1,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hd
        apply WeierstrassCoordRing.ext
        · have hq := congrArg WeierstrassCoordRing.q hd
          change ((π_poly A₀).coeff d).q + (0 * ((π_poly A₁).coeff d).q + 1 * ((π_poly A₁).coeff d).p) = 0 at hq
          rw [hπA0_q d] at hq; simpa using hq
        · exact hπA1_q d
      have hA0_0 : A₀ = 0 := (hno1_pq A₀ hA₀).2 hπA0_0
      have hA1_0 : A₁ = 0 := (hno1_pq A₁ hA₁).2 hπA1_0
      rw [hA0_0, hA1_0, mul_zero, add_zero, sub_zero] at hF_red
      exact hF_red
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hπ_EW
  -- Pull back `Z` and `I` along `π_poly`!
  let Z_poly : Ideal R_poly_S := Z.comap π_poly
  haveI : Z_poly.IsPrime := Ideal.IsPrime.comap π_poly
  let I_lift : Ideal R_poly_S := Ideal.span (liftPoly '' G_I)
  have hI_poly_eq : I.comap π_poly = Ideal.span {E_W} ⊔ I_lift := by
    apply le_antisymm
    · intro F hF
      rw [Ideal.mem_comap, hI_span] at hF
      -- `π_poly F ∈ Ideal.span G_I`, so `π_poly F = ∑ r_t * g_t`, lift to `I_lift`, difference is in `ker π_poly = (E_W)`!
      have hlift_mem : ∀ y ∈ Ideal.span G_I, ∃ H ∈ I_lift, π_poly H = y := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro g hg; exact ⟨liftPoly g, Ideal.subset_span ⟨g, hg, rfl⟩, hπ_liftPoly g⟩
        · exact ⟨0, I_lift.zero_mem, map_zero _⟩
        · rintro x y _ _ ⟨Hx, hHx, hx⟩ ⟨Hy, hHy, hy⟩
          exact ⟨Hx + Hy, I_lift.add_mem hHx hHy, by rw [map_add, hx, hy]⟩
        · rintro r x _ ⟨Hx, hHx, hx⟩
          exact ⟨liftPoly r * Hx, Ideal.mul_mem_left I_lift _ hHx, by rw [map_mul, hπ_liftPoly, hx]; rfl⟩
      obtain ⟨H, hH_mem, hπH⟩ := hlift_mem (π_poly F) hF
      have hdiff : F - H ∈ Ideal.span {E_W} := by
        rw [← hker_π, RingHom.mem_ker, map_sub, hπH, sub_self]
      have : F = (F - H) + H := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff) (Ideal.mem_sup_right hH_mem)
    · refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hπ_EW]; exact I.zero_mem
      · rw [Ideal.span_le]
        rintro _ ⟨f, hf, rfl⟩
        change π_poly (liftPoly f) ∈ I; rw [hπ_liftPoly, hI_span]; exact Ideal.subset_span hf
  have hZ_poly_min : Z_poly ∈ (Ideal.span {E_W} ⊔ I_lift).minimalPrimes := by
    rw [← hI_poly_eq]
    refine ⟨⟨inferInstance, Ideal.comap_mono hZ_min.1.2⟩, ?_⟩
    intro P ⟨hP_prime, hI_le_P⟩ hP_le_Z
    haveI := hP_prime
    have hker_le : RingHom.ker π_poly ≤ P := by
      rw [hker_π]; exact le_trans (by rw [hI_poly_eq]; exact le_sup_left) hI_le_P
    have hP_map_prime : (P.map π_poly).IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : R_poly_S) ∈ P := by
          have : π_poly 1 ∈ P.map π_poly := by rw [htop]; trivial
          have hmem : ∀ y ∈ P.map π_poly, ∀ x : R_poly_S, π_poly x = y → x ∈ P := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨p, hp, rfl⟩ x hx
              have hdiff : x - p ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, hx, sub_self]
              have : x = (x - p) + p := by ring
              rw [this]; exact P.add_mem (hker_le hdiff) hp
            · intro x hx; exact hker_le (by rw [RingHom.mem_ker]; exact hx)
            · rintro y₁ y₂ _ _ h₁ h₂ x hx
              obtain ⟨x₁, hx₁⟩ := hπ_surj y₁
              obtain ⟨x₂, hx₂⟩ := hπ_surj y₂
              have hdiff : x - (x₁ + x₂) ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_add, hx, hx₁, hx₂, sub_self]
              have : x = (x - (x₁ + x₂)) + (x₁ + x₂) := by ring
              rw [this]; exact P.add_mem (hker_le hdiff) (P.add_mem (h₁ x₁ hx₁) (h₂ x₂ hx₂))
            · rintro r y _ hy x hx
              obtain ⟨rx, hrx⟩ := hπ_surj r
              obtain ⟨yx, hyx⟩ := hπ_surj y
              have hdiff : x - rx * yx ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_mul, hx, hrx, hyx, smul_eq_mul, sub_self]
              have : x = (x - rx * yx) + rx * yx := by ring
              rw [this]; exact P.add_mem (hker_le hdiff) (Ideal.mul_mem_left P rx (hy yx hyx))
          exact hmem (π_poly 1) this 1 rfl
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      · intro a b hab
        obtain ⟨xa, rfl⟩ := hπ_surj a
        obtain ⟨xb, rfl⟩ := hπ_surj b
        have hmem : ∀ y ∈ P.map π_poly, ∀ x : R_poly_S, π_poly x = y → x ∈ P := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨p, hp, rfl⟩ x hx
            have hdiff : x - p ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, hx, sub_self]
            have : x = (x - p) + p := by ring
            rw [this]; exact P.add_mem (hker_le hdiff) hp
          · intro x hx; exact hker_le (by rw [RingHom.mem_ker]; exact hx)
          · rintro y₁ y₂ _ _ h₁ h₂ x hx
            obtain ⟨x₁, hx₁⟩ := hπ_surj y₁
            obtain ⟨x₂, hx₂⟩ := hπ_surj y₂
            have hdiff : x - (x₁ + x₂) ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_add, hx, hx₁, hx₂, sub_self]
            have : x = (x - (x₁ + x₂)) + (x₁ + x₂) := by ring
            rw [this]; exact P.add_mem (hker_le hdiff) (P.add_mem (h₁ x₁ hx₁) (h₂ x₂ hx₂))
          · rintro r y _ hy x hx
            obtain ⟨rx, hrx⟩ := hπ_surj r
            obtain ⟨yx, hyx⟩ := hπ_surj y
            have hdiff : x - rx * yx ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_mul, hx, hrx, hyx, smul_eq_mul, sub_self]
            have : x = (x - rx * yx) + rx * yx := by ring
            rw [this]; exact P.add_mem (hker_le hdiff) (Ideal.mul_mem_left P rx (hy yx hyx))
        have hmulP : xa * xb ∈ P := hmem _ hab (xa * xb) (map_mul π_poly xa xb)
        rcases hP_prime.mem_or_mem hmulP with ha | hb
        · exact Or.inl (Ideal.mem_map_of_mem π_poly ha)
        · exact Or.inr (Ideal.mem_map_of_mem π_poly hb)
    have hI_le_Pm : I ≤ P.map π_poly := by
      intro f hf
      have : liftPoly f ∈ P := hI_le_P (by rw [Ideal.mem_comap, hπ_liftPoly]; exact hf)
      rw [← hπ_liftPoly f]; exact Ideal.mem_map_of_mem π_poly this
    have hPm_le_Z : P.map π_poly ≤ Z := Ideal.map_le_iff_le_comap.mpr hP_le_Z
    have hZ_le_Pm := hZ_min.2 ⟨hP_map_prime, hI_le_Pm⟩ hPm_le_Z
    intro x hx
    have hπx : π_poly x ∈ P.map π_poly := hZ_le_Pm hx
    have hmem : ∀ y ∈ P.map π_poly, ∀ w : R_poly_S, π_poly w = y → w ∈ P := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨p, hp, rfl⟩ w hw
        have hdiff : w - p ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, hw, sub_self]
        have : w = (w - p) + p := by ring
        rw [this]; exact P.add_mem (hker_le hdiff) hp
      · intro w hw; exact hker_le (by rw [RingHom.mem_ker]; exact hw)
      · rintro y₁ y₂ _ _ h₁ h₂ w hw
        obtain ⟨x₁, hx₁⟩ := hπ_surj y₁
        obtain ⟨x₂, hx₂⟩ := hπ_surj y₂
        have hdiff : w - (x₁ + x₂) ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_add, hw, hx₁, hx₂, sub_self]
        have : w = (w - (x₁ + x₂)) + (x₁ + x₂) := by ring
        rw [this]; exact P.add_mem (hker_le hdiff) (P.add_mem (h₁ x₁ hx₁) (h₂ x₂ hx₂))
      · rintro r y _ hy w hw
        obtain ⟨rx, hrx⟩ := hπ_surj r
        obtain ⟨yx, hyx⟩ := hπ_surj y
        have hdiff : w - rx * yx ∈ RingHom.ker π_poly := by rw [RingHom.mem_ker, map_sub, map_mul, hw, hrx, hyx, smul_eq_mul, sub_self]
        have : w = (w - rx * yx) + rx * yx := by ring
        rw [this]; exact P.add_mem (hker_le hdiff) (Ideal.mul_mem_left P rx (hy yx hyx))
    exact hmem _ hπx x rfl
  -- Step 1: `Z_poly ∩ S_base = ⊥`!
  have hZ_poly_base : Z_poly.comap MvPolynomial.C = ⊥ := by
    rw [eq_bot_iff]; intro s hs; rw [Ideal.mem_bot]; by_contra hs_ne
    have hex : ∃ d : ℕ, ∃ s₀ : S_base, s₀ ∈ Z_poly.comap MvPolynomial.C ∧ s₀ ≠ 0 ∧ s₀.totalDegree = d :=
      ⟨s.totalDegree, s, hs, hs_ne, rfl⟩
    let d_min := Nat.find hex
    obtain ⟨s₀, hs₀_mem, hs₀_ne, hs₀_deg⟩ := Nat.find_spec hex
    have hfromQ_memZ : ∀ t : S_base, t ∈ Z_poly.comap MvPolynomial.C ↔ fromQ t ∈ Z := fun t => by
      simp only [Ideal.mem_comap, Z_poly]
      change π_poly (MvPolynomial.C t) ∈ Z ↔ fromQ t ∈ Z
      rw [show π_poly (MvPolynomial.C t) = fromQ t from MvPolynomial.eval₂Hom_C _ _ _]
    by_cases hd0 : d_min = 0
    · have hs₀0 : s₀.totalDegree = 0 := hs₀_deg.trans hd0
      let c := s₀.coeff 0
      have hs₀_eq : s₀ = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hs₀0
      have hc_ne : c ≠ 0 := fun h => hs₀_ne (by rw [hs₀_eq, h, map_zero])
      have hc_Z : MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∈ Z := by
        have h1 := (hfromQ_memZ s₀).mp hs₀_mem
        rw [hs₀_eq] at h1
        rwa [hfromQ_C c] at h1
      have h0K : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hc_Z, map_zero]
      have hcomm : toK (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = algebraMap ℂ K_Z c := toK.commutes c
      rw [hcomm] at h0K
      exact hc_ne ((algebraMap ℂ K_Z).injective (by rw [h0K, map_zero]))
    · have hd_pos : 0 < s₀.totalDegree := by omega
      obtain ⟨α, hα_mem, hα_sum⟩ : ∃ α ∈ s₀.support, α.sum (fun _ c => c) = s₀.totalDegree := by
        unfold MvPolynomial.totalDegree
        obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup s₀.support (MvPolynomial.support_nonempty.mpr hs₀_ne) (fun s => s.sum fun _ c => c)
        exact ⟨α, hα, hmax.symm⟩
      have hex_q : ∃ q : Q_aff, 0 < α q := by
        by_contra h; push Not at h
        have h0 : α.sum (fun _ c => c) = 0 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_eq_zero fun q _ => Nat.le_zero.mp (h q)
        omega
      obtain ⟨q, hq_pos⟩ := hex_q
      have hq_not_piv : q.1.succ ∉ pivSet := (Finset.mem_filter.mp q.2).2
      obtain ⟨v, hv_orth, hv_free⟩ := exists_orth_free_col hRREF q.1.succ hq_not_piv
      have horth_J : ∀ r : Fin n_g, ∑ a : Fin (m + 1), toK (ringJacobian g r a) * v a = 0 := by
        intro r
        have hmem : ((ringJacobian g).map toK.toRingHom) r ∈ Submodule.span K_Z (Set.range M_Z) := by
          rw [hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun (R := K_Z) (v := (M_Z : Fin k → Fin (m + 1) → K_Z))] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hrow : ∀ a, toK (ringJacobian g r a) = ∑ t : Fin k, c t * M_Z t a := by
          intro a; have := congrFun hc a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at this
          exact this.symm
        have hstep1 : ∑ a : Fin (m + 1), toK (ringJacobian g r a) * v a =
            ∑ a : Fin (m + 1), ∑ t : Fin k, c t * (M_Z t a * v a) :=
          Finset.sum_congr rfl fun a _ => by rw [hrow a, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
        rw [hstep1, Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ => by rw [← Finset.mul_sum, hv_orth t, mul_zero]
      obtain ⟨Dq, hDq⟩ := exists_deriv_KZ_of_orth Z g hg_span v horth_J
      have hDq_fromQ : ∀ t : S_base, Dq (toK (fromQ t)) = toK (fromQ (MvPolynomial.pderiv q t)) := by
        intro t
        have hdelta0 : deltaCoeff (fromQ t) = 0 := by
          induction t using MvPolynomial.induction_on with
          | C c =>
            rw [hfromQ_C c, deltaCoeff_C, WeierstrassCoordRing.delta_ofBase, map_zero]
          | add t₁ t₂ h₁ h₂ => rw [map_add, deltaCoeff_add, h₁, h₂, add_zero]
          | mul_X t q' ht =>
            rw [map_mul, deltaCoeff_mul, ht, zero_mul, zero_add,
              show fromQ (MvPolynomial.X q') = MvPolynomial.X q'.1 from MvPolynomial.eval₂Hom_X' _ _ _,
              deltaCoeff_X, mul_zero]
        have hpderiv_fromQ : ∀ i : Fin m, MvPolynomial.pderiv i (fromQ t) =
            if h : i ∈ Q_aff then fromQ (MvPolynomial.pderiv ⟨i, h⟩ t) else 0 := by
          intro i; clear hdelta0
          induction t using MvPolynomial.induction_on with
          | C c =>
            rw [hfromQ_C c, MvPolynomial.pderiv_C]; split_ifs <;> simp
          | add t₁ t₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
            split_ifs with h
            · rw [map_add, map_add]
            · rw [add_zero]
          | mul_X t q' ht =>
            have hXq' : fromQ (MvPolynomial.X q') = MvPolynomial.X q'.1 := MvPolynomial.eval₂Hom_X' _ _ _
            rw [map_mul, hXq', MvPolynomial.pderiv_mul, ht, MvPolynomial.pderiv_X]
            split_ifs with h1
            · by_cases h2 : i = q'.1
              · have hqeq : q' = ⟨i, h1⟩ := Subtype.ext h2.symm
                subst hqeq; rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hXq']
                simp
              · have hqne : q' ≠ ⟨i, h1⟩ := fun h => h2 (congrArg Subtype.val h).symm
                rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hXq']
                simp [hqne, Ne.symm h2, Ne.symm hqne]
            · have h2 : i ≠ q'.1 := fun h => h1 (h ▸ q'.2)
              simp [Ne.symm h2]
        rw [hDq, hdelta0, map_zero, mul_zero, zero_add]
        rw [Finset.sum_eq_single q.1]
        · have hvq1 : v q.1.succ = 1 := by simpa using hv_free q.1.succ hq_not_piv
          rw [hvq1, one_mul, hpderiv_fromQ q.1, dite_eq_left q.2]
        · intro i _ hiq
          by_cases hiQ : i ∈ Q_aff
          · have hi_not : i.succ ∉ pivSet := (Finset.mem_filter.mp hiQ).2
            have hvi0 : v i.succ = 0 := by
              have := hv_free i.succ hi_not
              have hne : i.succ ≠ q.1.succ := fun h => hiq (Fin.succ_injective _ h)
              simpa [hne] using this
            rw [hvi0, zero_mul]
          · rw [hpderiv_fromQ i, dite_eq_right hiQ, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ q.1) h
      have hpds₀_mem : MvPolynomial.pderiv q s₀ ∈ Z_poly.comap MvPolynomial.C := by
        rw [hfromQ_memZ]
        have h0 : toK (fromQ (MvPolynomial.pderiv q s₀)) = 0 := by
          rw [← hDq_fromQ]
          have h0K : toK (fromQ s₀) = 0 := by
            change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z _) = 0
            rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ((hfromQ_memZ s₀).mp hs₀_mem), map_zero]
          rw [h0K, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact h0))
      have hpds₀_ne : MvPolynomial.pderiv q s₀ ≠ 0 := by
        intro h0
        let α' : Q_aff →₀ ℕ := α - Finsupp.single q 1
        have hc := congrArg (fun p => p.coeff α') h0
        rw [MvPolynomial.coeff_pderiv] at hc
        have hc0 : s₀.coeff (α' + Finsupp.single q 1) *
            ((α' q : ℂ) + 1) = 0 := by
          simpa [MvPolynomial.coeff_zero] using hc
        have hadd : α' + Finsupp.single q 1 = α := by
          ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hj
          · subst hj; omega
          · omega
        have hnat_eq : ((α' q : ℂ) + 1) = (α q : ℂ) := by
          simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same]; norm_cast; omega
        rw [hadd, hnat_eq] at hc0
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα_mem) (Nat.cast_ne_zero.mpr (by omega)) hc0
      have hpds₀_deg : (MvPolynomial.pderiv q s₀).totalDegree < d_min := by
        change (MvPolynomial.pderiv q s₀).totalDegree < Nat.find hex
        rw [← hs₀_deg]
        have hle : (MvPolynomial.pderiv q s₀).totalDegree ≤ s₀.totalDegree - 1 := by
          unfold MvPolynomial.totalDegree
          refine Finset.sup_le fun β hβ => ?_
          have hne : (MvPolynomial.pderiv q s₀).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
          rw [MvPolynomial.coeff_pderiv] at hne
          have hsupp : β + Finsupp.single q 1 ∈ s₀.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hsup := Finset.le_sup (f := fun s : Q_aff →₀ ℕ => s.sum fun _ c => c) hsupp
          have hsum_add : (β + Finsupp.single q 1).sum (fun _ c => c) = β.sum (fun _ c => c) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          omega
        omega
      exact Nat.find_min hex hpds₀_deg ⟨MvPolynomial.pderiv q s₀, hpds₀_mem, hpds₀_ne, rfl⟩
  -- Step 2: Embed `K_base = FractionRing S_base` into `K_Z`, prove `Algebra.IsAlgebraic K_base K_Z`,
  -- and deduce `Z_poly_base.IsMaximal`!
  let K_base := FractionRing S_base
  let ι : R_poly_S →+* MvPolynomial (Fin (k' + 2)) K_base := MvPolynomial.map (algebraMap S_base K_base)
  let Z_base : Ideal (MvPolynomial (Fin (k' + 2)) K_base) := Z_poly.map ι
  let I_lift_base : Ideal (MvPolynomial (Fin (k' + 2)) K_base) := I_lift.map ι
  haveI : Z_base.IsPrime := isPrime_map_fractionRing Z_poly hZ_poly_base
  have hZ_base_min : Z_base ∈ (Ideal.span {ι E_W} ⊔ I_lift_base).minimalPrimes := by
    have hsup : (Ideal.span {E_W} ⊔ I_lift).map ι = Ideal.span {ι E_W} ⊔ I_lift_base := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    rw [← hsup]
    exact minimalPrimes_map_fractionRing hZ_poly_base hZ_poly_min
  let sToKZ : S_base →+* K_Z := toK.toRingHom.comp fromQ
  have hsToKZ_inj : Function.Injective sToKZ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hmemZ : fromQ s ∈ Z := (Ideal.Quotient.eq_zero_iff_mem).mp
      (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact hs))
    have hmemS : s ∈ Z_poly.comap MvPolynomial.C := by
      simp only [Ideal.mem_comap, Z_poly]
      change π_poly (MvPolynomial.C s) ∈ Z
      rwa [show π_poly (MvPolynomial.C s) = fromQ s from MvPolynomial.eval₂Hom_C _ _ _]
    rw [hZ_poly_base, Ideal.mem_bot] at hmemS
    exact hmemS
  let kBaseToKZ : K_base →+* K_Z :=
    IsLocalization.lift (M := nonZeroDivisors S_base) (g := sToKZ) (fun s =>
      isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero s.2 (hsToKZ_inj (by rw [h0, map_zero])))
  letI : Algebra K_base K_Z := kBaseToKZ.toAlgebra
  haveI : IsScalarTower ℂ K_base K_Z := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ K_Z c = kBaseToKZ (algebraMap ℂ K_base c)
    rw [IsScalarTower.algebraMap_apply ℂ S_base K_base]
    have halgS : algebraMap ℂ S_base c = MvPolynomial.C c := rfl
    rw [halgS]
    change algebraMap ℂ K_Z c = kBaseToKZ (algebraMap S_base K_base (MvPolynomial.C c))
    rw [IsLocalization.lift_eq]
    change algebraMap ℂ K_Z c = toK (fromQ (MvPolynomial.C c))
    rw [hfromQ_C c]
    exact (toK.commutes c).symm
  have halg_KZ : Algebra.IsAlgebraic K_base K_Z := by
    constructor; intro u
    let S_gens : Finset K_Z :=
      insert (toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B)))
        (insert (toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)))
          (Finset.univ.image fun i : Fin m => toK (MvPolynomial.X i)))
    have hS_top_C : IntermediateField.adjoin ℂ (S_gens : Set K_Z) = ⊤ := adjoin_gens_eq_top_KZ Z
    have hS_top_Kbase : IntermediateField.adjoin K_base (S_gens : Set K_Z) = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hz : z ∈ IntermediateField.adjoin ℂ (S_gens : Set K_Z) := by rw [hS_top_C]; trivial
      have hle : IntermediateField.adjoin ℂ (S_gens : Set K_Z) ≤
          (IntermediateField.adjoin K_base (S_gens : Set K_Z)).restrictScalars ℂ := by
        rw [IntermediateField.adjoin_le_iff]
        intro s hs; exact IntermediateField.subset_adjoin K_base (S_gens : Set K_Z) hs
      exact hle hz
    refine isAlgebraic_of_forall_deriv_zero (F := K_base) S_gens hS_top_Kbase ?_
    intro D hD_Kbase
    obtain ⟨v, hform, horth⟩ := deriv_KZ_frame_decomp hΔ g hg_span D
    have hD_fromQ : ∀ s : S_base, D (toK (fromQ s)) = 0 := by
      intro s
      have heq : toK (fromQ s) = algebraMap K_base K_Z (algebraMap S_base K_base s) := by
        change sToKZ s = kBaseToKZ (algebraMap S_base K_base s)
        exact (IsLocalization.lift_eq _ s).symm
      rw [heq]; exact hD_Kbase _
    have hv_free : ∀ j : Fin (m + 1), j ∉ pivSet → v j = 0 := by
      intro j hj
      refine Fin.cases (fun h => absurd h0_piv h) (fun i hi => ?_) j hj
      have hiQ : i ∈ Q_aff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hXi0 : D (toK (MvPolynomial.X i)) = 0 := by
        have h1 := hD_fromQ (MvPolynomial.X ⟨i, hiQ⟩)
        rwa [show fromQ (MvPolynomial.X ⟨i, hiQ⟩) = MvPolynomial.X i from MvPolynomial.eval₂Hom_X' _ _ _] at h1
      rw [hform] at hXi0
      simp only [deltaCoeff_X, map_zero, mul_zero, zero_add, MvPolynomial.pderiv_X] at hXi0
      rw [Finset.sum_eq_single i] at hXi0
      · simpa using hXi0
      · intro i' _ hi'i; simp [Pi.single_eq_of_ne (Ne.symm hi'i)]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv_all : ∀ a : Fin (m + 1), v a = 0 := by
      intro a
      by_cases ha : a ∈ pivSet
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
        have hMr_mem : M_Z r ∈ Submodule.span K_Z (Set.range ((ringJacobian g).map toK.toRingHom)) := by
          rw [← hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
        have h0 := horth (M_Z r) hMr_mem
        rw [Finset.sum_eq_single (piv r)] at h0
        · rw [hRREF.pivot_one r, one_mul] at h0; exact h0
        · intro b _ hbpiv
          by_cases hb : b ∈ pivSet
          · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hb
            have hne : r' ≠ r := fun h => hbpiv (by rw [h])
            rw [hRREF.pivot_col_zero r r' hne.symm, zero_mul]
          · rw [hv_free b hb, mul_zero]
        · intro h; exact absurd (Finset.mem_univ (piv r)) h
      · exact hv_free a ha
    obtain ⟨⟨a_u, b_u⟩, hu_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ Z)) u
    dsimp only at hu_eq
    obtain ⟨fa, hfa⟩ := Ideal.Quotient.mk_surjective a_u
    obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b_u.1
    have hDfa : D (toK fa) = 0 := by rw [hform]; simp [hv_all]
    have hDfb : D (toK fb) = 0 := by rw [hform]; simp [hv_all]
    have hfb_ne : toK fb ≠ 0 := by
      intro h0
      have hb0 : b_u.1 = 0 := by rw [← hfb]; exact IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact h0)
      exact nonZeroDivisors.ne_zero b_u.2 hb0
    have hspec : toK fb * u = toK fa := by
      rw [← hu_eq]
      change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z fb) * IsLocalization.mk' K_Z a_u b_u =
        algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z fa)
      rw [hfb, hfa, IsLocalization.mk'_spec']
    have hDspec := congrArg D hspec
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDfa, hDfb, mul_zero, add_zero] at hDspec
    exact (mul_eq_zero.mp hDspec).resolve_left hfb_ne
  -- Step 3: `Z_base` is maximal and lies under `𝔪_ξ = ker (eval ξ)`!
  let ξ : Fin (k' + 2) → K_Z :=
    Fin.cons (toK (MvPolynomial.C (WeierstrassCoordRing.xGen A B)))
      (Fin.cons (toK (MvPolynomial.C (WeierstrassCoordRing.yGen A B)))
        (fun j : Fin k' => toK (MvPolynomial.X (eP j).1)))
  let φ : MvPolynomial (Fin (k' + 2)) K_base →+* MvPolynomial (Fin (k' + 2)) K_Z :=
    MvPolynomial.map (algebraMap K_base K_Z)
  let ev_base : MvPolynomial (Fin (k' + 2)) K_base →ₐ[K_base] K_Z := MvPolynomial.aeval ξ
  have hev_base_ker : RingHom.ker ev_base.toRingHom = Z_base := by
    ext p
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    obtain ⟨s, hs_ne, p0, hp0⟩ := mvPoly_fractionRing_clear_denom p
    have hsK_ne : algebraMap K_base K_Z (algebraMap S_base K_base s) ≠ 0 := by
      intro h0
      have h1 : sToKZ s = 0 := by
        have := IsLocalization.lift_eq (M := nonZeroDivisors S_base) (S := K_base) (g := sToKZ) (fun t =>
          isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero t.2 (hsToKZ_inj (by rw [h, map_zero]))) s
        exact this.symm.trans h0
      exact hs_ne (hsToKZ_inj (by rw [h1, map_zero]))
    have hev_ι : ∀ q : R_poly_S, ev_base (ι q) = toK (π_poly q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C t =>
        dsimp only [ι, ev_base]
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C,
          show π_poly (MvPolynomial.C t) = fromQ t from MvPolynomial.eval₂Hom_C _ _ _]
        exact IsLocalization.lift_eq _ t
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X q a hq =>
        have hXa : ev_base (ι (MvPolynomial.X a)) = toK (π_poly (MvPolynomial.X a)) := by
          dsimp only [ι, ev_base]
          rw [MvPolynomial.map_X, MvPolynomial.aeval_X,
            show π_poly (MvPolynomial.X a) = varMap a from MvPolynomial.eval₂Hom_X' _ _ _]
          refine Fin.cases rfl (fun b => Fin.cases rfl (fun j => rfl) b) a
        rw [map_mul, map_mul, map_mul, map_mul, hq, hXa]
    have hmul_ev : algebraMap K_base K_Z (algebraMap S_base K_base s) * ev_base p = toK (π_poly p0) := by
      have := congrArg ev_base hp0
      rw [map_mul, MvPolynomial.aeval_C, hev_ι] at this
      exact this
    constructor
    · intro hp0_ev
      rw [hp0_ev, mul_zero] at hmul_ev
      have hp0_Z : π_poly p0 ∈ Z := (Ideal.Quotient.eq_zero_iff_mem).mp
        (IsFractionRing.injective (R ⧸ Z) K_Z (by rw [map_zero]; exact hmul_ev.symm))
      have h1 : MvPolynomial.C (algebraMap S_base K_base s) * p ∈ Z_base := by
        rw [hp0]; exact Ideal.mem_map_of_mem ι hp0_Z
      have hs_inv_ne : algebraMap S_base K_base s ≠ 0 := fun h =>
        hs_ne (IsFractionRing.injective S_base K_base (by rw [h, map_zero]))
      have h2 := Ideal.mul_mem_left Z_base (MvPolynomial.C (algebraMap S_base K_base s)⁻¹) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs_inv_ne, map_one, one_mul] at h2
    · intro hp_Zbase
      have hp0_Zp : p0 ∈ Z_poly := by
        rw [← comap_map_fractionRing_eq Z_poly hZ_poly_base, Ideal.mem_comap, ← hp0]
        exact Ideal.mul_mem_left Z_base _ hp_Zbase
      have htoK0 : toK (π_poly p0) = 0 := by
        change algebraMap (R ⧸ Z) K_Z (Ideal.Quotient.mk Z (π_poly p0)) = 0
        have hp0_Z : π_poly p0 ∈ Z := hp0_Zp
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hp0_Z, map_zero]
      rw [htoK0] at hmul_ev
      exact (mul_eq_zero.mp hmul_ev).resolve_left hsK_ne
  have hZ_base_max : Z_base.IsMaximal := by
    let emb : (MvPolynomial (Fin (k' + 2)) K_base ⧸ Z_base) →ₐ[K_base] K_Z :=
      Ideal.Quotient.liftₐ Z_base ev_base (fun p hp => by rw [← hev_base_ker] at hp; exact hp)
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : p ∈ Z_base := by rw [← hev_base_ker]; exact hx
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
    exact isMaximal_of_injective_into_algebraic_field halg_KZ Z_base emb hemb_inj
  -- Step 4: Base change to `K_Z` & shift to `originIdeal K_Z (k' + 2)`!
  let 𝔪_ξ : Ideal (MvPolynomial (Fin (k' + 2)) K_Z) := RingHom.ker (MvPolynomial.eval ξ)
  haveI : 𝔪_ξ.IsMaximal := by
    dsimp only [𝔪_ξ]; rw [← comap_originIdeal_coordShiftEquiv ξ]
    have heq : (originIdeal K_Z (k' + 2)).comap (coordShiftEquiv ξ).toRingHom =
        (originIdeal K_Z (k' + 2)).map (coordShiftEquiv ξ).symm.toRingHom := by
      ext f; simp only [Ideal.mem_comap]
      constructor
      · intro hf; simpa using Ideal.mem_map_of_mem (coordShiftEquiv ξ).symm.toRingHom hf
      · intro hf
        have := Ideal.mem_map_of_mem (coordShiftEquiv ξ).toRingHom hf
        rw [Ideal.map_map] at this
        have hc : (coordShiftEquiv ξ).toRingHom.comp (coordShiftEquiv ξ).symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun y => (coordShiftEquiv ξ).apply_symm_apply y
        rw [hc, Ideal.map_id] at this; exact this
    rw [heq]
    haveI := originIdeal_isMaximal (K := K_Z) (k' + 2)
    exact Ideal.map_isMaximal_of_equiv (coordShiftEquiv ξ).symm.toRingEquiv
  have h𝔪_over : 𝔪_ξ.comap φ = Z_base := by
    ext p
    simp only [Ideal.mem_comap, 𝔪_ξ, RingHom.mem_ker, ← hev_base_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change MvPolynomial.eval ξ (MvPolynomial.map (algebraMap K_base K_Z) p) = 0 ↔ MvPolynomial.aeval ξ p = 0
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  let T := coordShiftEquiv ξ
  let E_orig : MvPolynomial (Fin (k' + 2)) K_Z := T (φ (ι E_W))
  let I_KZ : Ideal (MvPolynomial (Fin (k' + 2)) K_Z) := I_lift_base.map φ
  let I_orig : Ideal (MvPolynomial (Fin (k' + 2)) K_Z) := I_KZ.map T.toRingHom
  have hmin_orig : originIdeal K_Z (k' + 2) ∈ (Ideal.span {E_orig} ⊔ I_orig).minimalPrimes := by
    have hmin_KZ : 𝔪_ξ ∈ (Ideal.span {φ (ι E_W)} ⊔ I_KZ).minimalPrimes := by
      have hsup : (Ideal.span {ι E_W} ⊔ I_lift_base).map φ = Ideal.span {φ (ι E_W)} ⊔ I_KZ := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      rw [← hsup]
      exact minimalPrimes_map_of_isAlgebraic halg_KZ hZ_base_max hZ_base_min h𝔪_over
    have hsupT : (Ideal.span {φ (ι E_W)} ⊔ I_KZ).map T.toRingHom = Ideal.span {E_orig} ⊔ I_orig := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
    rw [← hsupT]
    refine ⟨⟨(originIdeal_isMaximal (K := K_Z) (k' + 2)).isPrime, ?_⟩, ?_⟩
    · rw [Ideal.map_le_iff_le_comap, comap_originIdeal_coordShiftEquiv]; exact hmin_KZ.1.2
    · intro P ⟨hP_prime, hIo_le_P⟩ hP_le_orig
      haveI := hP_prime
      have h1 : P.comap T.toRingHom ≤ 𝔪_ξ := by
        dsimp only [𝔪_ξ]; rw [← comap_originIdeal_coordShiftEquiv]; exact Ideal.comap_mono hP_le_orig
      have h2 : Ideal.span {φ (ι E_W)} ⊔ I_KZ ≤ P.comap T.toRingHom := Ideal.map_le_iff_le_comap.mp hIo_le_P
      have h3 := hmin_KZ.2 ⟨Ideal.IsPrime.comap _, h2⟩ h1
      have h4 : (originIdeal K_Z (k' + 2)).comap T.toRingHom ≤ P.comap T.toRingHom := by
        rw [comap_originIdeal_coordShiftEquiv]; exact h3
      intro f hf
      have := h4 (by simpa [Ideal.mem_comap] using hf : T.symm f ∈ (originIdeal K_Z (k' + 2)).comap T.toRingHom)
      simpa [Ideal.mem_comap] using this
  -- Check `E_orig ≠ 0` and its weighted degree `2 * α 0 + 3 * α 1 ≤ 6` and `α j.succ.succ = 0`!
  have hE_eq : E_orig = (MvPolynomial.X 1 + MvPolynomial.C (ξ 1)) ^ 2 -
      (MvPolynomial.X 0 + MvPolynomial.C (ξ 0)) ^ 3 -
      MvPolynomial.C (algebraMap ℂ K_Z A) * (MvPolynomial.X 0 + MvPolynomial.C (ξ 0)) -
      MvPolynomial.C (algebraMap ℂ K_Z B) := by
    have h1 : ∀ c : ℂ, algebraMap K_base K_Z (algebraMap S_base K_base (MvPolynomial.C c)) = algebraMap ℂ K_Z c := fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ K_base K_Z, IsScalarTower.algebraMap_apply ℂ S_base K_base]; rfl
    have hX0 : T (φ (ι (MvPolynomial.X 0))) = MvPolynomial.X 0 + MvPolynomial.C (ξ 0) := by
      change T (MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.X 0))) = _
      rw [MvPolynomial.map_X, MvPolynomial.map_X]; simp [T, coordShiftEquiv]
    have hX1 : T (φ (ι (MvPolynomial.X 1))) = MvPolynomial.X 1 + MvPolynomial.C (ξ 1) := by
      change T (MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.X 1))) = _
      rw [MvPolynomial.map_X, MvPolynomial.map_X]; simp [T, coordShiftEquiv]
    have hCA : T (φ (ι (MvPolynomial.C (MvPolynomial.C A)))) = MvPolynomial.C (algebraMap ℂ K_Z A) := by
      change T (MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.C (MvPolynomial.C A)))) = _
      rw [MvPolynomial.map_C, MvPolynomial.map_C, h1 A]; exact T.commutes _
    have hCB : T (φ (ι (MvPolynomial.C (MvPolynomial.C B)))) = MvPolynomial.C (algebraMap ℂ K_Z B) := by
      change T (MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.C (MvPolynomial.C B)))) = _
      rw [MvPolynomial.map_C, MvPolynomial.map_C, h1 B]; exact T.commutes _
    simp only [E_orig, E_W, map_sub, map_pow, map_mul, hX0, hX1, hCA, hCB]
  have hE_ne : E_orig ≠ 0 := by
    intro h0
    have h1 : E_orig.coeff (Finsupp.single (1 : Fin (k' + 2)) 2) = 1 := by
      rw [hE_eq]
      have hno1 : ∀ p : MvPolynomial (Fin (k' + 2)) K_Z,
          (∀ α ∈ p.support, α 1 = 0) → p.coeff (Finsupp.single 1 2) = 0 := fun p hp => by
        by_contra hne
        have h := hp _ (MvPolynomial.mem_support_iff.mpr hne)
        simp at h
      -- Direct polynomial computation using `ring_nf` on the coefficient!
      have hexp : (MvPolynomial.X 1 + MvPolynomial.C (ξ 1) : MvPolynomial (Fin (k' + 2)) K_Z) ^ 2 =
          MvPolynomial.monomial (Finsupp.single 1 2) 1 +
          MvPolynomial.monomial (Finsupp.single 1 1) (2 * ξ 1) +
          MvPolynomial.C (ξ 1 ^ 2) := by
        rw [add_sq, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
          show (2 : MvPolynomial (Fin (k' + 2)) K_Z) * MvPolynomial.monomial (Finsupp.single 1 1) 1 * MvPolynomial.C (ξ 1) =
            MvPolynomial.monomial (Finsupp.single 1 1) (2 * ξ 1) by
              rw [show (2 : MvPolynomial (Fin (k' + 2)) K_Z) = MvPolynomial.C 2 from rfl,
                mul_comm (MvPolynomial.C 2 * _), ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm]]
        rw [← map_pow]
      have h0_only : ∀ (c : K_Z) (n : ℕ),
          ((MvPolynomial.C c : MvPolynomial (Fin (k' + 2)) K_Z) * MvPolynomial.X 0 ^ n).coeff (Finsupp.single (1 : Fin (k' + 2)) 2) = 0 := by
        intro c n
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin (k' + 2)) n ≠ Finsupp.single (1 : Fin (k' + 2)) 2 := by
          intro h; have := congrArg (fun g : Fin (k' + 2) →₀ ℕ => g 1) h; simp at this
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hcub : (MvPolynomial.X 0 + MvPolynomial.C (ξ 0) : MvPolynomial (Fin (k' + 2)) K_Z) ^ 3 =
          MvPolynomial.C 1 * MvPolynomial.X 0 ^ 3 + MvPolynomial.C (3 * ξ 0) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (3 * ξ 0 ^ 2) * MvPolynomial.X 0 ^ 1 + MvPolynomial.C (ξ 0 ^ 3) * MvPolynomial.X 0 ^ 0 := by
        simp only [map_one, map_mul, map_pow, map_ofNat, pow_one, pow_zero, one_mul, mul_one]; ring
      have hlin : MvPolynomial.C (algebraMap ℂ K_Z A) * (MvPolynomial.X 0 + MvPolynomial.C (ξ 0) : MvPolynomial (Fin (k' + 2)) K_Z) =
          MvPolynomial.C (algebraMap ℂ K_Z A) * MvPolynomial.X 0 ^ 1 +
          MvPolynomial.C (algebraMap ℂ K_Z A * ξ 0) * MvPolynomial.X 0 ^ 0 := by
        simp only [map_mul, pow_one, pow_zero, mul_one]; ring
      have hB_eq : (MvPolynomial.C (algebraMap ℂ K_Z B) : MvPolynomial (Fin (k' + 2)) K_Z) =
          MvPolynomial.C (algebraMap ℂ K_Z B) * MvPolynomial.X 0 ^ 0 := by simp
      rw [hexp, hcub, hlin, hB_eq]
      simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, h0_only, sub_zero, add_zero, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
      have hne1 : Finsupp.single (1 : Fin (k' + 2)) 1 ≠ Finsupp.single (1 : Fin (k' + 2)) 2 := by
        intro h; have := congrArg (fun g : Fin (k' + 2) →₀ ℕ => g 1) h; simp at this
      have hne0 : (0 : Fin (k' + 2) →₀ ℕ) ≠ Finsupp.single (1 : Fin (k' + 2)) 2 := by
        intro h; have := congrArg (fun g : Fin (k' + 2) →₀ ℕ => g 1) h; simp at this
      simp [hne1, hne0, hne0.symm]
    rw [h0, MvPolynomial.coeff_zero] at h1
    exact zero_ne_one h1
  have hE_wdeg : ∀ α ∈ E_orig.support, 2 * α 0 + 3 * α 1 ≤ 6 ∧ ∀ j : Fin k', α j.succ.succ = 0 := by
    let w_E : Fin (k' + 2) → ℝ := Fin.cons 2 (Fin.cons 3 (fun _ => 100))
    have hE_pre : ∀ α ∈ (φ (ι E_W)).support, ∑ a : Fin (k' + 2), w_E a * (α a : ℝ) ≤ 6 := by
      intro α hα
      have hφ_eq : φ (ι E_W) = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (algebraMap ℂ K_Z A) * MvPolynomial.X 0 - MvPolynomial.C (algebraMap ℂ K_Z B) := by
        have h1 : ∀ c : ℂ, algebraMap K_base K_Z (algebraMap S_base K_base (MvPolynomial.C c)) = algebraMap ℂ K_Z c := fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ K_base K_Z, IsScalarTower.algebraMap_apply ℂ S_base K_base]; rfl
        have hX0 : φ (ι (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
          change MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.X 0)) = _
          rw [MvPolynomial.map_X, MvPolynomial.map_X]
        have hX1 : φ (ι (MvPolynomial.X 1)) = MvPolynomial.X 1 := by
          change MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.X 1)) = _
          rw [MvPolynomial.map_X, MvPolynomial.map_X]
        have hCA : φ (ι (MvPolynomial.C (MvPolynomial.C A))) = MvPolynomial.C (algebraMap ℂ K_Z A) := by
          change MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.C (MvPolynomial.C A))) = _
          rw [MvPolynomial.map_C, MvPolynomial.map_C, h1 A]
        have hCB : φ (ι (MvPolynomial.C (MvPolynomial.C B))) = MvPolynomial.C (algebraMap ℂ K_Z B) := by
          change MvPolynomial.map (algebraMap K_base K_Z) (MvPolynomial.map (algebraMap S_base K_base) (MvPolynomial.C (MvPolynomial.C B))) = _
          rw [MvPolynomial.map_C, MvPolynomial.map_C, h1 B]
        simp only [E_W, map_sub, map_pow, map_mul, hX0, hX1, hCA, hCB]
      rw [hφ_eq] at hα
      have hsub := fun {p q : MvPolynomial (Fin (k' + 2)) K_Z} {γ} (h : γ ∈ (p - q).support) =>
        Finset.mem_union.mp (MvPolynomial.support_add (by rwa [sub_eq_add_neg] at h))
      rcases hsub hα with h123 | hB
      · rcases hsub h123 with h12 | hA
        · rcases hsub h12 with h1 | h2
          · rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one] at h1
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)]
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            have hrest : ∑ x : Fin k', w_E x.succ.succ * (((Finsupp.single (1 : Fin (k' + 2)) 2) x.succ.succ : ℕ) : ℝ) = 0 :=
              Finset.sum_eq_zero fun x _ => by
                have hne : (1 : Fin (k' + 2)) ≠ x.succ.succ := by
                  intro h; have := congrArg Fin.val h; simp at this
                rw [Finsupp.single_eq_of_ne hne.symm, Nat.cast_zero, mul_zero]
            rw [hrest, add_zero]; simp [w_E]; norm_num
          · rw [MvPolynomial.support_neg, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one] at h2
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)]
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [w_E]; norm_num
        · rw [MvPolynomial.support_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hA
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hA)]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [w_E]; norm_num
      · rw [MvPolynomial.support_neg] at hB
        have hneB : (MvPolynomial.C (algebraMap ℂ K_Z B) : MvPolynomial (Fin (k' + 2)) K_Z).coeff α ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hB
        rw [MvPolynomial.coeff_C] at hneB
        have hα0 : α = 0 := by by_contra hne0; exact hneB (ite_eq_right_iff.mpr fun h => absurd h.symm hne0)
        rw [hα0]; simp [w_E]
    have hE_shift := coordShiftEquiv_weightedDeg_le ξ (w := w_E)
      (fun a => Fin.cases (by norm_num [w_E]) (fun b => Fin.cases (by norm_num [w_E]) (fun _ => by norm_num [w_E]) b) a)
      hE_pre
    intro α hα
    have hle := hE_shift α hα
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hle
    simp only [w_E, Fin.cons_zero, Fin.cons_succ] at hle
    change (2 : ℝ) * (α 0 : ℝ) + ((3 : ℝ) * (α 1 : ℝ) + ∑ j : Fin k', (100 : ℝ) * (α j.succ.succ : ℝ)) ≤ 6 at hle
    have hrest_nn : 0 ≤ ∑ j : Fin k', (100 : ℝ) * (α j.succ.succ : ℝ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    constructor
    · have : ((2 * α 0 + 3 * α 1 : ℕ) : ℝ) ≤ 6 := by push_cast; linarith
      exact_mod_cast this
    · intro j
      by_contra hne
      have hj1 : (1 : ℝ) ≤ (α j.succ.succ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
      have hsum_ge : (100 : ℝ) ≤ ∑ j' : Fin k', (100 : ℝ) * (α j'.succ.succ : ℝ) := by
        calc (100 : ℝ) ≤ (100 : ℝ) * (α j.succ.succ : ℝ) := by linarith
          _ ≤ ∑ j' : Fin k', (100 : ℝ) * (α j'.succ.succ : ℝ) :=
            Finset.single_le_sum (f := fun j' : Fin k' => (100 : ℝ) * (α j'.succ.succ : ℝ))
              (fun j' _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h01_nn : (0 : ℝ) ≤ 2 * (α 0 : ℝ) + 3 * (α 1 : ℝ) := by positivity
      linarith
  -- Generators `G_orig` of `I_orig` and their weighted-degree bound `≤ L_deg`!
  let G_orig : Set (MvPolynomial (Fin (k' + 2)) K_Z) :=
    (fun f : R => T (φ (ι (liftPoly f)))) '' G_I
  have hI_orig_span : I_orig = Ideal.span G_orig := by
    simp only [I_orig, I_KZ, I_lift_base, I_lift, Ideal.map_span, G_orig]
    congr 1; ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨φ (ι (liftPoly f)), ⟨ι (liftPoly f), ⟨liftPoly f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  let w_aff : Fin k' → ℝ := fun j => w (eP j).1
  let w_vec : Fin (k' + 2) → ℝ := Fin.cons (2 * w₀) (Fin.cons (3 * w₀) w_aff)
  have hG_wdeg : ∀ f_orig ∈ G_orig, ∀ α ∈ f_orig.support,
      w₀ * ((2 * α 0 + 3 * α 1 : ℕ) : ℝ) + ∑ j : Fin k', w_aff j * (α j.succ.succ : ℝ) ≤ L_deg := by
    rintro _ ⟨f, hf, rfl⟩
    have hpre : ∀ α ∈ (φ (ι (liftPoly f))).support, ∑ a : Fin (k' + 2), w_vec a * (α a : ℝ) ≤ L_deg := by
      intro α hα
      have hα_S : α ∈ (liftPoly f).support := by
        have hne : (φ (ι (liftPoly f))).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hne
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, map_zero, map_zero])
      have hne_sum : (liftPoly f).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα_S
      dsimp only [liftPoly] at hne_sum
      rw [MvPolynomial.coeff_sum] at hne_sum
      obtain ⟨d, hd, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
      -- `α` is in the support of `liftW (f.coeff d) * (∏ j, X j.succ.succ ^ d (eP j).1) * C (...)`!
      have hmul_supp : α ∈ (liftW (f.coeff d) * (∏ j : Fin k', (MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1)).support := by
        have hne2 : (show MvPolynomial (Fin (k' + 2)) S_base from
            liftW (f.coeff d) * (∏ j : Fin k', (MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1) *
            MvPolynomial.C (∏ q : Q_aff, (MvPolynomial.X q : S_base) ^ d q.1)).coeff α ≠ 0 := hd_ne
        rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul] at hne2
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne2)
      have hne3 : (liftW (f.coeff d) * ∏ j : Fin k', (MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1).coeff α ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hmul_supp
      rw [MvPolynomial.coeff_mul] at hne3
      obtain ⟨⟨β, γ⟩, hbg_mem, hbg_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne3
      have hsum_bg : β + γ = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hbg_mem
      have hβ_supp : β ∈ (liftW (f.coeff d)).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hbg_ne)
      have hγ_supp : γ ∈ (∏ j : Fin k', (MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1).support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hbg_ne)
      -- Bound `β` via `polarWeight (f.coeff d)` and `γ` via `d (eP j).1`!
      have hγ_eq : γ = Finsupp.equivFunOnFinite.symm (Fin.cons 0 (Fin.cons 0 (fun j : Fin k' => d (eP j).1))) := by
        have hprod_mon : (∏ j : Fin k', (MvPolynomial.X j.succ.succ : R_poly_S) ^ d (eP j).1) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Fin.cons 0 (Fin.cons 0 (fun j : Fin k' => d (eP j).1)))) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp
        rw [hprod_mon] at hγ_supp
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ_supp)
      have hβ_bound : 2 * β 0 + 3 * β 1 ≤ WeierstrassCoordRing.polarWeight (f.coeff d) ∧ ∀ j : Fin k', β j.succ.succ = 0 := by
        have heval_supp : ∀ (P : Polynomial ℂ) (δ : Fin (k' + 2) →₀ ℕ),
            δ ∈ (Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0 : R_poly_S) P).support →
            P ≠ 0 ∧ δ 0 ≤ P.natDegree ∧ δ 1 = 0 ∧ ∀ j : Fin k', δ j.succ.succ = 0 := by
          intro P δ hδ
          have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.eval₂_zero] at hδ; simp at hδ
          have hP_sum : Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0 : R_poly_S) P =
              ∑ t ∈ P.support, MvPolynomial.monomial (Finsupp.single 0 t) (MvPolynomial.C (P.coeff t)) := by
            rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [RingHom.comp_apply, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.C_mul_monomial, mul_one,
              Finsupp.smul_single, smul_eq_mul, mul_one]
          have hne_d : (Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0 : R_poly_S) P).coeff δ ≠ 0 :=
            MvPolynomial.mem_support_iff.mp hδ
          rw [hP_sum, MvPolynomial.coeff_sum] at hne_d
          obtain ⟨t, ht, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_d
          rw [MvPolynomial.coeff_monomial] at ht_ne
          have hδ_eq : Finsupp.single (0 : Fin (k' + 2)) t = δ := by
            by_contra hne'; exact ht_ne (ite_eq_right_iff.mpr fun h => absurd h hne')
          rw [← hδ_eq]
          exact ⟨hP_ne, by simp [Polynomial.le_natDegree_of_mem_supp t ht], by simp, fun j => by simp⟩
        rcases Finset.mem_union.mp (MvPolynomial.support_add hβ_supp) with h1 | h2
        · obtain ⟨_, hle0, h1_0, hj0⟩ := heval_supp (f.coeff d).p β h1
          refine ⟨?_, hj0⟩
          rw [h1_0, mul_zero, add_zero]
          exact (Nat.mul_le_mul_left 2 hle0).trans (le_max_left _ _)
        · have hne_q : (MvPolynomial.X 1 * Polynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (MvPolynomial.X 0 : R_poly_S) (f.coeff d).q).coeff β ≠ 0 :=
            MvPolynomial.mem_support_iff.mp h2
          rw [mul_comm, MvPolynomial.coeff_mul_X'] at hne_q
          split_ifs at hne_q with hle1
          · let β' : Fin (k' + 2) →₀ ℕ := β - Finsupp.single (1 : Fin (k' + 2)) 1
            obtain ⟨hq_ne, hle0, h1_0, hj0⟩ := heval_supp (f.coeff d).q β' (MvPolynomial.mem_support_iff.mpr hne_q)
            have hβ0 : β 0 = β' 0 := by simp [β', Finsupp.tsub_apply, Finsupp.single_apply]
            have hβ1 : β 1 = 1 := by
              have h1' : β' 1 = 0 := h1_0
              simp only [β', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte] at h1'
              have hge1 : 1 ≤ β 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle1)
              omega
            refine ⟨?_, fun j => by
              have := hj0 j
              have hne : (1 : Fin (k' + 2)) ≠ j.succ.succ := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [β', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, Nat.sub_zero] at this
              exact this⟩
            rw [hβ0, hβ1, mul_one]
            calc 2 * β' 0 + 3 ≤ 2 * (f.coeff d).q.natDegree + 3 := by omega
              _ ≤ WeierstrassCoordRing.polarWeight (f.coeff d) := by
                unfold WeierstrassCoordRing.polarWeight; rw [ite_eq_right_iff.mpr (fun h => absurd h hq_ne)]; exact le_max_right _ _
          · exact absurd rfl hne_q
      have hpol := hG_pol f hf d (MvPolynomial.mem_support_iff.mp hd)
      rw [← hsum_bg, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [w_vec, Fin.cons_zero, Fin.cons_succ, Finsupp.add_apply, hγ_eq]
      change 2 * w₀ * ((β 0 + 0 : ℕ) : ℝ) + (3 * w₀ * ((β 1 + 0 : ℕ) : ℝ) +
          ∑ j : Fin k', w_aff j * ((β j.succ.succ + d (eP j).1 : ℕ) : ℝ)) ≤ L_deg
      simp only [add_zero]
      have hsum_aff : ∑ j : Fin k', w_aff j * ((β j.succ.succ + d (eP j).1 : ℕ) : ℝ) ≤
          ∑ i : Fin m, w i * (d i : ℝ) := by
        have heq1 : ∑ j : Fin k', w_aff j * ((β j.succ.succ + d (eP j).1 : ℕ) : ℝ) =
            ∑ p ∈ P_aff, w p * (d p : ℝ) := by
          rw [← Finset.sum_coe_sort P_aff]
          refine Fintype.sum_equiv eP _ _ fun j => ?_
          rw [hβ_bound.2 j, zero_add]
        rw [heq1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      have hw0_le : 2 * w₀ * (β 0 : ℝ) + 3 * w₀ * (β 1 : ℝ) ≤
          w₀ * (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) := by
        have h1 : ((2 * β 0 + 3 * β 1 : ℕ) : ℝ) ≤ (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) := by
          exact_mod_cast hβ_bound.1
        push_cast at h1; nlinarith
      linarith
    have hshift := coordShiftEquiv_weightedDeg_le ξ (w := w_vec)
      (fun a => Fin.cases (by simp only [w_vec, Fin.cons_zero]; linarith) (fun b => Fin.cases (by simp only [w_vec, Fin.cons_succ, Fin.cons_zero]; linarith) (fun j => (hw (eP j).1).le) b) a) hpre
    intro α hα
    have hle := hshift α hα
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hle
    simp only [w_vec, Fin.cons_zero, Fin.cons_succ] at hle
    change 2 * w₀ * (α 0 : ℝ) + (3 * w₀ * (α 1 : ℝ) + ∑ j : Fin k', w_aff j * (α j.succ.succ : ℝ)) ≤ L_deg at hle
    push_cast; linarith
  -- Step 5: Lower bound at `originIdeal K_Z (k' + 2)` from Section 3!
  let eB : Fin k ≃ B_set := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB.1])).symm
  let vB : Fin k → ℝ := fun j => vFull (eB j).1
  obtain ⟨g_sub, hgsub_mem, hgsub_det⟩ := exists_g_sub_det_ne_zero Z g hg_span M_Z hspan_M B_set eB hB
  have hlow_orig : ∀ n : ℕ, 1 ≤ n →
      let A₀ := Localization.AtPrime (originIdeal K_Z (k' + 2))
      ((strictWeightedSimplex vB (fun j => hv (eB j).1) ((n : ℝ) * M₀)).card : ℕ∞) ≤
        Module.length A₀ (A₀ ⧸ (Ideal.span {algebraMap _ A₀ E_orig} ⊔ (I_orig.map (algebraMap _ A₀)) ^ n)) := by
    intro n _ A₀
    have hlow_Z := length_atPrime_ge_strictWeightedSimplex Z B_set eB hv hM₀.le hZ_min.1.2 hI_van g_sub hgsub_mem hgsub_det n
    -- Step 5a: `length (AtPrime Z) (AtPrime Z / I_loc^n) = length (AtPrime Z_poly) (AtPrime Z_poly / (E_W_loc ⊔ I_lift_loc^n))`!
    let A_Zp := Localization.AtPrime Z_poly
    let E_loc : Ideal A_Zp := Ideal.span {algebraMap R_poly_S A_Zp E_W}
    have hπ_maps : Z_poly.primeCompl ≤ Z.primeCompl.comap π_poly := fun x hx => hx
    let π_loc : A_Zp →+* Localization.AtPrime Z :=
      IsLocalization.map (M := Z_poly.primeCompl) (T := Z.primeCompl) (Localization.AtPrime Z) π_poly hπ_maps
    have hπ_loc_surj : Function.Surjective π_loc := by
      intro z
      obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.mk'_surjective Z.primeCompl z
      dsimp only at hz; subst hz
      obtain ⟨a0, rfl⟩ := hπ_surj a
      obtain ⟨s0, hs0⟩ := hπ_surj s.1
      have hs0_compl : s0 ∈ Z_poly.primeCompl := fun h => s.2 (by rw [← hs0]; exact h)
      refine ⟨IsLocalization.mk' A_Zp a0 ⟨s0, hs0_compl⟩, ?_⟩
      dsimp only [π_loc]
      rw [IsLocalization.map_mk' (M := Z_poly.primeCompl) (T := Z.primeCompl)]
      congr 1; exact Subtype.ext hs0
    have hπ_loc_ker : RingHom.ker π_loc = E_loc := by
      apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Z_poly.primeCompl x
        dsimp only at hx ⊢
        dsimp only [π_loc] at hx
        rw [IsLocalization.map_mk' (M := Z_poly.primeCompl) (T := Z.primeCompl)] at hx
        have hzero := (IsLocalization.mk'_eq_zero_iff (M := Z.primeCompl) (S := Localization.AtPrime Z) (π_poly a) _).mp hx
        obtain ⟨⟨t, ht_compl⟩, ht_zero⟩ := hzero
        obtain ⟨t0, ht0⟩ := hπ_surj t
        have ht0_compl : t0 ∈ Z_poly.primeCompl := fun h => ht_compl (by rw [← ht0]; exact h)
        have ht0a_ker : t0 * a ∈ Ideal.span {E_W} := by
          rw [← hker_π, RingHom.mem_ker, map_mul, ht0]; exact ht_zero
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ht0a_ker
        have hunit : IsUnit (algebraMap R_poly_S A_Zp (t0 * s.1)) :=
          IsLocalization.map_units A_Zp ⟨t0 * s.1, Submonoid.mul_mem _ ht0_compl s.2⟩
        obtain ⟨u, hu⟩ := hunit
        have hx_eq : IsLocalization.mk' A_Zp a s = (u⁻¹ : A_Zpˣ).1 * (algebraMap R_poly_S A_Zp q * algebraMap R_poly_S A_Zp E_W) := by
          have hmul : algebraMap R_poly_S A_Zp (t0 * s.1) * IsLocalization.mk' A_Zp a s =
              algebraMap R_poly_S A_Zp q * algebraMap R_poly_S A_Zp E_W := by
            rw [map_mul, mul_assoc, IsLocalization.mk'_spec', ← map_mul, hq, map_mul, mul_comm]
          rw [← hmul, ← mul_assoc, ← hu]; simp
        rw [hx_eq]
        exact Ideal.mul_mem_left E_loc _ (Ideal.mul_mem_left E_loc _ (Ideal.mem_span_singleton_self _))
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
          show π_loc (algebraMap R_poly_S A_Zp E_W) = algebraMap R _ (π_poly E_W) from IsLocalization.map_eq _ E_W,
          hπ_EW, map_zero]
    have hcomp2 : π_loc.comp (algebraMap R_poly_S A_Zp) = (algebraMap R (Localization.AtPrime Z)).comp π_poly :=
      RingHom.ext fun f =>
        show π_loc (algebraMap R_poly_S A_Zp f) = algebraMap R (Localization.AtPrime Z) (π_poly f) from
          IsLocalization.map_eq _ f
    letI : CommRing A_Zp := inferInstanceAs (CommRing (Localization.AtPrime Z_poly))
    let e_quot_Z : (A_Zp ⧸ E_loc) ≃+* Localization.AtPrime Z :=
      (Ideal.quotEquivOfEq hπ_loc_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_loc_surj)
    have hlen_lift : Module.length (Localization.AtPrime Z) (Localization.AtPrime Z ⧸ (I.map (algebraMap R (Localization.AtPrime Z))) ^ n) =
        Module.length A_Zp (A_Zp ⧸ (E_loc ⊔ (I_lift.map (algebraMap R_poly_S A_Zp)) ^ n)) := by
      rw [← length_quot_map_mk_eq (A := A_Zp) (E_id := E_loc) le_sup_left]
      rw [length_quot_ringEquiv e_quot_Z]
      have hmap_eq : Ideal.map e_quot_Z.toRingHom
          (Ideal.map (Ideal.Quotient.mk E_loc) (E_loc ⊔ Ideal.map (algebraMap R_poly_S A_Zp) I_lift ^ n)) =
          Ideal.map (algebraMap R (Localization.AtPrime Z)) I ^ n := by
        rw [Ideal.map_map]
        have hcomp : e_quot_Z.toRingHom.comp (Ideal.Quotient.mk E_loc) = π_loc := RingHom.ext fun x => rfl
        rw [hcomp, Ideal.map_sup]
        have hE0 : E_loc.map π_loc = ⊥ := by
          rw [eq_bot_iff, Ideal.map_le_iff_le_comap]; intro x hx; rw [Ideal.mem_comap, Ideal.mem_bot, ← RingHom.mem_ker, hπ_loc_ker]; exact hx
        rw [hE0, bot_sup_eq, Ideal.map_pow, Ideal.map_map, hcomp2, ← Ideal.map_map]
        congr 2
        simp only [I_lift, hI_span, Ideal.map_span]
        congr 1; ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; rwa [hπ_liftPoly]
        · intro hy; exact ⟨liftPoly y, ⟨y, hy, rfl⟩, hπ_liftPoly y⟩
      rw [hmap_eq]
    -- Step 5b: `A_Zp ≃ A_Zbase → A_𝔪_ξ ≃ A₀`!
    let e_frac_loc : A_Zp ≃+* Localization.AtPrime Z_base := locEquiv_mvPoly_fractionRing Z_poly hZ_poly_base
    let e_shift_loc : Localization.AtPrime 𝔪_ξ ≃+* A₀ :=
      locEquiv_of_ringEquiv T.toRingEquiv 𝔪_ξ (originIdeal K_Z (k' + 2)) (comap_originIdeal_coordShiftEquiv ξ)
    let J_S : Ideal R_poly_S := Ideal.span {E_W} ⊔ I_lift ^ n
    have hJS_loc : J_S.map (algebraMap R_poly_S A_Zp) = E_loc ⊔ (I_lift.map (algebraMap R_poly_S A_Zp)) ^ n := by
      simp only [J_S, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow, E_loc]
    letI : CommRing (Localization.AtPrime Z_base) := inferInstanceAs (CommRing (Localization Z_base.primeCompl))
    letI : CommRing (Localization.AtPrime 𝔪_ξ) := inferInstanceAs (CommRing (Localization 𝔪_ξ.primeCompl))
    have hlen1 : Module.length A_Zp (A_Zp ⧸ J_S.map (algebraMap R_poly_S A_Zp)) =
        Module.length (Localization.AtPrime Z_base) (Localization.AtPrime Z_base ⧸ (J_S.map ι).map (algebraMap _ (Localization.AtPrime Z_base))) := by
      rw [length_quot_ringEquiv e_frac_loc, Ideal.map_map]
      have hcomp : e_frac_loc.toRingHom.comp (algebraMap R_poly_S A_Zp) =
          (algebraMap _ (Localization.AtPrime Z_base)).comp ι :=
        RingHom.ext fun f => locEquiv_mvPoly_fractionRing_algebraMap Z_poly hZ_poly_base f
      rw [hcomp, ← Ideal.map_map]
    have hlen2 : Module.length (Localization.AtPrime Z_base) (Localization.AtPrime Z_base ⧸ (J_S.map ι).map (algebraMap _ (Localization.AtPrime Z_base))) ≤
        Module.length (Localization.AtPrime 𝔪_ξ) (Localization.AtPrime 𝔪_ξ ⧸ ((J_S.map ι).map φ).map (algebraMap _ (Localization.AtPrime 𝔪_ξ))) :=
      baseChange_length_le_of_field Z_base 𝔪_ξ h𝔪_over (J_S.map ι)
    have hlen3 : Module.length (Localization.AtPrime 𝔪_ξ) (Localization.AtPrime 𝔪_ξ ⧸ ((J_S.map ι).map φ).map (algebraMap _ (Localization.AtPrime 𝔪_ξ))) =
        Module.length A₀ (A₀ ⧸ (Ideal.span {algebraMap _ A₀ E_orig} ⊔ (I_orig.map (algebraMap _ A₀)) ^ n)) := by
      rw [length_quot_ringEquiv e_shift_loc, Ideal.map_map]
      have hcomp : e_shift_loc.toRingHom.comp (algebraMap _ (Localization.AtPrime 𝔪_ξ)) =
          (algebraMap _ A₀).comp T.toRingHom :=
        RingHom.ext fun f => locEquiv_of_ringEquiv_algebraMap T.toRingEquiv 𝔪_ξ (originIdeal K_Z (k' + 2)) (comap_originIdeal_coordShiftEquiv ξ) f
      rw [hcomp, ← Ideal.map_map]
      have hmap_eq : (((J_S.map ι).map φ).map T.toRingHom).map (algebraMap _ A₀) =
          Ideal.span {algebraMap _ A₀ E_orig} ⊔ (I_orig.map (algebraMap _ A₀)) ^ n := by
        simp only [J_S, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow, E_orig, I_orig, I_KZ, I_lift_base]
        rw [Ideal.map_pow]
        rfl
      rw [hmap_eq]
    exact hlow_Z.trans (by rw [hlen_lift, ← hJS_loc, hlen1, ← hlen3]; exact hlen2)
  -- Step 6: Apply `weighted_bezout_limit_from_origin_mod_one` and rewrite products!
  have hbd := weighted_bezout_limit_from_origin_mod_one hw₀ w_aff (fun j => hw (eP j).1) vB (fun j => hv (eB j).1)
    hL hM₀ E_orig hE_ne hE_wdeg I_orig G_orig hI_orig_span hG_wdeg hmin_orig hlow_orig
  have hprod_piv : ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a = w₀ * ∏ j : Fin k', w_aff j := by
    have h1 := (Finset.mul_prod_erase pivSet (fun a => (Fin.cons w₀ w : Fin (m + 1) → ℝ) a) h0_piv).symm
    change ∏ a ∈ pivSet, Fin.cons w₀ w a = _
    rw [h1, Fin.cons_zero]
    congr 1
    have hbij : pivSet.erase 0 = P_aff.image Fin.succ := by
      ext a; simp only [Finset.mem_erase, Finset.mem_image, P_aff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha0, ha_piv⟩; exact ⟨a.pred ha0, by rwa [Fin.succ_pred], Fin.succ_pred a ha0⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succ_ne_zero i, hi⟩
    rw [hbij, Finset.prod_image (fun i₁ _ i₂ _ h => Fin.succ_injective m h), ← Finset.prod_coe_sort P_aff]
    exact (Fintype.prod_equiv eP w_aff (fun p : P_aff => (Fin.cons w₀ w : Fin (m + 1) → ℝ) p.1.succ) (fun _ => rfl)).symm
  have hprod_B : ∏ j : Fin k, vB j = ∏ b ∈ B_set, vFull b := by
    rw [← Finset.prod_coe_sort B_set vFull]
    exact Fintype.prod_equiv eB vB (fun b => vFull b.1) (fun _ => rfl)
  rw [hprod_piv, ← hprod_B]
  exact hbd

/-- **Section 5b Main Theorem (`transverse_weight_product_bound_over_KZ`):**
Unifies Case 1 (`0 ∉ pivSet`) and Case 2 (`0 ∈ pivSet`) to prove the sharp transverse weighted
Bézout inequality `∏_{a ∈ pivSet} wFull a ≤ (L_deg / M₀)^k * ∏_{b ∈ B_set} vFull b` over `K_Z`! -/
theorem transverse_weight_product_bound_over_KZ {A B : ℂ} {m n_g k' : ℕ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {vFull : Fin (m + 1) → ℝ} (hv : ∀ a, 0 < vFull a)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    {I : Ideal (EllipticAffineRing ℂ A B m)} {G_I : Set (EllipticAffineRing ℂ A B m)}
    (hI_span : I = Ideal.span G_I)
    (hG_pol : ∀ f ∈ G_I, InPolarSectionSpace w₀ w L_deg f)
    (Z : Ideal (EllipticAffineRing ℂ A B m)) [Z.IsPrime]
    (hZ_min : Z ∈ I.minimalPrimes)
    (hI_van : ∀ f ∈ I, ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β f ∈ Z)
    (g : Fin n_g → EllipticAffineRing ℂ A B m) (hg_span : Ideal.span (Set.range g) = Z)
    (M_Z : Matrix (Fin (k' + 1)) (Fin (m + 1)) (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)))
    (piv : Fin (k' + 1) → Fin (m + 1))
    (hRREF : IsDescRREF M_Z piv)
    (hspan_M : Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))
        (Set.range ((ringJacobian g).map
          ((IsScalarTower.toAlgHom ℂ (EllipticAffineRing ℂ A B m ⧸ Z)
            (FractionRing (EllipticAffineRing ℂ A B m ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z)).toRingHom)))
    (B_set : Finset (Fin (m + 1))) (hB : IsFrameNormalBasis M_Z B_set) :
    ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
      (L_deg / M₀) ^ (k' + 1) * ∏ b ∈ B_set, vFull b := by
  by_cases h0 : (0 : Fin (m + 1)) ∈ Finset.univ.image piv
  · exact transverse_weight_product_bound_case2 hΔ hw₀ hw hv hL hM₀ hI_span hG_pol Z hZ_min hI_van
      g hg_span M_Z piv hRREF hspan_M h0 B_set hB
  · exact transverse_weight_product_bound_case1 hΔ hw₀ hw hv hL hM₀ hI_span hG_pol Z hZ_min hI_van
      g hg_span M_Z piv hRREF hspan_M h0 B_set hB

end TransverseWeightProductBound

/-! ### Section 6: Explicit `C_star_final` & Unconditional Local Curve Inequalities (Both Branches) -/

section UnconditionalLocalCurveInequalities

/-- Explicit unconditional Weighted Bézout constant `C_star_final (m w₀ v₀ θ K)` depending ONLY on
`(m, w₀, v₀, θ, K)` (independent of scale `N` and curve `Γ`), satisfying `1 ≤ C_star_final`. -/
def C_star_final (m : ℕ) (w₀ v₀ θ : ℝ) (_K : ℕ) : ℝ :=
  let σ_P : ℝ := min (1 / (6 * ((m + 1 : ℕ) : ℝ))) ((1 - θ) / (2 * θ))
  let τ_P : ℝ := σ_P / (1 + (1 + σ_P) * (w₀ / v₀))
  let ratio : ℝ := max 1 ((((m + 2 : ℕ) : ℝ) * (1 + (w₀ / v₀) * τ_P)) / τ_P)
  ratio ^ (m + 1)

lemma one_le_C_star_final (m K : ℕ) (w₀ v₀ θ : ℝ) :
    1 ≤ C_star_final m w₀ v₀ θ K := by
  unfold C_star_final
  exact one_le_pow₀ (le_max_left 1 _)

lemma C_star_final_pos (m K : ℕ) (w₀ v₀ θ : ℝ) :
    0 < C_star_final m w₀ v₀ θ K :=
  lt_of_lt_of_le zero_lt_one (one_le_C_star_final m K w₀ v₀ θ)

lemma nonCircularSigma_cast_real {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    (nonCircularSigma P : ℝ) =
      min (1 / (6 * ((P.m + 1 : ℕ) : ℝ))) ((1 - (P.θ : ℝ)) / (2 * (P.θ : ℝ))) := by
  unfold nonCircularSigma
  push_cast
  rfl

lemma elliptic_ratio_pow_le_C_star_final {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {k : ℕ} (hk : k ≤ P.m + 1) {N : ℝ} (hN : 0 < N) :
    let σ : ℝ := (nonCircularSigma P : ℝ)
    let τ : ℝ := σ / (1 + (1 + σ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))
    let δ : ℝ := τ / ((P.m + 2 : ℕ) : ℝ)
    (((1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ) * N) / (δ * N)) ^ k ≤
      C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K := by
  intro σ τ δ
  have hσ_eq : σ = min (1 / (6 * ((P.m + 1 : ℕ) : ℝ))) ((1 - (P.θ : ℝ)) / (2 * (P.θ : ℝ))) :=
    nonCircularSigma_cast_real P
  have hσ_pos : 0 < σ := nonCircularSigma_pos_real P
  have hw₀_pos : (0 : ℝ) < (P.w₀ : ℝ) := nonCircular_hw₀_pos P
  have hv₀_pos : (0 : ℝ) < (P.v₀ : ℝ) := P.hv₀_pos
  have hτ_pos : 0 < τ := div_pos hσ_pos (by positivity)
  have hm2_pos : (0 : ℝ) < ((P.m + 2 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos hτ_pos hm2_pos
  have hfrac : ((1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ) * N) / (δ * N) =
      (((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ := by
    simp only [δ]
    field_simp [hN.ne', hτ_pos.ne', hm2_pos.ne']
  rw [hfrac]
  unfold C_star_final
  simp only [← hσ_eq]
  change ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ) ^ k ≤
    (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ (P.m + 1)
  have hbase_nn : 0 ≤ (((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ := by positivity
  calc ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ) ^ k
      ≤ (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ k :=
        pow_le_pow_left₀ hbase_nn (le_max_right 1 _) k
    _ ≤ (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ (P.m + 1) :=
        pow_le_pow_right₀ (le_max_left 1 _) hk

lemma affine_ratio_pow_le_C_star_final {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {k : ℕ} (hk : k ≤ P.m + 1) {N : ℝ} (hN : 0 < N) :
    let σ : ℝ := (nonCircularSigma P : ℝ)
    let δ_aff : ℝ := σ / ((P.m + 2 : ℕ) : ℝ)
    (N / (δ_aff * N)) ^ k ≤ C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K := by
  intro σ δ_aff
  have hσ_eq : σ = min (1 / (6 * ((P.m + 1 : ℕ) : ℝ))) ((1 - (P.θ : ℝ)) / (2 * (P.θ : ℝ))) :=
    nonCircularSigma_cast_real P
  have hσ_pos : 0 < σ := nonCircularSigma_pos_real P
  have hw₀_pos : (0 : ℝ) < (P.w₀ : ℝ) := nonCircular_hw₀_pos P
  have hv₀_pos : (0 : ℝ) < (P.v₀ : ℝ) := P.hv₀_pos
  set τ : ℝ := σ / (1 + (1 + σ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))
  have hτ_pos : 0 < τ := div_pos hσ_pos (by positivity)
  have hτ_le_σ : τ ≤ σ := div_le_self hσ_pos.le (by nlinarith [div_pos hw₀_pos hv₀_pos])
  have hm2_pos : (0 : ℝ) < ((P.m + 2 : ℕ) : ℝ) := by positivity
  have hfrac : N / (δ_aff * N) = ((P.m + 2 : ℕ) : ℝ) / σ := by
    simp only [δ_aff]; field_simp [hN.ne', hσ_pos.ne', hm2_pos.ne']
  have hle_ratio : ((P.m + 2 : ℕ) : ℝ) / σ ≤
      (((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ := by
    have h1 : (1 : ℝ) ≤ 1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ := by
      have : 0 ≤ ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ := by positivity
      linarith
    calc ((P.m + 2 : ℕ) : ℝ) / σ
        ≤ ((P.m + 2 : ℕ) : ℝ) / τ := div_le_div_of_nonneg_left hm2_pos.le hτ_pos hτ_le_σ
      _ ≤ (((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ := by
          apply div_le_div_of_nonneg_right _ hτ_pos.le
          nlinarith
  rw [hfrac]
  unfold C_star_final
  simp only [← hσ_eq]
  change (((P.m + 2 : ℕ) : ℝ) / σ) ^ k ≤
    (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ (P.m + 1)
  calc (((P.m + 2 : ℕ) : ℝ) / σ) ^ k
      ≤ (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (hle_ratio.trans (le_max_right 1 _)) k
    _ ≤ (max 1 ((((P.m + 2 : ℕ) : ℝ) * (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ)) / τ)) ^ (P.m + 1) :=
        pow_le_pow_right₀ (le_max_left 1 _) hk

/-- **Unconditional Dichotomy Closure (`unconditional_forces_isConstOnCurve`):**
Combines Section 1 (`conormal_dichotomy_over_KZ_forces_isConstOnCurve`), Section 2
(`exists_persistent_threshold_prime`), Section 3 (`length_atPrime_ge_strictWeightedSimplex`),
Sections 4–5a (`unweighted_bezout_multiplicity_le`, `unweighted_bezout_mod_one_two_deg`,
`powerSubst_length_mul_le`), and Section 5b (`transverse_weight_product_bound_over_KZ`)
to force `IsConstOnCurve Γ` with ZERO `hbezout_smooth` and ZERO `hcolength`! -/
theorem unconditional_forces_isConstOnCurve
    {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m)
    {N₀ : ℝ} (hN₀ : 0 < N₀)
    (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N₀)
    (hF_ne : F_N ≠ 0)
    (hderiv_van : ∀ γ : Fin (P.m + 1) → ℕ,
      jetCost (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) γ ≤
        ((nonCircularSigma P : ℝ) /
          (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N₀ →
      frameIter γ F_N.1 ∈ Γ.p) :
    IsConstOnCurve Γ := by
  let R := EllipticAffineRing ℂ A_c B_c P.m
  let wFull : Fin (P.m + 1) → ℝ := Fin.cons (P.w₀ : ℝ) w
  let vFull : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))
  have hvFull_pos : ∀ a : Fin (P.m + 1), 0 < vFull a :=
    Fin.cases P.hv₀_pos (fun i => div_pos (hw i) P.hθ0)
  let σ : ℝ := (nonCircularSigma P : ℝ)
  let τ : ℝ := σ / (1 + (1 + σ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))
  let δ : ℝ := τ / ((P.m + 2 : ℕ) : ℝ)
  have hσ_pos : 0 < σ := nonCircularSigma_pos_real P
  have hw₀_pos : (0 : ℝ) < (P.w₀ : ℝ) := nonCircular_hw₀_pos P
  have hv₀_pos : (0 : ℝ) < (P.v₀ : ℝ) := P.hv₀_pos
  have hτ_pos : 0 < τ := div_pos hσ_pos (by positivity)
  have hδ_pos : 0 < δ := div_pos hτ_pos (by positivity)
  have hF_ne_val : F_N.1 ≠ 0 := fun h0 => hF_ne (Subtype.ext h0)
  obtain ⟨r, Z, hr_le, hZ_min, _, hZ_le, hF_Z, _, _, hI_van⟩ :=
    exists_persistent_threshold_prime Γ (fun a => (hvFull_pos a).le) hτ_pos hN₀ hF_ne_val hderiv_van
  haveI : Z.IsPrime := hZ_min.1.1
  have hZ_ne_bot : Z ≠ ⊥ := fun hbot => hF_ne_val (by rwa [hbot, Ideal.mem_bot] at hF_Z)
  -- Finite generating set `g : Fin n_g → R` for `Z` (since `R` is Noetherian).
  have hZ_fg : Z.FG := IsNoetherian.noetherian Z
  obtain ⟨S_fg, hS_fg⟩ := hZ_fg
  let n_g := S_fg.card
  let e_fg : Fin n_g ≃ S_fg := (Fintype.equivFinOfCardEq (Fintype.card_coe S_fg)).symm
  let g : Fin n_g → R := fun i => (e_fg i).1
  have hg_span : Ideal.span (Set.range g) = Z := by
    rw [← hS_fg]; congr 1; ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    constructor
    · rintro ⟨i, rfl⟩; exact (e_fg i).2
    · intro hx; exact ⟨e_fg.symm ⟨x, hx⟩, by simp⟩
  let K_Z := FractionRing (R ⧸ Z)
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ (R ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  let J_Z := (ringJacobian g).map toK.toRingHom
  have hW_ne : Submodule.span K_Z (Set.range J_Z) ≠ ⊥ :=
    ringJacobian_span_ne_bot_of_ne_bot Γ.hΔ Z hZ_ne_bot g hg_span
  obtain ⟨k, M_Z, piv, hRREF, hspan_M, hk_pos⟩ :=
    exists_descRREF_of_submodule (Submodule.span K_Z (Set.range J_Z))
  have h1k : 1 ≤ k := hk_pos hW_ne
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk_le : k' + 1 ≤ P.m + 1 := by
    have hinj := hRREF.piv_injective
    have := Fintype.card_le_of_injective piv hinj
    simpa using this
  let L_deg : ℝ := (1 + ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * τ) * N₀
  let M₀ : ℝ := δ * N₀
  have hL_pos : 0 < L_deg := by positivity
  have hM₀_pos : 0 < M₀ := mul_pos hδ_pos hN₀
  let G_I : Set R := { f | ∃ γ : Fin (P.m + 1) → ℕ, jetCost vFull γ ≤ (r : ℝ) * δ * N₀ ∧ f = frameIter γ F_N.1 }
  have hI_span : thresholdIdeal F_N.1 vFull ((r : ℝ) * δ * N₀) = Ideal.span G_I := rfl
  have hG_pol : ∀ f ∈ G_I, InPolarSectionSpace (P.w₀ : ℝ) w L_deg f := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hrδ_le_τ : (r : ℝ) * δ ≤ τ := by
      simp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((P.m + 2 : ℕ) : ℝ))]
      have hr' : (r : ℝ) ≤ ((P.m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ P.m + 2)
      nlinarith
    have hγ_le : jetCost vFull γ ≤ τ * N₀ := hγ.trans (mul_le_mul_of_nonneg_right hrδ_le_τ hN₀.le)
    refine inPolarSectionSpace_mono ?_ (inPolarSectionSpace_frameIter_costV (v := vFull) hw₀_pos.le (fun i => (hw i).le) hv₀_pos (fun i => (div_pos (hw i) P.hθ0).le) F_N.2 γ)
    have h1 : (P.w₀ : ℝ) / vFull 0 * jetCost vFull γ ≤ (P.w₀ : ℝ) / (P.v₀ : ℝ) * (τ * N₀) := by
      simp only [vFull, Fin.cons_zero]
      exact mul_le_mul_of_nonneg_left hγ_le (div_nonneg hw₀_pos.le hv₀_pos.le)
    linarith
  refine conormal_dichotomy_over_KZ_forces_isConstOnCurve Γ hsep hZ_ne_bot hZ_le g hg_span h1k M_Z piv hRREF hspan_M ?_
  intro B_set hB
  have hbd := transverse_weight_product_bound_over_KZ Γ.hΔ hw₀_pos hw hvFull_pos hL_pos hM₀_pos
    hI_span hG_pol Z hZ_min hI_van g hg_span M_Z piv hRREF hspan_M B_set hB
  have hC := elliptic_ratio_pow_le_C_star_final P hk_le hN₀
  have hprodB_nn : 0 ≤ ∏ b ∈ B_set, vFull b := Finset.prod_nonneg fun b _ => (hvFull_pos b).le
  exact hbd.trans (mul_le_mul_of_nonneg_right hC hprodB_nn)

/-- **Unconditional Non-Torsion Local Curve Inequality (`nonTorsion_local_curve_ineq_unconditional`):**
Discharges `hbezout_smooth` and `hcolength` 100% unconditionally for ANY `Γ : ConcreteCurveModel A_c B_c P.m`! -/
theorem nonTorsion_local_curve_ineq_unconditional
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_ell_inj : Function.Injective fun lam : Fin P.K => ((P_pts lam).x₀, (P_pts lam).y₀))
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  by_contra hlt
  push Not at hlt
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  have hd_nn : 0 ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_ell_inj (by dsimp only; rw [h])
  let vFull : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))
  let σ : ℝ := (nonCircularSigma P : ℝ)
  let τ : ℝ := σ / (1 + (1 + σ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A_c B_c P.hm_ge1 P.hK_ge1 (nonCircular_hw₀_pos P)
      P.hv₀_pos P.hθ0 P.hθ1 (nonCircularSigma_pos_real P) hw (nonCircular_hvol P)
  obtain ⟨_, hex⟩ := hstep1 N₀ le_rfl
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex
    (formalJetEval (σ := σ) (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 hw P_pts hy₀ g_cent N₀)
  have hvan_order := concrete_hvan_order_unconditional (σ := σ) (nonCircular_hw₀_pos P)
    P.hv₀_pos P.hθ0 hw M hphi P_pts hP_inj hy₀ d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
    g_cent hg_cent hg_ode gens hspan Γ
  have hderiv_van : ∀ γ : Fin (P.m + 1) → ℕ, jetCost vFull γ ≤ τ * N₀ → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    have hzp : ∀ M_pole M_zero : ℝ,
        InPolarSectionSpace (P.w₀ : ℝ) w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - τ) * N₀ * H_sum →
        M_zero ≤ M_pole * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
      intro M_pole M_zero hpol hnz hM0
      have hM_pole_nn : 0 ≤ M_pole := by
        have hnz0 : frameIter γ F_N.1 ≠ 0 := fun h0 => hnz (h0 ▸ Γ.p.zero_mem)
        obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hnz0
        have hcd := hpol d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : 0 ≤ (P.w₀ : ℝ) * (WeierstrassCoordRing.polarWeight ((frameIter γ F_N.1).coeff d) : ℝ) :=
          mul_nonneg (nonCircular_hw₀_pos P).le (Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin P.m, w i * (d i : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
        linarith
      exact concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw hM_pole_nn S_cent
        hpol hnz (hM0 ▸ hvan_order N₀ F_N hF_ev γ hγ hnz)
    exact (deriv_vanishes_on_curve (nonCircular_hw₀_pos P) (nonCircularSigma_pos_real P) hN₀_pos
      hH_pos hlt (fun i => (hw i).le) P.hv₀_pos (fun i => (div_pos (hw i) P.hθ0).le)
      F_N.2 γ hγ (fun f => f ∈ Γ.p) hzp).2.2
  have hx_const : IsConstOnCurve Γ :=
    unconditional_forces_isConstOnCurve P hw hsep Γ hN₀_pos F_N hF_ne hderiv_van
  have hcoord := concrete_nonTorsion_hcoord_order_unconditional P.hv₀_pos P.hθ0 M hphi
    P_pts hP_ell_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ
  have hzp_coord : ∀ l : Fin P.m,
      (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
      (∀ c : ℂ, InPolarSectionSpace (P.w₀ : ℝ) w (w l)
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
          EllipticAffineRing ℂ A_c B_c P.m)) →
      (w l / (P.θ : ℝ)) * H_sum ≤ w l * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
    intro l hnot hpol
    obtain ⟨c, hc⟩ := hcoord hH_pos hx_const l hnot
    exact concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw (hw l).le S_cent
      (hpol c) (hnot c) hc
  obtain ⟨l, _, hl_bound⟩ := Γ.concrete_single_fiber_bound (nonCircular_hw₀_pos P).le hw hx_const hzp_coord
  have hgt : (1 + σ) * H_sum < curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    step4_single_fiber_contradiction (hw l) P.hθ0 (nonCircular_hmargin P) hH_pos hl_bound
  linarith

/-- **Unconditional Origin-Period Non-Constant Local Curve Inequality
(`originPeriod_nonConst_local_curve_ineq_unconditional`):** -/
theorem originPeriod_nonConst_local_curve_ineq_unconditional
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP_inj : Function.Injective P_pts)
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hnot_const : ¬ IsConstOnCurve Γ) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  by_contra hlt
  push Not at hlt
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  have hd_nn : 0 ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  let vFull : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))
  let σ : ℝ := (nonCircularSigma P : ℝ)
  let τ : ℝ := σ / (1 + (1 + σ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A_c B_c P.hm_ge1 P.hK_ge1 (nonCircular_hw₀_pos P)
      P.hv₀_pos P.hθ0 P.hθ1 (nonCircularSigma_pos_real P) hw (nonCircular_hvol P)
  obtain ⟨_, hex⟩ := hstep1 N₀ le_rfl
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex
    (formalJetEval (σ := σ) (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 hw P_pts hy₀ g_cent N₀)
  have hvan_order := concrete_hvan_order_unconditional (σ := σ) (nonCircular_hw₀_pos P)
    P.hv₀_pos P.hθ0 hw M hphi P_pts hP_inj hy₀ d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
    g_cent hg_cent hg_ode gens hspan Γ
  have hderiv_van : ∀ γ : Fin (P.m + 1) → ℕ, jetCost vFull γ ≤ τ * N₀ → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    have hzp : ∀ M_pole M_zero : ℝ,
        InPolarSectionSpace (P.w₀ : ℝ) w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - τ) * N₀ * H_sum →
        M_zero ≤ M_pole * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
      intro M_pole M_zero hpol hnz hM0
      have hM_pole_nn : 0 ≤ M_pole := by
        have hnz0 : frameIter γ F_N.1 ≠ 0 := fun h0 => hnz (h0 ▸ Γ.p.zero_mem)
        obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hnz0
        have hcd := hpol d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : 0 ≤ (P.w₀ : ℝ) * (WeierstrassCoordRing.polarWeight ((frameIter γ F_N.1).coeff d) : ℝ) :=
          mul_nonneg (nonCircular_hw₀_pos P).le (Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin P.m, w i * (d i : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
        linarith
      exact concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw hM_pole_nn S_cent
        hpol hnz (hM0 ▸ hvan_order N₀ F_N hF_ev γ hγ hnz)
    exact (deriv_vanishes_on_curve (nonCircular_hw₀_pos P) (nonCircularSigma_pos_real P) hN₀_pos
      hH_pos hlt (fun i => (hw i).le) P.hv₀_pos (fun i => (div_pos (hw i) P.hθ0).le)
      F_N.2 γ hγ (fun f => f ∈ Γ.p) hzp).2.2
  exact hnot_const (unconditional_forces_isConstOnCurve P hw hsep Γ hN₀_pos F_N hF_ne hderiv_van)

set_option maxHeartbeats 800000 in
/-- **Pure-Affine Transverse Weight-Product Bound (`aff_transverse_weight_product_bound`):**
Proves `∏_{a ∈ pivSet} w a ≤ (L_deg / M₀)^k * ∏_{b ∈ B_set} v_aff b` for any prime `Z` of
`MvPolynomial (Fin m) ℂ` minimal over a weighted-degree-`≤ L_deg` ideal `I`, by lifting cleanly
into `EllipticAffineRing ℂ 0 1 m` (`4*0^3 + 27*1^2 = 27 ≠ 0`) and invoking
`transverse_weight_product_bound_case1` with `0 ∉ pivSet`! -/
theorem aff_transverse_weight_product_bound {m n_g k' : ℕ}
    {w v_aff : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v_aff i)
    {L_deg M₀ : ℝ} (hL : 0 < L_deg) (hM₀ : 0 < M₀)
    {I : Ideal (MvPolynomial (Fin m) ℂ)} {G_I : Set (MvPolynomial (Fin m) ℂ)}
    (hI_span : I = Ideal.span G_I)
    (hG_mem : ∀ f ∈ G_I, f ∈ affSectionSubmodule w L_deg)
    (Z : Ideal (MvPolynomial (Fin m) ℂ)) [Z.IsPrime]
    (hZ_min : Z ∈ I.minimalPrimes)
    (hI_van : ∀ f ∈ I, ∀ β : Fin m → ℕ, (∑ i : Fin m, v_aff i * (β i : ℝ)) ≤ M₀ → pderivIterAff β f ∈ Z)
    (g : Fin n_g → MvPolynomial (Fin m) ℂ) (hg_span : Ideal.span (Set.range g) = Z)
    (M_Z : Matrix (Fin (k' + 1)) (Fin m) (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)))
    (piv : Fin (k' + 1) → Fin m)
    (hRREF : IsAffDescRREF M_Z piv)
    (hspan_M : Submodule.span (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)) (Set.range M_Z) =
      Submodule.span (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z))
        (Set.range (Matrix.of fun (r : Fin n_g) (i : Fin m) =>
          ((IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ ⧸ Z)
            (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z))).comp (Ideal.Quotient.mkₐ ℂ Z))
              (MvPolynomial.pderiv i (g r)))))
    (B_set : Finset (Fin m)) (hB : IsAffNormalBasis M_Z B_set) :
    ∏ a ∈ Finset.univ.image piv, w a ≤
      (L_deg / M₀) ^ (k' + 1) * ∏ b ∈ B_set, v_aff b := by
  let R_aff := MvPolynomial (Fin m) ℂ
  let R_ell := EllipticAffineRing ℂ (0 : ℂ) (1 : ℂ) m
  let W := WeierstrassCoordRing ℂ (0 : ℂ) (1 : ℂ)
  let emb : R_aff →ₐ[ℂ] R_ell := affToEll (0 : ℂ) (1 : ℂ) m
  let Z_ell : Ideal R_ell := Z.map emb.toRingHom
  let I_ell : Ideal R_ell := I.map emb.toRingHom
  have hΔ01 : 4 * (0 : ℂ) ^ 3 + 27 * (1 : ℂ) ^ 2 ≠ 0 := by norm_num
  -- Prove `Z_ell.IsPrime` and `Z_ell.comap emb.toRingHom = Z` via `R_ell / Z_ell ↪ WeierstrassCoordRing K_aff 0 1`!
  let K_aff := FractionRing (R_aff ⧸ Z)
  let toK_aff : R_aff →ₐ[ℂ] K_aff :=
    (IsScalarTower.toAlgHom ℂ (R_aff ⧸ Z) K_aff).comp (Ideal.Quotient.mkₐ ℂ Z)
  let liftToWK : R_ell →+* WeierstrassCoordRing K_aff 0 1 :=
    MvPolynomial.eval₂Hom
      { toFun := fun u => ⟨u.p.map (algebraMap ℂ K_aff), u.q.map (algebraMap ℂ K_aff)⟩
        map_one' := by apply WeierstrassCoordRing.ext <;> simp
        map_mul' := fun u v => by
          apply WeierstrassCoordRing.ext
          · simp [WeierstrassCoordRing.mul_p, weierstrassCubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
          · simp [WeierstrassCoordRing.mul_q, Polynomial.map_add, Polynomial.map_mul]
        map_zero' := by apply WeierstrassCoordRing.ext <;> simp
        map_add' := fun u v => by apply WeierstrassCoordRing.ext <;> simp }
      (fun i => WeierstrassCoordRing.ofBase 0 1 (toK_aff (MvPolynomial.X i)))
  have hker_lift : RingHom.ker liftToWK = Z_ell := by
    -- `liftToWK f = 0 ↔ ∀ n, toK_aff (p_n f) = 0 ∧ toK_aff (q_n f) = 0 ↔ f ∈ Z_ell`!
    let coeffP : ℕ → R_ell → R_aff := fun n f =>
      ∑ α ∈ f.support, MvPolynomial.monomial α ((f.coeff α).p.coeff n)
    let coeffQ : ℕ → R_ell → R_aff := fun n f =>
      ∑ α ∈ f.support, MvPolynomial.monomial α ((f.coeff α).q.coeff n)
    have hcoeffP_eq : ∀ n (f : R_ell), (liftToWK f).p.coeff n = toK_aff (coeffP n f) := by
      intro n f
      have hsum : ∀ s : Finset (Fin m →₀ ℕ),
          (liftToWK (∑ α ∈ s, MvPolynomial.monomial α (f.coeff α))).p.coeff n =
            toK_aff (∑ α ∈ s, MvPolynomial.monomial α ((f.coeff α).p.coeff n)) := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert α s hα ih =>
          rw [Finset.sum_insert hα, Finset.sum_insert hα, map_add, map_add, WeierstrassCoordRing.add_p,
            Polynomial.coeff_add, ih]
          congr 1
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, map_prod]
          have hprod : ∏ i : Fin m, liftToWK ((MvPolynomial.X i : R_ell) ^ α i) =
              WeierstrassCoordRing.ofBase 0 1 (∏ i : Fin m, toK_aff ((MvPolynomial.X i : R_aff) ^ α i)) := by
            have hofBase_prod : ∀ t : Finset (Fin m),
                ∏ i ∈ t, liftToWK ((MvPolynomial.X i : R_ell) ^ α i) =
                  WeierstrassCoordRing.ofBase 0 1 (∏ i ∈ t, toK_aff ((MvPolynomial.X i : R_aff) ^ α i)) := by
              intro t; induction t using Finset.induction with
              | empty => apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
              | insert i t hi iht =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi, iht, map_pow, map_pow]
                have hXi : liftToWK (MvPolynomial.X i) = WeierstrassCoordRing.ofBase 0 1 (toK_aff (MvPolynomial.X i)) :=
                  MvPolynomial.eval₂Hom_X' _ _ i
                rw [hXi, ← map_pow (WeierstrassCoordRing.ofBase (R := K_aff) 0 1),
                  ← map_mul (WeierstrassCoordRing.ofBase (R := K_aff) 0 1)]
            exact hofBase_prod Finset.univ
          rw [hprod, MvPolynomial.eval₂Hom_C]
          simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            WeierstrassCoordRing.mul_p, WeierstrassCoordRing.ofBase, mul_zero, add_zero,
            Polynomial.coeff_mul_C, Polynomial.coeff_map]
          have hC : toK_aff (MvPolynomial.C ((f.coeff α).p.coeff n)) = algebraMap ℂ K_aff ((f.coeff α).p.coeff n) :=
            toK_aff.commutes _
          rw [hC, mul_comm]
      conv_lhs => rw [f.as_sum]
      exact hsum f.support
    have hcoeffQ_eq : ∀ n (f : R_ell), (liftToWK f).q.coeff n = toK_aff (coeffQ n f) := by
      intro n f
      have hsum : ∀ s : Finset (Fin m →₀ ℕ),
          (liftToWK (∑ α ∈ s, MvPolynomial.monomial α (f.coeff α))).q.coeff n =
            toK_aff (∑ α ∈ s, MvPolynomial.monomial α ((f.coeff α).q.coeff n)) := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert α s hα ih =>
          rw [Finset.sum_insert hα, Finset.sum_insert hα, map_add, map_add, WeierstrassCoordRing.add_q,
            Polynomial.coeff_add, ih]
          congr 1
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, map_prod]
          have hprod : ∏ i : Fin m, liftToWK ((MvPolynomial.X i : R_ell) ^ α i) =
              WeierstrassCoordRing.ofBase 0 1 (∏ i : Fin m, toK_aff ((MvPolynomial.X i : R_aff) ^ α i)) := by
            have hofBase_prod : ∀ t : Finset (Fin m),
                ∏ i ∈ t, liftToWK ((MvPolynomial.X i : R_ell) ^ α i) =
                  WeierstrassCoordRing.ofBase 0 1 (∏ i ∈ t, toK_aff ((MvPolynomial.X i : R_aff) ^ α i)) := by
              intro t; induction t using Finset.induction with
              | empty => apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
              | insert i t hi iht =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi, iht, map_pow, map_pow]
                have hXi : liftToWK (MvPolynomial.X i) = WeierstrassCoordRing.ofBase 0 1 (toK_aff (MvPolynomial.X i)) :=
                  MvPolynomial.eval₂Hom_X' _ _ i
                rw [hXi, ← map_pow (WeierstrassCoordRing.ofBase (R := K_aff) 0 1),
                  ← map_mul (WeierstrassCoordRing.ofBase (R := K_aff) 0 1)]
            exact hofBase_prod Finset.univ
          rw [hprod, MvPolynomial.eval₂Hom_C]
          simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            WeierstrassCoordRing.mul_q, WeierstrassCoordRing.ofBase, mul_zero, zero_add,
            Polynomial.coeff_mul_C, Polynomial.coeff_map]
          have hC : toK_aff (MvPolynomial.C ((f.coeff α).q.coeff n)) = algebraMap ℂ K_aff ((f.coeff α).q.coeff n) :=
            toK_aff.commutes _
          rw [hC, mul_comm]
      conv_lhs => rw [f.as_sum]
      exact hsum f.support
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hpZ : ∀ n, coeffP n f ∈ Z := fun n => by
        have h0 : toK_aff (coeffP n f) = 0 := by rw [← hcoeffP_eq, hf]; simp
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R_aff ⧸ Z) K_aff (by rw [map_zero]; exact h0))
      have hqZ : ∀ n, coeffQ n f ∈ Z := fun n => by
        have h0 : toK_aff (coeffQ n f) = 0 := by rw [← hcoeffQ_eq, hf]; simp
        exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R_aff ⧸ Z) K_aff (by rw [map_zero]; exact h0))
      let N_max : ℕ := f.support.sup (fun α => max (f.coeff α).p.natDegree (f.coeff α).q.natDegree) + 1
      have hf_recon : f = (∑ n ∈ Finset.range N_max, MvPolynomial.C (WeierstrassCoordRing.xGen 0 1 ^ n) * emb (coeffP n f)) +
          (∑ n ∈ Finset.range N_max, MvPolynomial.C (WeierstrassCoordRing.yGen 0 1 * WeierstrassCoordRing.xGen 0 1 ^ n) * emb (coeffQ n f)) := by
        apply MvPolynomial.ext; intro α
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
        have hP_c : ∀ n, (MvPolynomial.C (WeierstrassCoordRing.xGen 0 1 ^ n) * emb (coeffP n f)).coeff α =
            WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).p.coeff n) := by
          intro n
          rw [MvPolynomial.coeff_C_mul]
          congr 1
          change (MvPolynomial.map (WeierstrassCoordRing.ofBase 0 1) (coeffP n f)).coeff α = _
          rw [MvPolynomial.coeff_map]
          have hc : (coeffP n f).coeff α = (f.coeff α).p.coeff n := by
            dsimp only [coeffP, R_aff]
            rw [MvPolynomial.coeff_sum]
            simp_rw [MvPolynomial.coeff_monomial]
            by_cases hα : α ∈ f.support
            · rw [Finset.sum_eq_single α]
              · simp
              · intro β _ hβα; exact ite_eq_right_iff.mpr fun h => absurd h hβα
              · intro h; exact absurd hα h
            · rw [Finset.sum_eq_zero]
              · rw [MvPolynomial.notMem_support_iff.mp hα]; simp
              · intro β hβ; exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hβ) hα
          rw [hc]
        have hQ_c : ∀ n, (MvPolynomial.C (WeierstrassCoordRing.yGen 0 1 * WeierstrassCoordRing.xGen 0 1 ^ n) * emb (coeffQ n f)).coeff α =
            WeierstrassCoordRing.yGen 0 1 * WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).q.coeff n) := by
          intro n
          rw [MvPolynomial.coeff_C_mul]
          congr 1
          change (MvPolynomial.map (WeierstrassCoordRing.ofBase 0 1) (coeffQ n f)).coeff α = _
          rw [MvPolynomial.coeff_map]
          have hc : (coeffQ n f).coeff α = (f.coeff α).q.coeff n := by
            dsimp only [coeffQ, R_aff]
            rw [MvPolynomial.coeff_sum]
            simp_rw [MvPolynomial.coeff_monomial]
            by_cases hα : α ∈ f.support
            · rw [Finset.sum_eq_single α]
              · simp
              · intro β _ hβα; exact ite_eq_right_iff.mpr fun h => absurd h hβα
              · intro h; exact absurd hα h
            · rw [Finset.sum_eq_zero]
              · rw [MvPolynomial.notMem_support_iff.mp hα]; simp
              · intro β hβ; exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hβ) hα
          rw [hc]
        simp_rw [hP_c, hQ_c]
        have hxn : ∀ n : ℕ, WeierstrassCoordRing.xGen (R := ℂ) 0 1 ^ n = ⟨Polynomial.X ^ n, 0⟩ := fun n => by
          induction n with
          | zero => apply WeierstrassCoordRing.ext <;> rfl
          | succ n ih =>
            rw [pow_succ, ih, pow_succ]
            apply WeierstrassCoordRing.ext
            · change Polynomial.X ^ n * Polynomial.X + _ = _; simp
            · change Polynomial.X ^ n * 0 + 0 * Polynomial.X = 0; simp
        apply WeierstrassCoordRing.ext
        · have hp_s : ∀ (s : Finset ℕ) (h : ℕ → W), (∑ n ∈ s, h n).p = ∑ n ∈ s, (h n).p := fun s h => by
            induction s using Finset.induction with
            | empty => rfl
            | insert n s hn ih => rw [Finset.sum_insert hn, Finset.sum_insert hn]; change (h n).p + _ = _; rw [ih]
          rw [WeierstrassCoordRing.add_p, hp_s, hp_s]
          have hq0 : ∑ n ∈ Finset.range N_max,
              (WeierstrassCoordRing.yGen 0 1 * WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).q.coeff n)).p = 0 :=
            Finset.sum_eq_zero fun n _ => by
              simp only [hxn n, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
                WeierstrassCoordRing.yGen, WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                zero_mul, mul_zero, add_zero]
          rw [hq0, add_zero]
          have hp_term : ∀ n, (WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).p.coeff n)).p =
              Polynomial.monomial n ((f.coeff α).p.coeff n) := fun n => by
            simp only [hxn n, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              zero_mul, mul_zero, add_zero]
            rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
          simp_rw [hp_term]
          by_cases hα : α ∈ f.support
          · have hlt : (f.coeff α).p.natDegree < N_max :=
              Nat.lt_succ_of_le ((le_max_left _ _).trans (Finset.le_sup (f := fun α => max (f.coeff α).p.natDegree (f.coeff α).q.natDegree) hα))
            exact (Polynomial.sum_monomial_eq (f.coeff α).p).symm.trans (Finset.sum_subset (fun n hn =>
              Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp n hn) hlt))
              (fun n _ hn => by simp [Polynomial.notMem_support_iff.mp hn]))
          · rw [MvPolynomial.notMem_support_iff.mp hα]; simp
        · have hq_s : ∀ (s : Finset ℕ) (h : ℕ → W), (∑ n ∈ s, h n).q = ∑ n ∈ s, (h n).q := fun s h => by
            induction s using Finset.induction with
            | empty => rfl
            | insert n s hn ih => rw [Finset.sum_insert hn, Finset.sum_insert hn]; change (h n).q + _ = _; rw [ih]
          rw [WeierstrassCoordRing.add_q, hq_s, hq_s]
          have hp0 : ∑ n ∈ Finset.range N_max,
              (WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).p.coeff n)).q = 0 :=
            Finset.sum_eq_zero fun n _ => by
              simp only [hxn n, WeierstrassCoordRing.mul_q, WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                zero_mul, mul_zero, add_zero]
          rw [hp0, zero_add]
          have hq_term : ∀ n, (WeierstrassCoordRing.yGen 0 1 * WeierstrassCoordRing.xGen 0 1 ^ n * WeierstrassCoordRing.ofBase 0 1 ((f.coeff α).q.coeff n)).q =
              Polynomial.monomial n ((f.coeff α).q.coeff n) := fun n => by
            simp only [hxn n, WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
              WeierstrassCoordRing.yGen, WeierstrassCoordRing.ofBase, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              zero_mul, mul_zero, one_mul, add_zero, zero_add]
            rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
          simp_rw [hq_term]
          by_cases hα : α ∈ f.support
          · have hlt : (f.coeff α).q.natDegree < N_max :=
              Nat.lt_succ_of_le ((le_max_right _ _).trans (Finset.le_sup (f := fun α => max (f.coeff α).p.natDegree (f.coeff α).q.natDegree) hα))
            exact (Polynomial.sum_monomial_eq (f.coeff α).q).symm.trans (Finset.sum_subset (fun n hn =>
              Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp n hn) hlt))
              (fun n _ hn => by simp [Polynomial.notMem_support_iff.mp hn]))
          · rw [MvPolynomial.notMem_support_iff.mp hα]; simp
      rw [hf_recon]
      exact Z_ell.add_mem
        (Ideal.sum_mem Z_ell fun n _ => Ideal.mul_mem_left Z_ell _ (Ideal.mem_map_of_mem _ (hpZ n)))
        (Ideal.sum_mem Z_ell fun n _ => Ideal.mul_mem_left Z_ell _ (Ideal.mem_map_of_mem _ (hqZ n)))
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have hlift_emb : ∀ g : R_aff, liftToWK (emb g) = WeierstrassCoordRing.ofBase 0 1 (toK_aff g) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c =>
          have hC : emb (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase 0 1 c) := by
            unfold emb affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
          have hC2 : toK_aff (MvPolynomial.C c) = algebraMap ℂ K_aff c := toK_aff.commutes c
          rw [hC, hC2, MvPolynomial.eval₂Hom_C]
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
        | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, ← map_add, ← map_add]
        | mul_X g i hg_ih =>
          have hXi : liftToWK (emb (MvPolynomial.X i)) = WeierstrassCoordRing.ofBase 0 1 (toK_aff (MvPolynomial.X i)) := by
            rw [show emb (MvPolynomial.X i) = MvPolynomial.X i from affToEll_X 0 1 m i]
            exact MvPolynomial.eval₂Hom_X' _ _ i
          rw [map_mul, map_mul, hg_ih, hXi, ← map_mul, ← map_mul]
      change liftToWK (emb f) = 0
      rw [hlift_emb f]
      have h0 : toK_aff f = 0 := by
        change algebraMap (R_aff ⧸ Z) K_aff (Ideal.Quotient.mk Z f) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hf, map_zero]
      rw [h0]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
  haveI : Z_ell.IsPrime := by
    rw [← hker_lift]; exact RingHom.ker_isPrime liftToWK
  have hZ_ell_comap : Z_ell.comap emb.toRingHom = Z := by
    apply le_antisymm
    · intro f hf
      rw [Ideal.mem_comap, ← hker_lift, RingHom.mem_ker] at hf
      have hlift_emb : ∀ g : R_aff, liftToWK (emb g) = WeierstrassCoordRing.ofBase 0 1 (toK_aff g) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c =>
          have hC : emb (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase 0 1 c) := by
            unfold emb affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
          have hC2 : toK_aff (MvPolynomial.C c) = algebraMap ℂ K_aff c := toK_aff.commutes c
          rw [hC, hC2, MvPolynomial.eval₂Hom_C]
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
        | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, ← map_add, ← map_add]
        | mul_X g i hg_ih =>
          have hXi : liftToWK (emb (MvPolynomial.X i)) = WeierstrassCoordRing.ofBase 0 1 (toK_aff (MvPolynomial.X i)) := by
            rw [show emb (MvPolynomial.X i) = MvPolynomial.X i from affToEll_X 0 1 m i]
            exact MvPolynomial.eval₂Hom_X' _ _ i
          rw [map_mul, map_mul, hg_ih, hXi, ← map_mul, ← map_mul]
      change liftToWK (emb f) = 0 at hf
      rw [hlift_emb f] at hf
      have h0 : toK_aff f = 0 := Polynomial.C_eq_zero.mp (congrArg WeierstrassCoordRing.p hf)
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective (R_aff ⧸ Z) K_aff (by rw [map_zero]; exact h0))
    · exact Ideal.le_comap_map
  have hZ_ell_min : Z_ell ∈ I_ell.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.map_mono hZ_min.1.2⟩, ?_⟩
    intro P ⟨hP_prime, hI_le_P⟩ hP_le_Z
    haveI := hP_prime
    have h1 : P.comap emb.toRingHom ≤ Z := by rw [← hZ_ell_comap]; exact Ideal.comap_mono hP_le_Z
    have h2 : I ≤ P.comap emb.toRingHom := Ideal.map_le_iff_le_comap.mp hI_le_P
    exact Ideal.map_le_iff_le_comap.mpr (hZ_min.2 ⟨Ideal.IsPrime.comap _, h2⟩ h1)
  -- Lift `g`, `M_Z`, `piv`, `B_set` into `R_ell` and `K_ell = FractionRing (R_ell ⧸ Z_ell)`!
  let K_ell := FractionRing (R_ell ⧸ Z_ell)
  let toK_ell : R_ell →ₐ[ℂ] K_ell :=
    (IsScalarTower.toAlgHom ℂ (R_ell ⧸ Z_ell) K_ell).comp (Ideal.Quotient.mkₐ ℂ Z_ell)
  let embQ : (R_aff ⧸ Z) →+* (R_ell ⧸ Z_ell) :=
    Ideal.Quotient.lift Z ((Ideal.Quotient.mk Z_ell).comp emb.toRingHom)
      (fun f hf => (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hf))
  have hembQ_inj : Function.Injective embQ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : emb f ∈ Z_ell := (Ideal.Quotient.eq_zero_iff_mem).mp hx
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [← hZ_ell_comap]; exact hf)
  let embK : K_aff →+* K_ell :=
    IsLocalization.lift (M := nonZeroDivisors (R_aff ⧸ Z))
      (g := (algebraMap (R_ell ⧸ Z_ell) K_ell).comp embQ)
      (fun s => isUnit_iff_ne_zero.mpr fun h0 => by
        rw [RingHom.comp_apply] at h0
        exact nonZeroDivisors.ne_zero s.2 (hembQ_inj (IsFractionRing.injective (R_ell ⧸ Z_ell) K_ell (by rw [h0, map_zero, map_zero]))))
  have hembK_toK : ∀ f : R_aff, embK (toK_aff f) = toK_ell (emb f) := fun f => by
    change embK (algebraMap (R_aff ⧸ Z) K_aff (Ideal.Quotient.mk Z f)) = _
    rw [IsLocalization.lift_eq]; rfl
  let g_ell : Fin n_g → R_ell := fun r => emb (g r)
  have hg_ell_span : Ideal.span (Set.range g_ell) = Z_ell := by
    simp only [Z_ell, ← hg_span, Ideal.map_span]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_range, g_ell]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨g r, ⟨r, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
  let M_ell : Matrix (Fin (k' + 1)) (Fin (m + 1)) K_ell :=
    Matrix.of fun r a => Fin.cases 0 (fun i => embK (M_Z r i)) a
  let piv_ell : Fin (k' + 1) → Fin (m + 1) := fun r => (piv r).succ
  have hRREF_ell : IsDescRREF M_ell piv_ell :=
    { piv_injective := fun r₁ r₂ h => hRREF.piv_injective (Fin.succ_injective m h)
      pivot_one := fun r => by simp [M_ell, piv_ell, hRREF.pivot_one r]
      pivot_col_zero := fun r s hrs => by simp [M_ell, piv_ell, hRREF.pivot_col_zero r s hrs]
      left_of_pivot_zero := fun r j hj => by
        refine Fin.cases (by simp [M_ell]) (fun i hi => ?_) j hj
        have hilt : piv r < i := Fin.succ_lt_succ_iff.mp hi
        simp [M_ell, hRREF.left_of_pivot_zero r i hilt] }
  have hspan_ell : Submodule.span K_ell (Set.range M_ell) =
      Submodule.span K_ell (Set.range ((ringJacobian g_ell).map toK_ell.toRingHom)) := by
    have hJ_col : ∀ (r : Fin n_g) (a : Fin (m + 1)),
        toK_ell (ringJacobian g_ell r a) =
          Fin.cases 0 (fun i => embK (toK_aff (MvPolynomial.pderiv i (g r)))) a := by
      intro r a
      refine Fin.cases ?_ (fun i => ?_) a
      · change toK_ell (deltaCoeff (emb (g r))) = 0
        have hemb_C : ∀ c : ℂ, emb (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase 0 1 c) := fun c => by
          unfold emb affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
        have hemb_X : ∀ j : Fin m, emb (MvPolynomial.X j) = MvPolynomial.X j := affToEll_X 0 1 m
        have hd0 : deltaCoeff (emb (g r)) = 0 := by
          induction (g r) using MvPolynomial.induction_on with
          | C c => rw [hemb_C c, deltaCoeff_C, WeierstrassCoordRing.delta_ofBase, map_zero]
          | add p q hp hq => rw [map_add, deltaCoeff_add, hp, hq, add_zero]
          | mul_X p j hp => rw [map_mul, hemb_X j, deltaCoeff_mul, hp, zero_mul, zero_add, deltaCoeff_X, mul_zero]
        rw [hd0, map_zero]
      · change toK_ell (MvPolynomial.pderiv i (emb (g r))) = embK (toK_aff (MvPolynomial.pderiv i (g r)))
        rw [hembK_toK]; congr 1
        have hemb_C : ∀ c : ℂ, emb (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase 0 1 c) := fun c => by
          unfold emb affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
        have hemb_X : ∀ j : Fin m, emb (MvPolynomial.X j) = MvPolynomial.X j := affToEll_X 0 1 m
        induction (g r) using MvPolynomial.induction_on with
        | C c => rw [hemb_C c, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp,
            hemb_X j, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
    let liftVec : (Fin m → K_aff) → (Fin (m + 1) → K_ell) := fun v a => Fin.cases 0 (fun i => embK (v i)) a
    have hM_eq : ∀ r, M_ell r = liftVec (M_Z r) := fun r => funext fun a => rfl
    have hJ_eq : ∀ r, ((ringJacobian g_ell).map toK_ell.toRingHom) r =
        liftVec (fun i => toK_aff (MvPolynomial.pderiv i (g r))) := fun r => funext fun a => hJ_col r a
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      have hmem : M_Z r ∈ Submodule.span K_aff (Set.range (Matrix.of fun (r : Fin n_g) (i : Fin m) =>
          toK_aff (MvPolynomial.pderiv i (g r)))) := by rw [← hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
      change M_Z r ∈ Submodule.span K_aff (Set.range (fun (r : Fin n_g) (i : Fin m) =>
          toK_aff (MvPolynomial.pderiv i (g r)))) at hmem
      rw [Submodule.mem_span_range_iff_exists_fun (R := K_aff)] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcomb : M_ell r = ∑ t : Fin n_g, embK (c t) • ((ringJacobian g_ell).map toK_ell.toRingHom) t := by
        ext a; rw [hM_eq r]
        refine Fin.cases (by simp [liftVec, hJ_col]) (fun i => ?_) a
        have hci := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
        simp only [liftVec, hJ_eq, Fin.cases_succ]
        rw [← hci, map_sum]; refine Finset.sum_congr rfl fun t _ => by rw [map_mul]
      rw [hcomb]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      have hmem : (fun i : Fin m => toK_aff (MvPolynomial.pderiv i (g r))) ∈ Submodule.span K_aff (Set.range M_Z) := by
        rw [hspan_M]; exact Submodule.subset_span ⟨r, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun (R := K_aff) (v := (M_Z : Fin (k' + 1) → Fin m → K_aff))] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcomb : ((ringJacobian g_ell).map toK_ell.toRingHom) r = ∑ t : Fin (k' + 1), embK (c t) • M_ell t := by
        ext a; rw [hJ_eq r]
        refine Fin.cases (by simp [liftVec, hM_eq]) (fun i => ?_) a
        have hci := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
        simp only [liftVec, hM_eq, Fin.cases_succ]
        rw [← hci, map_sum]; refine Finset.sum_congr rfl fun t _ => by rw [map_mul]
      rw [hcomb]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  -- `B_ell := B_set.image Fin.succ` is a frame normal basis for `M_ell`!
  let B_ell : Finset (Fin (m + 1)) := B_set.image Fin.succ
  have hB_ell_card : B_ell.card = k' + 1 := by
    rw [Finset.card_image_of_injective _ (Fin.succ_injective m), hB.1]
  have hB_ell : IsFrameNormalBasis M_ell B_ell := by
    let eB : Fin (k' + 1) ≃ B_set := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB.1])).symm
    let eB_ell : Fin (k' + 1) ≃ B_ell :=
      eB.trans ⟨fun b => ⟨b.1.succ, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩,
        fun b => ⟨b.1.pred (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2; exact hi ▸ Fin.succ_ne_zero i),
          by obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp b.2
             convert hi using 1; apply Fin.succ_injective; rw [Fin.succ_pred, heq.symm]⟩,
        fun b => Subtype.ext (by simp),
        fun b => Subtype.ext (Fin.succ_pred b.1 (by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2; exact hi ▸ Fin.succ_ne_zero i))⟩
    rw [isFrameNormalBasis_iff_det_ne_zero M_ell B_ell hB_ell_card eB_ell]
    -- The `(k'+1)×(k'+1)` matrix of `evalFrame M_ell` on `B_ell` is `embK` applied to `M_Z` on `B_set`!
    let N_aff : Matrix (Fin (k' + 1)) (Fin (k' + 1)) K_aff := Matrix.of fun r s => M_Z r (eB s).1
    have hN_aff_det : N_aff.det ≠ 0 := by
      have hli := hB.2
      intro hdet0
      obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hcomb : ∑ b : B_set, u (eB.symm b) • (fun r : Fin (k' + 1) => M_Z r b.1) = 0 := by
        ext r
        have hr := congrFun hu_mul r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
        rw [← Fintype.sum_equiv eB (fun s => u s * M_Z r (eB s).1) (fun b => u (eB.symm b) * M_Z r b.1) (fun s => by simp)]
        simpa [N_aff, mul_comm] using hr
      have hu0 := Fintype.linearIndependent_iff.mp hli (fun b => u (eB.symm b)) hcomb
      apply hu_ne; ext s; simpa using hu0 (eB s)
    have hmat_eq : Matrix.of (fun r s : Fin (k' + 1) => evalFrame M_ell r (eB_ell s).1) =
        N_aff.map embK := by
      ext r s
      simp only [Matrix.of_apply, Matrix.map_apply, N_aff]
      have hne0 : (eB_ell s).1 ≠ 0 := Fin.succ_ne_zero (eB s).1
      rw [evalFrame_of_ne_zero M_ell r hne0]
      rfl
    rw [hmat_eq]
    change (embK.mapMatrix N_aff).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h0 => hN_aff_det (embK.injective (by rw [h0, map_zero]))
  -- Choose `vFull := Fin.cons (M₀ + 1) v_aff` so `β 0 ≥ 1` is vacuously excluded from `jetCost vFull β ≤ M₀`!
  let vFull : Fin (m + 1) → ℝ := Fin.cons (M₀ + 1) v_aff
  have hvFull : ∀ a : Fin (m + 1), 0 < vFull a := Fin.cases (by simp only [vFull, Fin.cons_zero]; linarith) hv
  have hI_ell_van : ∀ f ∈ I_ell, ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β f ∈ Z_ell := by
    intro f hf
    refine Submodule.span_induction (p := fun y _ => ∀ β : Fin (m + 1) → ℕ, jetCost vFull β ≤ M₀ → frameIter β y ∈ Z_ell) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨p, hp, rfl⟩ β hβ
      have hβ0' : β 0 = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (β 0 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
        have hcost_ge : M₀ + 1 ≤ jetCost vFull β := by
          unfold jetCost; rw [Fin.sum_univ_succ]
          have hrest_nn : 0 ≤ ∑ i : Fin m, v_aff i * (β i.succ : ℝ) :=
            Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (Nat.cast_nonneg _)
          simp only [vFull, Fin.cons_zero, Fin.cons_succ]; nlinarith
        linarith
      have hcost_aff : ∑ i : Fin m, v_aff i * (β i.succ : ℝ) ≤ M₀ := by
        unfold jetCost at hβ; rw [Fin.sum_univ_succ, hβ0'] at hβ
        simpa [vFull] using hβ
      have hmemZ : pderivIterAff (fun i => β i.succ) p ∈ Z := hI_van p hp (fun i => β i.succ) hcost_aff
      -- Reuse `hfi_emb` argument for `β`!
      have hfold : frameIter β (emb p) = emb (pderivIterAff (fun i => β i.succ) p) := by
        unfold frameIter; rw [hβ0', Function.iterate_zero, id_eq]
        have hf2 : ∀ (l : List (Fin m)) (q : R_aff),
            l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i.succ] acc) (emb q) =
              emb (l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i.succ] acc) q) := by
          intro l; induction l with
          | nil => intro q; rfl
          | cons i tl ih =>
            intro q; simp only [List.foldr_cons, ih]
            have hiter : ∀ (n : ℕ) (r : R_aff), (MvPolynomial.pderiv i)^[n] (emb r) = emb ((MvPolynomial.pderiv i)^[n] r) := by
              intro n; induction n with
              | zero => intro r; rfl
              | succ n ihn =>
                intro r; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
                induction ((MvPolynomial.pderiv i)^[n] r) using MvPolynomial.induction_on with
                | C c =>
                  have hC : emb (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase 0 1 c) := by
                    unfold emb affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
                  rw [hC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
                | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
                | mul_X p₁ j hp₁ =>
                  rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp₁]
                  rw [show emb (MvPolynomial.X j) = MvPolynomial.X j from affToEll_X 0 1 m j,
                    MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
                  by_cases hij : j = i
                  · subst hij; simp
                  · simp [hij, Ne.symm hij]
            exact hiter (β i.succ) _
        exact hf2 (List.finRange m) p
      change frameIter β (emb p) ∈ Z_ell; rw [hfold]; exact Ideal.mem_map_of_mem _ hmemZ
    · intro β _; rw [frameIter_zero_fun]; exact Z_ell.zero_mem
    · intro x y _ _ hx hy β hβ; rw [frameIter_add_fun]; exact Z_ell.add_mem (hx β hβ) (hy β hβ)
    · intro r x _ hx β hβ
      exact frameIter_mul_mem_of_le (fun a => (hvFull a).le) (∑ b, β b) r x β M₀ rfl hβ hx
  have hG_ell_pol : ∀ f ∈ emb.toRingHom '' G_I, InPolarSectionSpace (1 : ℝ) w L_deg f := by
    rintro _ ⟨p, hp, rfl⟩
    exact affToEll_inPolarSectionSpace (hG_mem p hp)
  have hI_ell_span : I_ell = Ideal.span (emb.toRingHom '' G_I) := by dsimp only [I_ell]; rw [hI_span, Ideal.map_span]
  have h0_not_piv : (0 : Fin (m + 1)) ∉ Finset.univ.image piv_ell := by
    simp [piv_ell, Fin.succ_ne_zero]
  have hbd := transverse_weight_product_bound_case1 (A := 0) (B := 1) hΔ01 zero_lt_one hw hvFull
    hL hM₀ hI_ell_span hG_ell_pol Z_ell hZ_ell_min hI_ell_van g_ell hg_ell_span M_ell piv_ell
    hRREF_ell hspan_ell h0_not_piv B_ell hB_ell
  have hprod_piv : ∏ a ∈ Finset.univ.image piv_ell, Fin.cons (1 : ℝ) w a = ∏ a ∈ Finset.univ.image piv, w a := by
    rw [Finset.prod_image (fun _ _ _ _ h => hRREF_ell.piv_injective h), Finset.prod_image (fun _ _ _ _ h => hRREF.piv_injective h)]
    rfl
  have hprod_B : ∏ b ∈ B_ell, vFull b = ∏ b ∈ B_set, v_aff b := by
    simp only [B_ell]
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => Fin.succ_injective m h)]
    rfl
  rwa [hprod_piv, hprod_B] at hbd

set_option maxHeartbeats 800000 in
/-- **Unconditional All-Cases Origin-Period Local Curve Inequality
(`originPeriod_local_curve_ineq_unconditional`):**
Discharges BOTH `hbezout_smooth` AND `hbezout_aff` (and `hfiber_off_line`, `hcolength`)
100% unconditionally for ANY `Γ : ConcreteCurveModel A_c B_c P.m`! -/
theorem originPeriod_local_curve_ineq_unconditional
    {e k₀_gen M_gen : ℕ} (he : 1 ≤ e) {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hC_cheb : 0 ≤ C_cheb) (hC_tot : 0 ≤ C_tot)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hw₀_le : (P.w₀ : ℝ) ≤ w₁)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (i₀ j_max : Fin P.m) (hwi₀_le : w i₀ ≤ w₁) (hwₘ_le : wₘ ≤ w j_max)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_ne : ∀ j : Fin P.m, r_vec j ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_c1 : ∀ lam, (g_cent lam j_max).coeff 1 ≠ 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_aff_inj : Function.Injective fun lam : Fin P.K => (P_pts lam).c := fun l₁ l₂ h => by
    have hc : (P_pts l₁).c i₀ = (P_pts l₂).c i₀ := congrFun h i₀
    rw [hP_c l₁ i₀, hP_c l₂ i₀] at hc
    exact hlam_inj (mul_right_cancel₀ (hr_ne i₀) hc)
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_aff_inj (by dsimp only; rw [h])
  by_cases hX_all_const :
      ∀ j : Fin P.m, ∃ c : ℂ, MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∈ Γ.p
  · exact concrete_originPeriod_vertical_fiber_ineq P hw hw₁ hwₘ hw₀_le hsep2 j_max hwₘ_le
      hR M hphi P_pts hP_aff_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent hg_c1
      gens hspan Γ hX_all_const
  · by_cases hx_const : IsConstOnCurve Γ
    · by_cases h_line : ∀ j : Fin P.m,
          MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j / r_vec i₀)) *
            MvPolynomial.X i₀ ∈ Γ.p
      · exact concrete_originPeriod_periodLine_ineq P hw hw₁ hwₘ hsep2 i₀ j_max hwi₀_le hwₘ_le
          hR M hphi lam_val hlam_inj r_vec (hr_ne i₀) (hr_ne j_max) P_pts hP_c d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
          g_cent hg_cent gens hspan Γ hx_const h_line
      · by_cases h_single : ∃ lam₀ : Fin P.K,
            ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀)
        · exact concrete_originPeriod_singleCentre_ineq P hw hR M hphi P_pts hP_inj
            d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hx_const h_single
        · -- Case 3: Constant elliptic fiber, off-line, hitting `≥ 2` centres!
          -- Run the pure-affine threshold prime + `aff_transverse_weight_product_bound`!
          by_contra hlt
          push Not at hlt
          set S_cent := centresPlaceFinset Γ P_pts
          set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
          have hd_nn : 0 ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
            curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)
          have hH_pos : 0 < H_sum := by
            have h1σ : 0 < 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
            nlinarith
          have hS_ne : S_cent.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : H_sum = 0 := by simp [H_sum, hemp]
            linarith
          have hvol_aff := nonCircular_affine_hvol he hC_cheb hC_tot P
          obtain ⟨N₀, hN₀_pos, F_N, hF_ne, hF_mem, hF_van⟩ :=
            exists_nonzero_affine_aux_poly P.hm_ge1 P.hK_ge1 P.hθ0 (nonCircularSigma_pos_real P) hw
              hvol_aff (fun lam => (P_pts lam).c)
          have hderiv_van : ∀ γ : Fin P.m → ℕ,
              ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ) ≤ (nonCircularSigma P : ℝ) * N₀ →
              pderivIterAff γ F_N ∈ affCurvePrime Γ := fun γ hγ =>
            affine_deriv_vanishes_on_curve P hw hR M hphi P_pts hP_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
              g_cent hg_cent gens hspan Γ hx_const hlt hN₀_pos
              (by linarith [nonCircularSigma_pos_real P]) hF_mem hF_van γ hγ
          -- Build persistent threshold prime `Z` of `MvPolynomial (Fin P.m) ℂ` using `δ_aff = σ / (m + 2)`!
          let σ : ℝ := (nonCircularSigma P : ℝ)
          let δ_aff : ℝ := σ / ((P.m + 2 : ℕ) : ℝ)
          let v_aff : Fin P.m → ℝ := fun i => w i / (P.θ : ℝ)
          have hv_aff_pos : ∀ i : Fin P.m, 0 < v_aff i := fun i => div_pos (hw i) P.hθ0
          have hσ_pos : 0 < σ := nonCircularSigma_pos_real P
          have hδ_aff_pos : 0 < δ_aff := div_pos hσ_pos (by positivity)
          let I_aff : ℕ → Ideal (MvPolynomial (Fin P.m) ℂ) := fun r =>
            Ideal.span { f | ∃ γ : Fin P.m → ℕ, (∑ i : Fin P.m, v_aff i * (γ i : ℝ)) ≤ (r : ℝ) * δ_aff * N₀ ∧ f = pderivIterAff γ F_N }
          have hI_aff_mono : ∀ {a b : ℕ}, a ≤ b → I_aff a ≤ I_aff b := fun {a b} hab => by
            apply Ideal.span_mono
            rintro _ ⟨γ, hγ, rfl⟩
            exact ⟨γ, hγ.trans (by
              have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
              nlinarith [mul_pos hδ_aff_pos hN₀_pos]), rfl⟩
          have hI_aff_le_p : ∀ r ≤ P.m + 2, I_aff r ≤ affCurvePrime Γ := by
            intro r hr
            rw [Ideal.span_le]
            rintro _ ⟨γ, hγ, rfl⟩
            apply hderiv_van γ
            refine hγ.trans ?_
            have hr' : (r : ℝ) ≤ ((P.m + 2 : ℕ) : ℝ) := by exact_mod_cast hr
            have hmul : (r : ℝ) * δ_aff ≤ σ := by
              simp only [δ_aff]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((P.m + 2 : ℕ) : ℝ))]
              nlinarith
            nlinarith
          have hF_in_I0 : F_N ∈ I_aff 0 :=
            Ideal.subset_span ⟨0, by simp, (pderivIterAff_zero F_N).symm⟩
          -- Backwards chain of minimal primes `Z_0 ≤ Z_1 ≤ ... ≤ Z_{m+1} ≤ affCurvePrime Γ`:
          have hchain : ∃ Zs : Fin (P.m + 2) → Ideal (MvPolynomial (Fin P.m) ℂ),
              (∀ j : Fin (P.m + 2), Zs j ∈ (I_aff j.val).minimalPrimes) ∧
              (∀ j : Fin (P.m + 1), Zs j.castSucc ≤ Zs j.succ) ∧
              Zs ⟨P.m + 1, Nat.lt_succ_self _⟩ ≤ affCurvePrime Γ := by
            have hback : ∀ d : ℕ, d ≤ P.m + 1 →
                ∃ W : Fin (d + 1) → Ideal (MvPolynomial (Fin P.m) ℂ),
                  (∀ j : Fin (d + 1), W j ∈ (I_aff (P.m + 1 - d + j.val)).minimalPrimes) ∧
                  (∀ j : Fin d, W j.castSucc ≤ W j.succ) ∧
                  W ⟨d, Nat.lt_succ_self d⟩ ≤ affCurvePrime Γ := by
              intro d hd
              induction d with
              | zero =>
                obtain ⟨Z_top, hZ_top_min, hZ_top_le⟩ :=
                  Ideal.exists_minimalPrimes_le (J := affCurvePrime Γ) (hI_aff_le_p (P.m + 1) (by omega))
                exact ⟨fun _ => Z_top, fun j => by simpa [Fin.eq_zero j] using hZ_top_min, fun j => Fin.elim0 j, hZ_top_le⟩
              | succ d ih =>
                obtain ⟨W, hW_min, hW_mono, hW_top⟩ := ih (Nat.le_of_succ_le hd)
                have hW0_prime : (W 0).IsPrime := (hW_min 0).1.1
                have hI_le_W0 : I_aff (P.m + 1 - (d + 1)) ≤ W 0 :=
                  (hI_aff_mono (by omega : P.m + 1 - (d + 1) ≤ P.m + 1 - d + 0)).trans (hW_min 0).1.2
                obtain ⟨Z_prev, hZ_prev_min, hZ_prev_le⟩ := Ideal.exists_minimalPrimes_le (J := W 0) hI_le_W0
                refine ⟨Fin.cons Z_prev W, ?_, ?_, ?_⟩
                · intro j
                  refine Fin.cases ?_ (fun j' => ?_) j
                  · simpa using hZ_prev_min
                  · have hidx : P.m + 1 - (d + 1) + j'.succ.val = P.m + 1 - d + j'.val := by simp; omega
                    rw [hidx]; exact hW_min j'
                · intro j
                  refine Fin.cases ?_ (fun j' => ?_) j
                  · simpa using hZ_prev_le
                  · exact hW_mono j'
                · exact hW_top
            obtain ⟨W, hW_min, hW_mono, hW_top⟩ := hback (P.m + 1) le_rfl
            exact ⟨W, fun j => by simpa using hW_min j, hW_mono, hW_top⟩
          obtain ⟨Zs, hZs_min, hZs_mono, hZs_top⟩ := hchain
          -- Pigeonhole on Krull height: `1 ≤ (Zs j).height ≤ m`, so `∃ r ≤ m, Zs r = Zs (r + 1)`!
          have hZs_le_top : ∀ j : Fin (P.m + 2), Zs j ≤ Zs ⟨P.m + 1, Nat.lt_succ_self _⟩ := by
            intro j
            have hstep : ∀ a b : ℕ, (ha : a < P.m + 2) → (hb : b < P.m + 2) → a ≤ b →
                Zs ⟨a, ha⟩ ≤ Zs ⟨b, hb⟩ := by
              intro a b ha hb hab
              induction b with
              | zero =>
                have ha0 : a = 0 := by omega
                subst ha0
                exact le_rfl
              | succ b ih =>
                rcases eq_or_lt_of_le hab with rfl | hlt'
                · exact le_rfl
                · exact (ih (by omega) (by omega)).trans (hZs_mono ⟨b, by omega⟩)
            exact hstep j.val (P.m + 1) j.isLt (Nat.lt_succ_self _) (by omega)
          have hZs_ht_le : ∀ j : Fin (P.m + 2), (Zs j).height ≤ P.m := by
            intro j
            haveI : (Zs j).IsPrime := (hZs_min j).1.1
            have hle_dim : (Zs j).height ≤ ringKrullDim (MvPolynomial (Fin P.m) ℂ) := by
              exact Ideal.height_le_ringKrullDim_of_ne_top (hZs_min j).1.1.ne_top
            have hdim : ringKrullDim (MvPolynomial (Fin P.m) ℂ) = (P.m : WithBot ℕ∞) := by
              rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
            have hle_wb : ((Zs j).height : WithBot ℕ∞) ≤ (P.m : WithBot ℕ∞) := hdim ▸ hle_dim
            exact_mod_cast hle_wb
          have hZs_ht_pos : ∀ j : Fin (P.m + 2), 1 ≤ (Zs j).height := by
            intro j
            haveI : (Zs j).IsPrime := (hZs_min j).1.1
            have hF_mem_j : F_N ∈ Zs j := (hZs_min j).1.2 (hI_aff_mono (Nat.zero_le j.val) hF_in_I0)
            have hne_bot : Zs j ≠ ⊥ := fun hbot => hF_ne (by rwa [hbot, Ideal.mem_bot] at hF_mem_j)
            haveI : (⊥ : Ideal (MvPolynomial (Fin P.m) ℂ)).IsPrime := Ideal.isPrime_bot
            have hlt : (⊥ : Ideal (MvPolynomial (Fin P.m) ℂ)).height < (Zs j).height :=
              Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.mpr hne_bot)
            exact Order.one_le_iff_pos.mpr (lt_of_le_of_lt bot_le hlt)
          have hex_eq : ∃ r : Fin (P.m + 1), Zs r.castSucc = Zs r.succ := by
            by_contra hstrict
            push Not at hstrict
            have hlt_ht : ∀ j : Fin (P.m + 1), (Zs j.castSucc).height < (Zs j.succ).height := fun j => by
              haveI := (hZs_min j.castSucc).1.1
              haveI := (hZs_min j.succ).1.1
              exact Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne (hZs_mono j) (hstrict j))
            have hge : ∀ a : ℕ, (ha : a < P.m + 2) → (a + 1 : ℕ∞) ≤ (Zs ⟨a, ha⟩).height := by
              intro a ha; induction a with
              | zero => simpa using hZs_ht_pos ⟨0, ha⟩
              | succ a ih =>
                have h1 := ih (by omega)
                have h2 := hlt_ht ⟨a, by omega⟩
                have h3 : (a + 1 : ℕ∞) < (Zs ⟨a + 1, ha⟩).height := lt_of_le_of_lt h1 h2
                rw [Nat.cast_add, Nat.cast_one]
                exact Order.add_one_le_of_lt h3
            have htop_ge := hge (P.m + 1) (Nat.lt_succ_self _)
            have htop_le := hZs_ht_le ⟨P.m + 1, Nat.lt_succ_self _⟩
            have : ((P.m + 2 : ℕ) : ℕ∞) ≤ (P.m : ℕ∞) := htop_ge.trans htop_le
            have : P.m + 2 ≤ P.m := by exact_mod_cast this
            omega
          obtain ⟨r_fin, hr_eq⟩ := hex_eq
          let Z := Zs r_fin.castSucc
          haveI : Z.IsPrime := (hZs_min r_fin.castSucc).1.1
          have hZ_min : Z ∈ (I_aff r_fin.val).minimalPrimes := hZs_min r_fin.castSucc
          have hZ_le_p : Z ≤ affCurvePrime Γ := (hZs_le_top r_fin.castSucc).trans hZs_top
          have hI_succ_le_Z : I_aff (r_fin.val + 1) ≤ Z := by
            change I_aff (r_fin.val + 1) ≤ Zs r_fin.castSucc
            rw [hr_eq]; exact (hZs_min r_fin.succ).1.2
          have hF_in_Z : F_N ∈ Z := hZ_min.1.2 (hI_aff_mono (Nat.zero_le _) hF_in_I0)
          have hZ_ne_bot : Z ≠ ⊥ := fun hbot => hF_ne (by rwa [hbot, Ideal.mem_bot] at hF_in_Z)
          -- Show `∀ f ∈ I_aff r_fin.val, ∀ β, cost β ≤ δ_aff * N₀ → pderivIterAff β f ∈ Z`!
          have hI_aff_van : ∀ f ∈ I_aff r_fin.val, ∀ β : Fin P.m → ℕ,
              (∑ i : Fin P.m, v_aff i * (β i : ℝ)) ≤ δ_aff * N₀ → pderivIterAff β f ∈ Z := by
            -- By Leibniz rule on `pderivIterAff` (same as `frameIter_mul_mem_of_le`)!
            have hpd_comp : ∀ (β γ : Fin P.m → ℕ) (p : MvPolynomial (Fin P.m) ℂ),
                pderivIterAff β (pderivIterAff γ p) = pderivIterAff (β + γ) p :=
              fun β γ p => (pderivIterAff_add_idx β γ p).symm
            have hpd_mul : ∀ (β : Fin P.m → ℕ) (r x : MvPolynomial (Fin P.m) ℂ),
                (∀ γ : Fin P.m → ℕ, (∀ i, γ i ≤ β i) → pderivIterAff γ x ∈ Z) →
                pderivIterAff β (r * x) ∈ Z := by
              -- Induct on `∑ i, β i`!
              intro β
              suffices h : ∀ (N_ord : ℕ) (β : Fin P.m → ℕ), (∑ i : Fin P.m, β i) = N_ord →
                  ∀ (r x : MvPolynomial (Fin P.m) ℂ),
                    (∀ γ : Fin P.m → ℕ, (∀ i, γ i ≤ β i) → pderivIterAff γ x ∈ Z) →
                    pderivIterAff β (r * x) ∈ Z from h (∑ i, β i) β rfl
              intro N_ord; induction N_ord with
              | zero =>
                intro β hβ0 r x hx
                have hβ_eq : β = 0 := funext fun i => Nat.le_zero.mp (hβ0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
                rw [hβ_eq, pderivIterAff_zero]
                exact Ideal.mul_mem_left Z r (by simpa [pderivIterAff_zero] using hx 0 (fun _ => Nat.zero_le _))
              | succ n ih =>
                intro β hβn r x hx
                obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin P.m, 0 < β i₀ := by
                  by_contra h; push Not at h
                  have : ∑ i : Fin P.m, β i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (h i)
                  omega
                let β' : Fin P.m → ℕ := Function.update β i₀ (β i₀ - 1)
                have hβ_eq : β = β' + Pi.single i₀ 1 := by
                  ext i; simp only [Pi.add_apply, β', Function.update_apply, Pi.single_apply]
                  split_ifs with h
                  · subst h; omega
                  · omega
                have hsum_β' : ∑ i : Fin P.m, β' i = n := by
                  have := congrArg (fun f : Fin P.m → ℕ => ∑ i : Fin P.m, f i) hβ_eq
                  simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
                  omega
                have hpd1 : ∀ q : MvPolynomial (Fin P.m) ℂ, pderivIterAff (Pi.single i₀ 1) q = MvPolynomial.pderiv i₀ q := by
                  intro q
                  have hfold : ∀ (l : List (Fin P.m)) (r : MvPolynomial (Fin P.m) ℂ),
                      l.Nodup →
                      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[(Pi.single i₀ 1 : Fin P.m → ℕ) i] acc) r =
                        if i₀ ∈ l then MvPolynomial.pderiv i₀ r else r := by
                    intro l; induction l with
                    | nil => intro r _; simp
                    | cons j tl ih' =>
                      intro r hnd
                      rw [List.nodup_cons] at hnd
                      simp only [List.foldr_cons, ih' r hnd.2, List.mem_cons]
                      by_cases hji : j = i₀
                      · subst hji; simp [hnd.1]
                      · simp [hji, Ne.symm hji]
                  unfold pderivIterAff; simpa using hfold (List.finRange P.m) q (List.nodup_finRange P.m)
                rw [hβ_eq, ← hpd_comp, hpd1, MvPolynomial.pderiv_mul]
                have hpd_add : ∀ p₁ p₂, pderivIterAff β' (p₁ + p₂) = pderivIterAff β' p₁ + pderivIterAff β' p₂ := by
                  intro p₁ p₂
                  have hf : ∀ (l : List (Fin P.m)) (q₁ q₂ : MvPolynomial (Fin P.m) ℂ),
                      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β' i] acc) (q₁ + q₂) =
                        l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β' i] acc) q₁ +
                        l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β' i] acc) q₂ := by
                    intro l; induction l with
                    | nil => intro _ _; rfl
                    | cons i tl ih' =>
                      intro q₁ q₂; simp only [List.foldr_cons, ih']
                      have hia : ∀ (k : ℕ) (a b : MvPolynomial (Fin P.m) ℂ),
                          (MvPolynomial.pderiv i)^[k] (a + b) = (MvPolynomial.pderiv i)^[k] a + (MvPolynomial.pderiv i)^[k] b := by
                        intro k; induction k with
                        | zero => intro _ _; rfl
                        | succ k ihk => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, map_add]
                      exact hia (β' i) _ _
                  exact hf (List.finRange P.m) p₁ p₂
                rw [hpd_add]
                refine Z.add_mem ?_ ?_
                · refine ih β' hsum_β' (MvPolynomial.pderiv i₀ r) x fun γ hγ => ?_
                  exact hx γ fun i => by
                    have h1 := hγ i
                    simp only [β', Function.update_apply] at h1
                    split_ifs at h1 with h
                    · subst h; omega
                    · exact h1
                · refine ih β' hsum_β' r (MvPolynomial.pderiv i₀ x) fun γ hγ => ?_
                  rw [← hpd1 x, hpd_comp]
                  exact hx (γ + Pi.single i₀ 1) fun i => by
                    have h1 := hγ i
                    simp only [Pi.add_apply, Pi.single_apply, β', Function.update_apply] at h1 ⊢
                    split_ifs at h1 ⊢ with h
                    · subst h; omega
                    · omega
            intro f hf
            refine Submodule.span_induction
              (p := fun y _ => ∀ β : Fin P.m → ℕ, (∑ i : Fin P.m, v_aff i * (β i : ℝ)) ≤ δ_aff * N₀ → pderivIterAff β y ∈ Z)
              ?_ ?_ ?_ ?_ hf
            · rintro _ ⟨γ, hγ, rfl⟩ β hβ
              rw [hpd_comp]
              apply hI_succ_le_Z
              refine Ideal.subset_span ⟨β + γ, ?_, rfl⟩
              have hsum : ∑ i : Fin P.m, v_aff i * ((β + γ) i : ℝ) =
                  (∑ i : Fin P.m, v_aff i * (β i : ℝ)) + (∑ i : Fin P.m, v_aff i * (γ i : ℝ)) := by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply]; ring
              rw [hsum]; push_cast; linarith
            · intro β _
              have h0 : pderivIterAff β (0 : MvPolynomial (Fin P.m) ℂ) = 0 := by
                have hf : ∀ l : List (Fin P.m), l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i] acc) (0 : MvPolynomial (Fin P.m) ℂ) = 0 := by
                  intro l; induction l with
                  | nil => rfl
                  | cons i tl ih =>
                    simp only [List.foldr_cons, ih]
                    have h0k : ∀ k : ℕ, (MvPolynomial.pderiv i)^[k] (0 : MvPolynomial (Fin P.m) ℂ) = 0 := fun k => by
                      induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
                    exact h0k (β i)
                exact hf (List.finRange P.m)
              rw [h0]; exact Z.zero_mem
            · intro x y _ _ hx hy β hβ
              have hpd_add : pderivIterAff β (x + y) = pderivIterAff β x + pderivIterAff β y := by
                have hf : ∀ (l : List (Fin P.m)) (q₁ q₂ : MvPolynomial (Fin P.m) ℂ),
                    l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i] acc) (q₁ + q₂) =
                      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i] acc) q₁ +
                      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[β i] acc) q₂ := by
                  intro l; induction l with
                  | nil => intro _ _; rfl
                  | cons i tl ih =>
                    intro q₁ q₂; simp only [List.foldr_cons, ih]
                    have hia : ∀ (k : ℕ) (a b : MvPolynomial (Fin P.m) ℂ),
                        (MvPolynomial.pderiv i)^[k] (a + b) = (MvPolynomial.pderiv i)^[k] a + (MvPolynomial.pderiv i)^[k] b := by
                      intro k; induction k with
                      | zero => intro _ _; rfl
                      | succ k ihk => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, map_add]
                    exact hia (β i) _ _
                exact hf (List.finRange P.m) x y
              rw [hpd_add]; exact Z.add_mem (hx β hβ) (hy β hβ)
            · intro r x _ hx β hβ
              rw [smul_eq_mul]
              refine hpd_mul β r x fun γ hγ => hx γ (le_trans (Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast hγ i) (hv_aff_pos i).le) hβ)
          -- Finite generating set `g : Fin n_g → MvPolynomial (Fin P.m) ℂ` for `Z`:
          obtain ⟨S_fg, hS_fg⟩ := IsNoetherian.noetherian Z
          let n_g := S_fg.card
          let e_fg : Fin n_g ≃ S_fg := (Fintype.equivFinOfCardEq (Fintype.card_coe S_fg)).symm
          let g : Fin n_g → MvPolynomial (Fin P.m) ℂ := fun i => (e_fg i).1
          have hg_span : Ideal.span (Set.range g) = Z := by
            rw [← hS_fg]; congr 1; ext x; simp only [Set.mem_range, Finset.mem_coe, g]
            constructor
            · rintro ⟨i, rfl⟩; exact (e_fg i).2
            · intro hx; exact ⟨e_fg.symm ⟨x, hx⟩, by simp⟩
          let K_Z := FractionRing (MvPolynomial (Fin P.m) ℂ ⧸ Z)
          let toK : MvPolynomial (Fin P.m) ℂ →ₐ[ℂ] K_Z :=
            (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin P.m) ℂ ⧸ Z) K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
          let J_aff : Matrix (Fin n_g) (Fin P.m) K_Z := Matrix.of fun r i => toK (MvPolynomial.pderiv i (g r))
          have hW_ne : Submodule.span K_Z (Set.range J_aff) ≠ ⊥ := by
            intro hbot
            have hpderiv_Z : ∀ z ∈ Z, ∀ i : Fin P.m, MvPolynomial.pderiv i z ∈ Z := by
              intro z hz i; rw [← hg_span] at hz
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
              · rintro _ ⟨r, rfl⟩
                have hmem : J_aff r ∈ (⊥ : Submodule K_Z _) := by rw [← hbot]; exact Submodule.subset_span ⟨r, rfl⟩
                have h0 : toK (MvPolynomial.pderiv i (g r)) = 0 := congrFun ((Submodule.mem_bot _).mp hmem) i
                exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective _ K_Z (by rw [map_zero]; exact h0))
              · simp
              · intro x y _ _ hx hy; rw [map_add]; exact Z.add_mem hx hy
              · intro r x hx_mem hx
                rw [smul_eq_mul, MvPolynomial.pderiv_mul]
                have hxZ : x ∈ Z := by rw [← hg_span]; exact hx_mem
                exact Z.add_mem (Ideal.mul_mem_left Z _ hxZ) (Ideal.mul_mem_left Z _ hx)
            have hex : ∃ d : ℕ, ∃ z ∈ Z, z ≠ 0 ∧ z.totalDegree = d := by
              have hne : ∃ z ∈ Z, z ≠ 0 := by
                by_contra h; push Not at h; exact hZ_ne_bot (eq_bot_iff.mpr fun z hz => h z hz)
              obtain ⟨z, hz, hz_ne⟩ := hne; exact ⟨z.totalDegree, z, hz, hz_ne, rfl⟩
            let d_min := Nat.find hex
            obtain ⟨z, hzZ, hz_ne, hz_deg⟩ := Nat.find_spec hex
            by_cases hd0 : d_min = 0
            · have hz_eq : z = MvPolynomial.C (z.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hz_deg.trans hd0)
              have hc_ne : z.coeff 0 ≠ 0 := fun h => hz_ne (by rw [hz_eq, h, map_zero])
              have h1 : (1 : MvPolynomial (Fin P.m) ℂ) ∈ Z := by
                have := Ideal.mul_mem_left Z (MvPolynomial.C (z.coeff 0)⁻¹) (hz_eq ▸ hzZ)
                rwa [← map_mul, inv_mul_cancel₀ hc_ne, map_one] at this
              exact ‹Z.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Z h1 isUnit_one)
            · have hd_pos : 0 < z.totalDegree := by omega
              obtain ⟨α, hα_mem, hα_sum⟩ : ∃ α ∈ z.support, α.sum (fun _ c => c) = z.totalDegree := by
                unfold MvPolynomial.totalDegree
                obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup z.support (MvPolynomial.support_nonempty.mpr hz_ne) (fun s => s.sum fun _ c => c)
                exact ⟨α, hα, hmax.symm⟩
              obtain ⟨i, hi_pos⟩ : ∃ i : Fin P.m, 0 < α i := by
                by_contra h; push Not at h
                have : α.sum (fun _ c => c) = 0 := by
                  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                  exact Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (h i)
                omega
              have hpd_ne : MvPolynomial.pderiv i z ≠ 0 := by
                intro h0
                let α' : Fin P.m →₀ ℕ := α - Finsupp.single i 1
                have hc := congrArg (fun p => p.coeff α') h0
                rw [MvPolynomial.coeff_pderiv] at hc
                have hc0 : z.coeff (α' + Finsupp.single i 1) *
                    ((α' i : ℂ) + 1) = 0 := by
                  simpa [MvPolynomial.coeff_zero] using hc
                have hadd : α' + Finsupp.single i 1 = α := by
                  ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  split_ifs with hj
                  · subst hj; omega
                  · omega
                have hnat_eq : ((α' i : ℂ) + 1) = (α i : ℂ) := by
                  simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same]; norm_cast; omega
                rw [hadd, hnat_eq] at hc0
                exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα_mem) (Nat.cast_ne_zero.mpr (by omega)) hc0
              have hpd_deg : (MvPolynomial.pderiv i z).totalDegree < d_min := by
                change (MvPolynomial.pderiv i z).totalDegree < Nat.find hex
                rw [← hz_deg]
                have hle : (MvPolynomial.pderiv i z).totalDegree ≤ z.totalDegree - 1 := by
                  unfold MvPolynomial.totalDegree
                  refine Finset.sup_le fun β hβ => ?_
                  have hne : (MvPolynomial.pderiv i z).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
                  rw [MvPolynomial.coeff_pderiv] at hne
                  have hsupp : β + Finsupp.single i 1 ∈ z.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
                  have hsup := Finset.le_sup (f := fun s : Fin P.m →₀ ℕ => s.sum fun _ c => c) hsupp
                  have hsum_add : (β + Finsupp.single i 1).sum (fun _ c => c) = β.sum (fun _ c => c) + 1 := by
                    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
                  omega
                omega
              exact Nat.find_min hex hpd_deg ⟨MvPolynomial.pderiv i z, hpderiv_Z z hzZ i, hpd_ne, rfl⟩
          obtain ⟨k, M_Z, piv, hRREF, hspan_M, hk_pos⟩ :=
            exists_affDescRREF_of_submodule P.hm_ge1 (Submodule.span K_Z (Set.range J_aff))
          have h1k : 1 ≤ k := hk_pos hW_ne
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hk_le : k' + 1 ≤ P.m + 1 := by
            have := Fintype.card_le_of_injective piv hRREF.piv_injective
            simp only [Fintype.card_fin] at this; omega
          have hG_aff_mem : ∀ f ∈ { f | ∃ γ : Fin P.m → ℕ, (∑ i : Fin P.m, v_aff i * (γ i : ℝ)) ≤ (r_fin.val : ℝ) * δ_aff * N₀ ∧ f = pderivIterAff γ F_N },
              f ∈ affSectionSubmodule w N₀ := by
            rintro _ ⟨γ, _, rfl⟩
            exact pderivIterAff_mem_affSectionSubmodule (fun i => (hw i).le) γ hF_mem
          have htrans_aff : ∀ B_set : Finset (Fin P.m), IsAffNormalBasis M_Z B_set →
              ∏ a ∈ Finset.univ.image piv, w a ≤
                C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K * ∏ b ∈ B_set, v_aff b := by
            intro B_set hB
            have hbd := aff_transverse_weight_product_bound hw hv_aff_pos hN₀_pos (mul_pos hδ_aff_pos hN₀_pos)
              rfl hG_aff_mem Z hZ_min hI_aff_van g hg_span M_Z piv hRREF hspan_M B_set hB
            have hC := affine_ratio_pow_le_C_star_final P hk_le hN₀_pos
            have hprodB_nn : 0 ≤ ∏ b ∈ B_set, v_aff b := Finset.prod_nonneg fun b _ => (hv_aff_pos b).le
            exact hbd.trans (mul_le_mul_of_nonneg_right hC hprodB_nn)
          have hall_unit := affNormalBasis_all_unit hsep hRREF htrans_aff
          let r₀ : Fin (k' + 1) := 0
          have hunit_mem : Pi.single (M := fun _ => K_Z) (piv r₀) (1 : K_Z) ∈
              Submodule.span K_Z (Set.range J_aff) := by
            rw [← hspan_M, ← hall_unit r₀]; exact Submodule.subset_span ⟨r₀, rfl⟩
          -- `e_{piv r₀} ∈ rowspace(J_aff)` over `K_Z` forces `X (piv r₀) - c ∈ Z ≤ affCurvePrime Γ` via `isAlgebraic_of_forall_deriv_zero`!
          have hDx_all : ∀ D : Derivation ℂ K_Z K_Z, (∀ c : ℂ, D (algebraMap ℂ K_Z c) = 0) →
              D (toK (MvPolynomial.X (piv r₀))) = 0 := by
            intro D _
            have hD_form : ∀ f : MvPolynomial (Fin P.m) ℂ,
                D (toK f) = ∑ i : Fin P.m, D (toK (MvPolynomial.X i)) * toK (MvPolynomial.pderiv i f) := by
              intro f
              induction f using MvPolynomial.induction_on with
              | C c =>
                have hC : toK (MvPolynomial.C c) = algebraMap ℂ K_Z c := toK.commutes c
                rw [hC, D.map_algebraMap]
                simp [MvPolynomial.pderiv_C]
              | add f₁ f₂ h₁ h₂ =>
                simp only [map_add, h₁, h₂, mul_add, Finset.sum_add_distrib]
              | mul_X f i hf =>
                rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hf]
                simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.pderiv_X]
                rw [Finset.mul_sum]
                simp_rw [mul_add, Finset.sum_add_distrib]
                rw [add_comm]
                congr 1
                · refine Finset.sum_congr rfl fun j _ => by ring
                · symm
                  rw [Finset.sum_eq_single i]
                  · simp [mul_comm]
                  · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
                  · intro h; exact absurd (Finset.mem_univ i) h
            have horth : ∀ row ∈ Submodule.span K_Z (Set.range J_aff),
                ∑ i : Fin P.m, row i * D (toK (MvPolynomial.X i)) = 0 := by
              intro row hrow
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hrow
              · rintro _ ⟨r, rfl⟩
                have hgr0 : toK (g r) = 0 := by
                  change algebraMap _ K_Z (Ideal.Quotient.mk Z (g r)) = 0
                  have hg_mem : g r ∈ Z := by rw [← hg_span]; exact Ideal.subset_span ⟨r, rfl⟩
                  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hg_mem, map_zero]
                have hD0 := congrArg D hgr0
                rw [map_zero, hD_form (g r)] at hD0
                simpa [J_aff, mul_comm] using hD0
              · simp
              · intro x y _ _ hx hy; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
              · intro c x _ hx; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
            have h0 := horth _ hunit_mem
            rw [Finset.sum_eq_single (piv r₀)] at h0
            · simpa using h0
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          let S_gens : Finset K_Z := Finset.univ.image fun i : Fin P.m => toK (MvPolynomial.X i)
          have hS_top : IntermediateField.adjoin ℂ (S_gens : Set K_Z) = ⊤ := by
            rw [eq_top_iff]; intro u _
            obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin P.m) ℂ ⧸ Z)) u
            dsimp only at hu; subst hu
            obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
            obtain ⟨fb, hfb⟩ := Ideal.Quotient.mk_surjective b.1
            have htoK_in : ∀ p : MvPolynomial (Fin P.m) ℂ, toK p ∈ IntermediateField.adjoin ℂ (S_gens : Set K_Z) := by
              intro p; induction p using MvPolynomial.induction_on with
              | C c =>
                have hC : toK (MvPolynomial.C c) = algebraMap ℂ K_Z c := toK.commutes c
                rw [hC]; exact IntermediateField.algebraMap_mem _ c
              | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
              | mul_X p i hp =>
                rw [map_mul]
                exact mul_mem hp (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
            have hdiv : IsLocalization.mk' K_Z (Ideal.Quotient.mk Z fa) b = toK fa / toK fb := by
              have hfb_ne : toK fb ≠ 0 := by
                intro h0
                have hb0 : b.1 = 0 := by rw [← hfb]; exact IsFractionRing.injective _ K_Z (by rw [map_zero]; exact h0)
                exact nonZeroDivisors.ne_zero b.2 hb0
              rw [eq_div_iff hfb_ne, mul_comm]
              change algebraMap _ K_Z (Ideal.Quotient.mk Z fb) * IsLocalization.mk' K_Z (Ideal.Quotient.mk Z fa) b =
                algebraMap _ K_Z (Ideal.Quotient.mk Z fa)
              rw [hfb, IsLocalization.mk'_spec']
            rw [hdiv]
            exact div_mem (htoK_in fa) (htoK_in fb)
          have halg_x : IsAlgebraic ℂ (toK (MvPolynomial.X (piv r₀))) :=
            isAlgebraic_of_forall_deriv_zero S_gens hS_top hDx_all
          obtain ⟨c, hc⟩ := eq_algebraMap_of_isIntegral_algClosed halg_x.isIntegral
          have hmem_Z : MvPolynomial.X (piv r₀) - MvPolynomial.C c ∈ Z := by
            have h0 : toK (MvPolynomial.X (piv r₀) - MvPolynomial.C c) = 0 := by
              have hC : toK (MvPolynomial.C c) = algebraMap ℂ K_Z c := toK.commutes c
              rw [map_sub, hC, hc, sub_self]
            exact (Ideal.Quotient.eq_zero_iff_mem).mp (IsFractionRing.injective _ K_Z (by rw [map_zero]; exact h0))
          have hmem_p : MvPolynomial.X (piv r₀) - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∈ Γ.p := by
            have h1 : affToEll A_c B_c P.m (MvPolynomial.X (piv r₀) - MvPolynomial.C c) ∈ Γ.p := hZ_le_p hmem_Z
            rw [map_sub, affToEll_X] at h1
            have hC : affToEll A_c B_c P.m (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) := by
              unfold affToEll; rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]; rfl
            rwa [hC] at h1
          exact no_coord_const_of_ge_two_centres lam_val hlam_inj r_vec hr_ne P_pts hP_c Γ
            hS_ne h_single (piv r₀) c hmem_p
    · exact originPeriod_nonConst_local_curve_ineq_unconditional P hw hR M hphi P_pts hP_inj hy₀
        d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent hg_ode gens hspan hsep Γ hx_const

end UnconditionalLocalCurveInequalities

end EllipticLog.SmoothBezoutSliceClosure
