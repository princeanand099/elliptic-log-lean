import EllipticLog.BivariateBlowupEuler
import EllipticLog.SnapperKleimanBlowup
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.ConcreteNakaiSystem
import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.CurveBaseBlowup
import EllipticLog.NefAmpleCore

/-!
# Bivariate Nakai–Moishezon Vanishing for `D = A - E` on Blow-ups

This module formalizes Bivariate Nakai–Moishezon Vanishing for the blow-up divisor `D = A - E`
represented on `Bl_Z(ℙ^N) ⊂ ℙ^N × ℙ^{M_gen} ↪ ℙ^{N'}` (`N' = weightedSegreDim N M_gen k_seg`,
`1 ≤ k_seg`, `1 ≤ k₀_gen`) by the `ℤ`-graded `PolyRing ℂ N'`-modules
`bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n`:

1. **Bihomogeneous Points, Evaluation & `bihomDivisorVariety`:**
   - Defines `BihomPoint I_bihom`, the `ℂ`-linear global section evaluation
     `bihomCechH0Eval`, pointwise multiplication `bihomCechH0Mul`, the saturation Čech
     equivalence `bihomSatCechHEquiv`, and the polarized cohomological variety
     `bihomDivisorVariety` whose degree-`n` complex is `mkSplitComplex` on
     `CechH q (bihomSliceModule I_bihom hI k_seg (n * (1 - k₀_gen)) n)`.
   - Proves `bihomDivisorVariety_eulerChar_eq`:
     `eulerChar ((bihomDivisorVariety ...).complex n) = bihomEulerChar hk_seg I_bihom hI (n * (1 - k₀_gen)) n`.
2. **Zero-Dimensional Base Case & Tensor Powers (`dim_zero_vanishing`, `dim_zero_bpf`, `bpf_mul`):**
   - Proves unconditionally that every saturated 0-dimensional `I_bihom` has vanishing higher
     Čech cohomology `CechH q (bihomSliceModule I_bihom hI k_seg p q) = 0` for all `q ≥ 1` and
     all `(p, q) : ℤ × ℤ`, and is base-point-free at `k = 1` (`bihomDivisorVariety_dim_zero_bpf`).
   - Proves `bihomDivisorVariety_bpf_mul` unconditionally via `bihomCechH0Mul`.
3. **Bivariate Snapper–Kleiman Positivity for `D = A - E`:**
   - Proves `bihomDivisor_eulerChar_diff_vanish` unconditionally and
     `bihomDivisor_eulerChar_diff_pos` (plus `bihomDivisor_eulerChar_diff_pos_of_blowup_discharge_hSK`)
     connecting `SnapperKleimanBlowup.bivariate_snapper_kleiman_poly` /
     `CurveBaseBlowup.blowup_discharge_hSK` with `NefAmpleCore.blowup_divisor_top_intersection_pos`.
4. **Inductive Padding & Exact-Sequence Lifting (`BihomValidPad`, `bihomDefaultPad_valid`, `bihom_section_split_ses`):**
   - Lifts graded exact sequences on `bihomSliceModule` (including `bihom_section_graded_exact`
     composed with `bihomSatCechHEquiv`) to `BoundedFDComplexSES` via `splitComplexSES_of_cohomSES`.
5. **Bivariate `NakaiMoishezonSystem` & `bivariate_nakai_H1_vanishing`:**
   - Instantiates `BlowupAmplenessBridge.NakaiMoishezonSystem` on `MemBlowupBihom gens k_seg`,
     connects `ProjectiveSubvarietyCohomology.finite_pushforward_cohom_equiv` via
     `bivariate_finite_pushforward_of_proj_model`, and applies
     `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction` to prove
     `bivariate_nakai_H1_vanishing`.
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
open EllipticLog.BivariateBlowupEuler
open EllipticLog.ConcreteNakaiSystem
open EllipticLog.CurveBaseBlowup

namespace EllipticLog.BivariateNakaiVanishing

/-! ### Section 1: Bihomogeneous Points, Global Section Evaluation, Saturation & `bihomDivisorVariety` -/

section BihomDivisorVariety

variable {N M_gen : ℕ}

/-- Ambient weighted-Segre dimension is at least `1` whenever `1 ≤ N` or `1 ≤ M_gen` (with `1 ≤ k_seg`). -/
lemma one_le_weightedSegreDim {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (hNM : 1 ≤ N ∨ 1 ≤ M_gen) : 1 ≤ weightedSegreDim N M_gen k_seg := by
  have hcard : 2 ≤ Fintype.card (DegIndex N k_seg × Fin (M_gen + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    rcases hNM with hN | hM
    · have h2 : 2 ≤ Fintype.card (DegIndex N k_seg) := by
        let α₀ : Fin (N + 1) →₀ ℕ := Finsupp.single (0 : Fin (N + 1)) k_seg
        let α₁ : Fin (N + 1) →₀ ℕ := Finsupp.single (⟨1, by omega⟩ : Fin (N + 1)) k_seg
        have hdeg₀ : α₀.degree = k_seg := by
          rw [Finsupp.degree_eq_sum, Finset.sum_eq_single (0 : Fin (N + 1))]
          · simp [α₀]
          · intro i _ hi; simp [α₀, hi.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdeg₁ : α₁.degree = k_seg := by
          rw [Finsupp.degree_eq_sum, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (N + 1))]
          · simp [α₁]
          · intro i _ hi; simp [α₁, hi.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hne : (⟨α₀, hdeg₀⟩ : DegIndex N k_seg) ≠ ⟨α₁, hdeg₁⟩ := by
          intro heq
          have h0 := DFunLike.congr_fun (congrArg Subtype.val heq) (0 : Fin (N + 1))
          simp only [α₀, α₁, Finsupp.single_eq_same] at h0
          have hne01 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
          rw [Finsupp.single_eq_of_ne hne01.symm] at h0
          omega
        exact Fintype.one_lt_card_iff.mpr ⟨⟨α₀, hdeg₀⟩, ⟨α₁, hdeg₁⟩, hne⟩
      have hM1 : 1 ≤ M_gen + 1 := Nat.succ_pos M_gen
      nlinarith
    · have : Nonempty (DegIndex N k_seg) := nonempty_degIndex N k_seg
      have h1 : 1 ≤ Fintype.card (DegIndex N k_seg) := Fintype.card_pos
      nlinarith
  have hadd := weightedSegreDim_add_one N M_gen k_seg
  omega

/-- Points of the bihomogeneous closed subscheme `V(I_bihom) ⊆ ℙ^N × ℙ^{M_gen}` (represented by
homogeneous coordinate pairs `(x, y)` with `x ≠ 0`, `y ≠ 0` where all `F ∈ I_bihom` vanish). -/
def BihomPoint (I_bihom : Ideal (BihomRing N M_gen)) : Type :=
  { xy : (Fin (N + 1) → ℂ) × (Fin (M_gen + 1) → ℂ) //
      (∃ i : Fin (N + 1), xy.1 i ≠ 0) ∧
      (∃ j : Fin (M_gen + 1), xy.2 j ≠ 0) ∧
      ∀ F ∈ I_bihom, MvPolynomial.eval (Sum.elim xy.1 xy.2) F = 0 }

/-- Every `xy : BihomPoint I_bihom` has at least one nonvanishing weighted-Segre coordinate `Z_ν`. -/
lemma bihomPoint_exists_segre_ne_zero (k_seg : ℕ)
    {I_bihom : Ideal (BihomRing N M_gen)} (xy : BihomPoint I_bihom) :
    ∃ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2)
        (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ≠ 0 := by
  rcases xy.2.1 with ⟨i, hi⟩
  rcases xy.2.2.1 with ⟨j, hj⟩
  let α : Fin (N + 1) →₀ ℕ := Finsupp.single i k_seg
  have hα : α.degree = k_seg := by
    rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
    · simp [α]
    · intro i' _ hi'; simp [α, hi'.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  let ν : Fin (weightedSegreDim N M_gen k_seg + 1) :=
    (weightedSegreEquiv N M_gen k_seg).symm (⟨α, hα⟩, j)
  refine ⟨ν, ?_⟩
  have hXν : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
      xMonomial ℂ (M := M_gen) α * MvPolynomial.X (Sum.inr j) := by
    dsimp only [weightedSegreEmb, ν]
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, Equiv.apply_symm_apply, weightedSegreHom_X]
  rw [hXν, map_mul, MvPolynomial.eval_X, Sum.elim_inr]
  have hxMon : MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) (xMonomial ℂ (M := M_gen) α) =
      (xy.1.1 i) ^ k_seg := by
    unfold xMonomial
    rw [MvPolynomial.eval_monomial, one_mul]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    dsimp only [α]
    simp [Finsupp.prod_single_index]
  rw [hxMon]
  exact mul_ne_zero (pow_ne_zero k_seg hi) hj

/-- Evaluation of a polynomial `P : PolyRing ℂ (weightedSegreDim N M_gen k_seg)` at `xy : BihomPoint`
via `weightedSegreEmb`. -/
def bihomSegreEval (k_seg : ℕ) {I_bihom : Ideal (BihomRing N M_gen)}
    (xy : BihomPoint I_bihom) (P : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) : ℂ :=
  MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) (weightedSegreEmb N M_gen k_seg P)

lemma bihomSegreEval_mul (k_seg : ℕ) {I_bihom : Ideal (BihomRing N M_gen)}
    (xy : BihomPoint I_bihom) (P Q : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) :
    bihomSegreEval k_seg xy (P * Q) = bihomSegreEval k_seg xy P * bihomSegreEval k_seg xy Q := by
  simp [bihomSegreEval]

lemma bihomSegreEval_pow (k_seg : ℕ) {I_bihom : Ideal (BihomRing N M_gen)}
    (xy : BihomPoint I_bihom) (P : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) (k : ℕ) :
    bihomSegreEval k_seg xy (P ^ k) = (bihomSegreEval k_seg xy P) ^ k := by
  simp [bihomSegreEval]

/-- Helper: `simplexProd ℂ (vertexSimplex ν) = MvPolynomial.X ν`. -/
lemma simplexProd_vertexSimplex {N' : ℕ} (ν : Fin (N' + 1)) :
    simplexProd ℂ (vertexSimplex ν) = MvPolynomial.X ν := by
  unfold simplexProd vertexSimplex
  rw [Fin.prod_univ_one]
  rfl

/-- Evaluation of `LocDegZero (bihomSliceModule I_bihom hI k_seg p q) (vertexSimplex ν)` at a point
`xy : BihomPoint I_bihom` with `bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0`. -/
def bihomLocEvalAt {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p q : ℤ) (xy : BihomPoint I_bihom)
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hν : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0) :
    LocDegZero (bihomSliceModule I_bihom hI k_seg p q) (vertexSimplex ν) →ₗ[ℂ] ℂ := by
  let M_mod := bihomSliceModule I_bihom hI k_seg p q
  let evQuot : (BihomRing N M_gen ⧸ I_bihom) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (I_bihom.restrictScalars ℂ)
      (MvPolynomial.aeval (Sum.elim xy.1.1 xy.1.2)).toLinearMap
      (fun F hF => xy.2.2.2 F hF)
  have hevQuot_mk : ∀ F : BihomRing N M_gen,
      evQuot (Ideal.Quotient.mk I_bihom F) = MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F :=
    fun _ => rfl
  have hevQuot_mul : ∀ (F : BihomRing N M_gen) (x : BihomRing N M_gen ⧸ I_bihom),
      evQuot (Ideal.Quotient.mk I_bihom F * x) =
        MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F * evQuot x := by
    intro F x
    rcases Ideal.Quotient.mk_surjective x with ⟨G, rfl⟩
    rw [← map_mul, hevQuot_mk, hevQuot_mk, map_mul]
  let zν : ℂ := bihomSegreEval k_seg xy (MvPolynomial.X ν)
  have hsp : simplexProd ℂ (vertexSimplex ν) = MvPolynomial.X ν := simplexProd_vertexSimplex ν
  have hwell : ∀ (a₁ a₂ : ℕ) (m₁ m₂ : M_mod.carrier),
      LocalizedModule.mk m₁ (simplexPow ℂ (vertexSimplex ν) a₁) =
        LocalizedModule.mk m₂ (simplexPow ℂ (vertexSimplex ν) a₂) →
      evQuot m₁.1 / zν ^ a₁ = evQuot m₂.1 / zν ^ a₂ := by
    intro a₁ a₂ m₁ m₂ heq
    rw [LocalizedModule.mk_eq] at heq
    rcases heq with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    have hval := congrArg (fun u : M_mod.carrier => evQuot u.1) ht
    have hsmul : ∀ (r : ℕ) (m : M_mod.carrier),
        evQuot (((simplexProd ℂ (vertexSimplex ν)) ^ r • m : M_mod.carrier)).1 =
          zν ^ r * evQuot m.1 := by
      intro r m
      change evQuot (Ideal.Quotient.mk I_bihom
        (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ (vertexSimplex ν)) ^ r)) * m.1) = _
      rw [hevQuot_mul, hsp]
      change bihomSegreEval k_seg xy ((MvPolynomial.X ν) ^ r) * evQuot m.1 = _
      rw [bihomSegreEval_pow]
    have h1 : evQuot ((simplexProd ℂ (vertexSimplex ν) ^ t •
        (simplexPow ℂ (vertexSimplex ν) a₂ • m₁ : M_mod.carrier) : M_mod.carrier)).1 =
        zν ^ t * (zν ^ a₂ * evQuot m₁.1) := by
      rw [hsmul]
      change zν ^ t * evQuot (((simplexProd ℂ (vertexSimplex ν)) ^ a₂ • m₁ : M_mod.carrier)).1 = _
      rw [hsmul]
    have h2 : evQuot ((simplexProd ℂ (vertexSimplex ν) ^ t •
        (simplexPow ℂ (vertexSimplex ν) a₁ • m₂ : M_mod.carrier) : M_mod.carrier)).1 =
        zν ^ t * (zν ^ a₁ * evQuot m₂.1) := by
      rw [hsmul]
      change zν ^ t * evQuot (((simplexProd ℂ (vertexSimplex ν)) ^ a₁ • m₂ : M_mod.carrier)).1 = _
      rw [hsmul]
    change evQuot ((simplexProd ℂ (vertexSimplex ν) ^ t •
        (simplexPow ℂ (vertexSimplex ν) a₂ • m₁ : M_mod.carrier) : M_mod.carrier)).1 =
      evQuot ((simplexProd ℂ (vertexSimplex ν) ^ t •
        (simplexPow ℂ (vertexSimplex ν) a₁ • m₂ : M_mod.carrier) : M_mod.carrier)).1 at hval
    rw [h1, h2] at hval
    have hzt : zν ^ t ≠ 0 := pow_ne_zero t hν
    have hza₁ : zν ^ a₁ ≠ 0 := pow_ne_zero a₁ hν
    have hza₂ : zν ^ a₂ ≠ 0 := pow_ne_zero a₂ hν
    have hcancel : zν ^ a₂ * evQuot m₁.1 = zν ^ a₁ * evQuot m₂.1 := mul_left_cancel₀ hzt hval
    rw [div_eq_div_iff hza₁ hza₂]
    linear_combination hcancel
  let toFun : LocDegZero M_mod (vertexSimplex ν) → ℂ := fun x =>
    let a := x.prop.choose
    let m := x.prop.choose_spec.choose
    evQuot m.1 / zν ^ a
  have htoFun_mk : ∀ (x : LocDegZero M_mod (vertexSimplex ν)) (a : ℕ) (m : M_mod.carrier),
      x.val = LocalizedModule.mk m (simplexPow ℂ (vertexSimplex ν) a) →
      toFun x = evQuot m.1 / zν ^ a := by
    intro x a m hx
    have hspec := x.prop.choose_spec.choose_spec.2
    exact hwell _ a _ m (hspec.symm.trans hx)
  refine
    { toFun := toFun
      map_add' := fun x y => by
        rcases x.prop with ⟨a₁, m₁, _, hx⟩
        rcases y.prop with ⟨a₂, m₂, _, hy⟩
        have hadd : (x + y).val = LocalizedModule.mk
            ((simplexPow ℂ (vertexSimplex ν) a₂).1 • m₁ +
              (simplexPow ℂ (vertexSimplex ν) a₁).1 • m₂)
            (simplexPow ℂ (vertexSimplex ν) (a₁ + a₂)) := by
          change x.val + y.val = _
          rw [hx, hy, LocalizedModule.mk_add_mk]
          congr 1
          apply Subtype.ext
          change (simplexProd ℂ (vertexSimplex ν)) ^ a₁ * (simplexProd ℂ (vertexSimplex ν)) ^ a₂ =
            (simplexProd ℂ (vertexSimplex ν)) ^ (a₁ + a₂)
          rw [pow_add]
        rw [htoFun_mk (x + y) (a₁ + a₂) _ hadd, htoFun_mk x a₁ m₁ hx, htoFun_mk y a₂ m₂ hy]
        have hsmul : ∀ (r : ℕ) (m : M_mod.carrier),
            evQuot (((simplexProd ℂ (vertexSimplex ν)) ^ r • m : M_mod.carrier)).1 =
              zν ^ r * evQuot m.1 := by
          intro r m
          change evQuot (Ideal.Quotient.mk I_bihom
            (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ (vertexSimplex ν)) ^ r)) * m.1) = _
          rw [hevQuot_mul, hsp]
          change bihomSegreEval k_seg xy ((MvPolynomial.X ν) ^ r) * evQuot m.1 = _
          rw [bihomSegreEval_pow]
        have hnum : evQuot ((simplexPow ℂ (vertexSimplex ν) a₂).1 • m₁ +
            (simplexPow ℂ (vertexSimplex ν) a₁).1 • m₂).1 =
            zν ^ a₂ * evQuot m₁.1 + zν ^ a₁ * evQuot m₂.1 := by
          change evQuot (((simplexProd ℂ (vertexSimplex ν)) ^ a₂ • m₁ : M_mod.carrier).1 +
            ((simplexProd ℂ (vertexSimplex ν)) ^ a₁ • m₂ : M_mod.carrier).1) = _
          rw [map_add, hsmul, hsmul]
        rw [hnum, pow_add]
        have hza₁ : zν ^ a₁ ≠ 0 := pow_ne_zero a₁ hν
        have hza₂ : zν ^ a₂ ≠ 0 := pow_ne_zero a₂ hν
        field_simp [hza₁, hza₂]
      map_smul' := fun c x => by
        rcases x.prop with ⟨a, m, _, hx⟩
        have hsm : (c • x).val = LocalizedModule.mk ((MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) • m) (simplexPow ℂ (vertexSimplex ν) a) := by
          change ((MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) • x.val : LocalizedModule (Submonoid.powers (simplexProd ℂ (vertexSimplex ν))) M_mod.carrier) = _
          rw [hx]
          exact LocalizedModule.smul'_mk (MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) m (simplexPow ℂ (vertexSimplex ν) a)
        rw [htoFun_mk (c • x) a _ hsm, htoFun_mk x a m hx]
        have hcm : (((MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) • m : M_mod.carrier)).1 = c • m.1 := by
          change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.C c)) * m.1 = c • m.1
          have hC : weightedSegreEmb N M_gen k_seg (MvPolynomial.C c) = MvPolynomial.C c := by
            simp [MvPolynomial.algebraMap_eq]
          rw [hC]
          rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
          rw [← hG, ← map_mul, ← MvPolynomial.smul_eq_C_mul]; rfl
        rw [hcm, map_smul, smul_eq_mul, mul_div_assoc]; rfl }

lemma bihomLocEvalAt_mk {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p q : ℤ) (xy : BihomPoint I_bihom)
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hν : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0)
    (x : LocDegZero (bihomSliceModule I_bihom hI k_seg p q) (vertexSimplex ν))
    (a : ℕ) (m : (bihomSliceModule I_bihom hI k_seg p q).carrier)
    (F : BihomRing N M_gen) (hFm : Ideal.Quotient.mk I_bihom F = m.1)
    (hx : x.val = LocalizedModule.mk m (simplexPow ℂ (vertexSimplex ν) a)) :
    bihomLocEvalAt hI k_seg p q xy ν hν x =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F /
        (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a := by
  let a₀ := x.prop.choose
  let m₀ := x.prop.choose_spec.choose
  have hx₀ : x.val = LocalizedModule.mk m₀ (simplexPow ℂ (vertexSimplex ν) a₀) :=
    x.prop.choose_spec.choose_spec.2
  rcases Ideal.Quotient.mk_surjective m₀.1 with ⟨F₀, hF₀⟩
  have heq : LocalizedModule.mk m₀ (simplexPow ℂ (vertexSimplex ν) a₀) =
      LocalizedModule.mk m (simplexPow ℂ (vertexSimplex ν) a) := hx₀.symm.trans hx
  rw [LocalizedModule.mk_eq] at heq
  rcases heq with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
  have hsp : simplexProd ℂ (vertexSimplex ν) = MvPolynomial.X ν := simplexProd_vertexSimplex ν
  have hval := congrArg Subtype.val ht
  have h1 : Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ t) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ a) * m₀.1) =
      Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ t) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ a₀) * m.1) := by
    have hsm : ∀ (r : ℕ) (u : (bihomSliceModule I_bihom hI k_seg p q).carrier),
        (((simplexProd ℂ (vertexSimplex ν)) ^ r • u :
          (bihomSliceModule I_bihom hI k_seg p q).carrier)).1 =
        Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ r) * u.1 := by
      intro r u
      change Ideal.Quotient.mk I_bihom
        (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ (vertexSimplex ν)) ^ r)) * u.1 = _
      rw [hsp, map_pow]
    change (((simplexProd ℂ (vertexSimplex ν)) ^ t •
        ((simplexProd ℂ (vertexSimplex ν)) ^ a • m₀ :
          (bihomSliceModule I_bihom hI k_seg p q).carrier) :
        (bihomSliceModule I_bihom hI k_seg p q).carrier)).1 =
      (((simplexProd ℂ (vertexSimplex ν)) ^ t •
        ((simplexProd ℂ (vertexSimplex ν)) ^ a₀ • m :
          (bihomSliceModule I_bihom hI k_seg p q).carrier) :
        (bihomSliceModule I_bihom hI k_seg p q).carrier)).1 at hval
    rw [hsm, hsm, hsm, hsm] at hval
    exact hval
  have hmem : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ t *
      ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ a * F₀ -
       (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ a₀ * F) ∈ I_bihom := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [← hF₀, ← hFm] at h1
    rw [map_mul, map_sub, map_mul, map_mul, mul_sub]
    exact sub_eq_zero.mpr h1
  have hev0 := xy.2.2.2 _ hmem
  simp only [map_mul, map_sub, map_pow] at hev0
  have hzt : (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ t ≠ 0 := pow_ne_zero t hν
  have hza₀ : (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a₀ ≠ 0 := pow_ne_zero a₀ hν
  have hza : (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a ≠ 0 := pow_ne_zero a hν
  have hsub0 : (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a *
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F₀ -
      (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a₀ *
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F = 0 :=
    (mul_eq_zero.mp hev0).resolve_left hzt
  have hdiv : MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F₀ /
      (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a₀ =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F /
      (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a := by
    rw [div_eq_div_iff hza₀ hza]
    linear_combination hsub0
  change Submodule.liftQ (I_bihom.restrictScalars ℂ)
      (MvPolynomial.aeval (Sum.elim xy.1.1 xy.1.2)).toLinearMap _ m₀.1 /
      (bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ a₀ = _
  rw [← hF₀]
  exact hdiv

/-- Global section evaluation `CechH 0 (bihomSliceModule I_bihom hI k_seg p q) →ₗ[ℂ] (BihomPoint I_bihom → ℂ)`. -/
def bihomCechH0Eval (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p q : ℤ) :
    CechH 0 (bihomSliceModule I_bihom hI k_seg p q) →ₗ[ℂ] (BihomPoint I_bihom → ℂ) where
  toFun c xy :=
    let h := bihomPoint_exists_segre_ne_zero k_seg xy
    bihomLocEvalAt hI k_seg p q xy h.choose h.choose_spec (c.1 (vertexSimplex h.choose))
  map_add' c₁ c₂ := by
    funext xy
    let h := bihomPoint_exists_segre_ne_zero k_seg xy
    exact map_add (bihomLocEvalAt hI k_seg p q xy h.choose h.choose_spec)
      (c₁.1 (vertexSimplex h.choose)) (c₂.1 (vertexSimplex h.choose))
  map_smul' a c := by
    funext xy
    let h := bihomPoint_exists_segre_ne_zero k_seg xy
    exact map_smul (bihomLocEvalAt hI k_seg p q xy h.choose h.choose_spec) a
      (c.1 (vertexSimplex h.choose))

/-- Pointwise multiplication of elements in `bihomSliceSubmodule`. -/
def bihomSliceMul {I_bihom : Ideal (BihomRing N M_gen)} {hI : IsBihomogeneousIdeal I_bihom}
    {k_seg : ℕ} {p₁ q₁ p₂ q₂ : ℤ}
    (m₁ : (bihomSliceModule I_bihom hI k_seg p₁ q₁).carrier)
    (m₂ : (bihomSliceModule I_bihom hI k_seg p₂ q₂).carrier) :
    (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)).carrier :=
  ⟨m₁.1 * m₂.1, fun d₁ d₂ hne => by
    rcases Ideal.Quotient.mk_surjective m₁.1 with ⟨G₁, hG₁⟩
    rcases Ideal.Quotient.mk_surjective m₂.1 with ⟨G₂, hG₂⟩
    have hsum₁ : m₁.1 = ∑ i₁ ∈ Finset.range (G₁.totalDegree + 1),
        ∑ j₁ ∈ Finset.range (G₁.totalDegree + 1), bihomQuotProj I_bihom hI i₁ j₁ m₁.1 := by
      rw [← hG₁]; conv_lhs => rw [← sum_bihomComponent G₁]
      simp only [map_sum, bihomQuotProj_mk]
    have hsum₂ : m₂.1 = ∑ i₂ ∈ Finset.range (G₂.totalDegree + 1),
        ∑ j₂ ∈ Finset.range (G₂.totalDegree + 1), bihomQuotProj I_bihom hI i₂ j₂ m₂.1 := by
      rw [← hG₂]; conv_lhs => rw [← sum_bihomComponent G₂]
      simp only [map_sum, bihomQuotProj_mk]
    rw [hsum₁, hsum₂, Finset.sum_mul, map_sum] at hne
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.sum_mul, map_sum] at hi₁
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₁
    rw [Finset.mul_sum, map_sum] at hj₁
    obtain ⟨i₂, _, hi₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj₁
    rw [Finset.mul_sum, map_sum] at hi₂
    obtain ⟨j₂, _, hj₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi₂
    have hne₁ : bihomQuotProj I_bihom hI i₁ j₁ m₁.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul, map_zero] at hj₂; exact hj₂ rfl
    have hne₂ : bihomQuotProj I_bihom hI i₂ j₂ m₂.1 ≠ 0 := by
      intro h0; rw [h0, mul_zero, map_zero] at hj₂; exact hj₂ rfl
    rcases m₁.2 i₁ j₁ hne₁ with ⟨n₁, hn₁x, hn₁y⟩
    rcases m₂.2 i₂ j₂ hne₂ with ⟨n₂, hn₂x, hn₂y⟩
    rw [← hG₁, ← hG₂, bihomQuotProj_mk, bihomQuotProj_mk, ← map_mul, bihomQuotProj_mk,
      bihomComponent_of_isBihomogeneous
        ((bihomComponent_isBihomogeneous i₁ j₁ G₁).mul (bihomComponent_isBihomogeneous i₂ j₂ G₂))] at hj₂
    split_ifs at hj₂ with heq
    · refine ⟨n₁ + n₂, ?_, ?_⟩
      · push_cast [heq.1]; rw [hn₁x, hn₂x]; ring
      · push_cast [heq.2]; rw [hn₁y, hn₂y]; ring
    · exact absurd (map_zero _) hj₂⟩

lemma bihomSliceMul_mem_piece {I_bihom : Ideal (BihomRing N M_gen)} {hI : IsBihomogeneousIdeal I_bihom}
    {k_seg : ℕ} {p₁ q₁ p₂ q₂ n₁ n₂ : ℤ}
    {m₁ : (bihomSliceModule I_bihom hI k_seg p₁ q₁).carrier}
    {m₂ : (bihomSliceModule I_bihom hI k_seg p₂ q₂).carrier}
    (hm₁ : m₁ ∈ (bihomSliceModule I_bihom hI k_seg p₁ q₁).piece n₁)
    (hm₂ : m₂ ∈ (bihomSliceModule I_bihom hI k_seg p₂ q₂).piece n₂) :
    bihomSliceMul m₁ m₂ ∈
      (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)).piece (n₁ + n₂) := by
  change m₁.1 * m₂.1 ∈
    bihomQuotPiece I_bihom hI ((p₁ + p₂) + (n₁ + n₂) * (k_seg : ℤ)) ((q₁ + q₂) + (n₁ + n₂))
  by_cases h₁ : 0 ≤ p₁ + n₁ * (k_seg : ℤ) ∧ 0 ≤ q₁ + n₁
  · rcases Ideal.Quotient.mk_surjective m₁.1 with ⟨G₁, hG₁⟩
    have hm₁_eq : m₁.1 = Ideal.Quotient.mk I_bihom
        (bihomComponent (p₁ + n₁ * (k_seg : ℤ)).toNat (q₁ + n₁).toNat G₁) := by
      rw [← hm₁.1 h₁, ← hG₁, bihomQuotProj_mk]
    rw [hm₁_eq]
    have hmul := mul_mem_bihomQuotPiece (I := I_bihom) (hI := hI)
      (bihomComponent_isBihomogeneous (p₁ + n₁ * (k_seg : ℤ)).toNat (q₁ + n₁).toNat G₁) hm₂
    have h1 : p₂ + n₂ * (k_seg : ℤ) + ((p₁ + n₁ * (k_seg : ℤ)).toNat : ℤ) =
        (p₁ + p₂) + (n₁ + n₂) * (k_seg : ℤ) := by
      rw [Int.toNat_of_nonneg h₁.1]; ring
    have h2 : q₂ + n₂ + ((q₁ + n₁).toNat : ℤ) = (q₁ + q₂) + (n₁ + n₂) := by
      rw [Int.toNat_of_nonneg h₁.2]; ring
    rwa [h1, h2] at hmul
  · rw [hm₁.2 h₁, zero_mul]
    exact (bihomQuotPiece I_bihom hI _ _).zero_mem

/-- Pointwise multiplication on `LocDegZero` for `bihomSliceModule`. -/
def bihomLocMul {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p₁ q₁ p₂ q₂ : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r)
    (x₁ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₁ q₁) σ)
    (x₂ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₂ q₂) σ) :
    LocDegZero (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)) σ :=
  let a₁ := x₁.prop.choose
  let m₁ := x₁.prop.choose_spec.choose
  let hm₁ := x₁.prop.choose_spec.choose_spec.1
  let a₂ := x₂.prop.choose
  let m₂ := x₂.prop.choose_spec.choose
  let hm₂ := x₂.prop.choose_spec.choose_spec.1
  ⟨LocalizedModule.mk (bihomSliceMul m₁ m₂) (simplexPow ℂ σ (a₁ + a₂)),
    ⟨a₁ + a₂, bihomSliceMul m₁ m₂, by
      have hpiece := bihomSliceMul_mem_piece hm₁ hm₂
      have heq : (a₁ : ℤ) * ((r : ℤ) + 1) + (a₂ : ℤ) * ((r : ℤ) + 1) =
          ((a₁ + a₂ : ℕ) : ℤ) * ((r : ℤ) + 1) := by push_cast; ring
      rwa [heq] at hpiece, rfl⟩⟩

lemma bihomLocMul_mk {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p₁ q₁ p₂ q₂ : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r)
    (x₁ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₁ q₁) σ)
    (x₂ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₂ q₂) σ)
    (a₁ a₂ : ℕ)
    (m₁ : (bihomSliceModule I_bihom hI k_seg p₁ q₁).carrier)
    (m₂ : (bihomSliceModule I_bihom hI k_seg p₂ q₂).carrier)
    (hx₁ : x₁.val = LocalizedModule.mk m₁ (simplexPow ℂ σ a₁))
    (hx₂ : x₂.val = LocalizedModule.mk m₂ (simplexPow ℂ σ a₂)) :
    (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ σ x₁ x₂).val =
      LocalizedModule.mk (bihomSliceMul m₁ m₂) (simplexPow ℂ σ (a₁ + a₂)) := by
  let a₁' := x₁.prop.choose
  let m₁' := x₁.prop.choose_spec.choose
  have hx₁' : x₁.val = LocalizedModule.mk m₁' (simplexPow ℂ σ a₁') :=
    x₁.prop.choose_spec.choose_spec.2
  let a₂' := x₂.prop.choose
  let m₂' := x₂.prop.choose_spec.choose
  have hx₂' : x₂.val = LocalizedModule.mk m₂' (simplexPow ℂ σ a₂') :=
    x₂.prop.choose_spec.choose_spec.2
  have heq₁ := LocalizedModule.mk_eq.mp (hx₁'.symm.trans hx₁)
  have heq₂ := LocalizedModule.mk_eq.mp (hx₂'.symm.trans hx₂)
  rcases heq₁ with ⟨⟨_, ⟨t₁, rfl⟩⟩, ht₁⟩
  rcases heq₂ with ⟨⟨_, ⟨t₂, rfl⟩⟩, ht₂⟩
  change LocalizedModule.mk (bihomSliceMul m₁' m₂') (simplexPow ℂ σ (a₁' + a₂')) =
    LocalizedModule.mk (bihomSliceMul m₁ m₂) (simplexPow ℂ σ (a₁ + a₂))
  rw [LocalizedModule.mk_eq]
  refine ⟨simplexPow ℂ σ (t₁ + t₂), Subtype.ext ?_⟩
  have h1 := congrArg Subtype.val ht₁
  have h2 := congrArg Subtype.val ht₂
  change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ t₁)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ a₁)) * m₁'.1) =
    Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ t₁)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ a₁')) * m₁.1) at h1
  change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ t₂)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ a₂)) * m₂'.1) =
    Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ t₂)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ a₂')) * m₂.1) at h2
  change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ (t₁ + t₂))) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ (a₁ + a₂))) * (m₁'.1 * m₂'.1)) =
    Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ (t₁ + t₂))) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ (a₁' + a₂'))) * (m₁.1 * m₂.1))
  simp only [pow_add, map_mul]
  linear_combination
    (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t₂)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ a₂)) * m₂'.1)) * h1 +
    (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t₁)) *
      (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ a₁')) * m₁.1)) * h2

/-- Pointwise multiplication of global Čech sections. -/
def bihomCechH0Mul {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p₁ q₁ p₂ q₂ : ℤ)
    (c₁ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁))
    (c₂ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₂ q₂)) :
    CechH 0 (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)) :=
  ⟨fun σ => bihomLocMul hI k_seg p₁ q₁ p₂ q₂ σ (c₁.1 σ) (c₂.1 σ), by
    funext τ
    change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) •
      LocDegZero.resMap _ τ j (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ (face τ j) (c₁.1 (face τ j)) (c₂.1 (face τ j)))) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]
    have hc₁ : LocDegZero.resMap _ τ 0 (c₁.1 (face τ 0)) = LocDegZero.resMap _ τ 1 (c₁.1 (face τ 1)) := by
      have h0 := congrFun c₁.2 τ
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) • LocDegZero.resMap _ τ j (c₁.1 (face τ j))) = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have hc₂ : LocDegZero.resMap _ τ 0 (c₂.1 (face τ 0)) = LocDegZero.resMap _ τ 1 (c₂.1 (face τ 1)) := by
      have h0 := congrFun c₂.2 τ
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) • LocDegZero.resMap _ τ j (c₂.1 (face τ j))) = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have hres_mul : ∀ (j : Fin 2)
        (x₁ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₁ q₁) (face τ j))
        (x₂ : LocDegZero (bihomSliceModule I_bihom hI k_seg p₂ q₂) (face τ j)),
        LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)) τ j
          (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ (face τ j) x₁ x₂) =
        bihomLocMul hI k_seg p₁ q₁ p₂ q₂ τ
          (LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg p₁ q₁) τ j x₁)
          (LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg p₂ q₂) τ j x₂) := by
      intro j x₁ x₂
      rcases x₁.prop with ⟨a₁, m₁, _, hx₁⟩
      rcases x₂.prop with ⟨a₂, m₂, _, hx₂⟩
      apply LocDegZero.ext
      have hL : (LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)) τ j
          (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ (face τ j) x₁ x₂)).val =
          LocalizedModule.mk
            ((MvPolynomial.X (τ j) : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ^ (a₁ + a₂) •
              bihomSliceMul m₁ m₂)
            (simplexPow ℂ τ (a₁ + a₂)) := by
        change LocDegZero.resLoc _ τ j (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ (face τ j) x₁ x₂).val = _
        rw [bihomLocMul_mk hI k_seg p₁ q₁ p₂ q₂ (face τ j) x₁ x₂ a₁ a₂ m₁ m₂ hx₁ hx₂]
        exact LocDegZero.resLoc_mk _ τ j (a₁ + a₂) (bihomSliceMul m₁ m₂)
      have hR₁ : (LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg p₁ q₁) τ j x₁).val =
          LocalizedModule.mk
            ((MvPolynomial.X (τ j) : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ^ a₁ • m₁)
            (simplexPow ℂ τ a₁) := by
        change LocDegZero.resLoc _ τ j x₁.val = _
        rw [hx₁]
        exact LocDegZero.resLoc_mk _ τ j a₁ m₁
      have hR₂ : (LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg p₂ q₂) τ j x₂).val =
          LocalizedModule.mk
            ((MvPolynomial.X (τ j) : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ^ a₂ • m₂)
            (simplexPow ℂ τ a₂) := by
        change LocDegZero.resLoc _ τ j x₂.val = _
        rw [hx₂]
        exact LocDegZero.resLoc_mk _ τ j a₂ m₂
      rw [hL, bihomLocMul_mk hI k_seg p₁ q₁ p₂ q₂ τ _ _ a₁ a₂ _ _ hR₁ hR₂]
      congr 1
      apply Subtype.ext
      change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((MvPolynomial.X (τ j)) ^ (a₁ + a₂))) *
          (m₁.1 * m₂.1) =
        (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((MvPolynomial.X (τ j)) ^ a₁)) * m₁.1) *
        (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((MvPolynomial.X (τ j)) ^ a₂)) * m₂.1)
      rw [pow_add, map_mul, map_mul]
      ring
    rw [neg_one_smul, hres_mul 0, hres_mul 1, hc₁, hc₂, add_neg_cancel]⟩

lemma bihomCechH0Eval_mul {I_bihom : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p₁ q₁ p₂ q₂ : ℤ)
    (c₁ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁))
    (c₂ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₂ q₂))
    (xy : BihomPoint I_bihom) :
    bihomCechH0Eval I_bihom hI k_seg (p₁ + p₂) (q₁ + q₂)
        (bihomCechH0Mul hI k_seg p₁ q₁ p₂ q₂ c₁ c₂) xy =
      bihomCechH0Eval I_bihom hI k_seg p₁ q₁ c₁ xy *
        bihomCechH0Eval I_bihom hI k_seg p₂ q₂ c₂ xy := by
  let h := bihomPoint_exists_segre_ne_zero k_seg xy
  let ν := h.choose
  have hν : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  rcases (c₁.1 (vertexSimplex ν)).prop with ⟨a₁, m₁, _, hx₁⟩
  rcases (c₂.1 (vertexSimplex ν)).prop with ⟨a₂, m₂, _, hx₂⟩
  rcases Ideal.Quotient.mk_surjective m₁.1 with ⟨F₁, hF₁⟩
  rcases Ideal.Quotient.mk_surjective m₂.1 with ⟨F₂, hF₂⟩
  have hmul_val := bihomLocMul_mk hI k_seg p₁ q₁ p₂ q₂ (vertexSimplex ν)
    (c₁.1 (vertexSimplex ν)) (c₂.1 (vertexSimplex ν)) a₁ a₂ m₁ m₂ hx₁ hx₂
  change bihomLocEvalAt hI k_seg (p₁ + p₂) (q₁ + q₂) xy ν hν
      (bihomLocMul hI k_seg p₁ q₁ p₂ q₂ (vertexSimplex ν) (c₁.1 (vertexSimplex ν)) (c₂.1 (vertexSimplex ν))) =
    bihomLocEvalAt hI k_seg p₁ q₁ xy ν hν (c₁.1 (vertexSimplex ν)) *
      bihomLocEvalAt hI k_seg p₂ q₂ xy ν hν (c₂.1 (vertexSimplex ν))
  rw [bihomLocEvalAt_mk hI k_seg (p₁ + p₂) (q₁ + q₂) xy ν hν _ (a₁ + a₂) (bihomSliceMul m₁ m₂)
      (F₁ * F₂) (by rw [map_mul, hF₁, hF₂]; rfl) hmul_val,
    bihomLocEvalAt_mk hI k_seg p₁ q₁ xy ν hν _ a₁ m₁ F₁ hF₁ hx₁,
    bihomLocEvalAt_mk hI k_seg p₂ q₂ xy ν hν _ a₂ m₂ F₂ hF₂ hx₂]
  rw [map_mul, pow_add, div_mul_div_comm]

/-- Canonical saturation map `bihomSliceModule I hI k_seg p q → bihomSliceModule (bihomSatIdeal k_seg I) _ k_seg p q`. -/
def bihomSatMap (k_seg : ℕ) (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (p q : ℤ) :
    GradedSHom (bihomSliceModule I_bihom hI k_seg p q)
      (bihomSliceModule (bihomSatIdeal k_seg I_bihom)
        (bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI) k_seg p q) where
  toLinearMap := {
    toFun := fun x =>
      ⟨Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1, fun d₁ d₂ hne => by
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        have hne' : bihomQuotProj I_bihom hI d₁ d₂ x.1 ≠ 0 := by
          intro h0
          rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
          rw [← hG] at hne
          change bihomQuotProj (bihomSatIdeal k_seg I_bihom) _ d₁ d₂
            (Ideal.Quotient.mk (bihomSatIdeal k_seg I_bihom) G) ≠ 0 at hne
          rw [bihomQuotProj_mk] at hne
          exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (le_bihomSatIdeal k_seg I_bihom h0))
        exact x.2 d₁ d₂ hne'⟩
    map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
    map_smul' := fun P x => by
      apply Subtype.ext
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
          (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg P) * x.1) =
        Ideal.Quotient.mk (bihomSatIdeal k_seg I_bihom) (weightedSegreEmb N M_gen k_seg P) *
          Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1
      rw [← hG, ← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul]
  }
  map_piece := fun n {x} hx => by
    change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1 ∈
      bihomQuotPiece (bihomSatIdeal k_seg I_bihom)
        (bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI)
        (p + n * (k_seg : ℤ)) (q + n)
    refine ⟨fun h => ?_, fun h => by rw [hx.2 h, map_zero]⟩
    rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
    have hproj := hx.1 h
    rw [← hG, bihomQuotProj_mk] at hproj
    have hdiff : bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G ∈ I_bihom :=
      (Ideal.Quotient.eq).mp hproj
    rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
    exact (Ideal.Quotient.eq).mpr (le_bihomSatIdeal k_seg I_bihom hdiff)

/-- Saturation invariance of Čech cohomology: `bihomSatMap` induces a `ℂ`-linear isomorphism on
`CechH q` for every `q : ℕ` and every `(p, q_deg) : ℤ × ℤ`. -/
def bihomSatCechHEquiv (k_seg : ℕ) (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (p q_deg : ℤ) (q : ℕ) :
    CechH q (bihomSliceModule I_bihom hI k_seg p q_deg) ≃ₗ[ℂ]
      CechH q (bihomSliceModule (bihomSatIdeal k_seg I_bihom)
        (bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI) k_seg p q_deg) := by
  let I_sat := bihomSatIdeal k_seg I_bihom
  let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
  let M₁ := bihomSliceModule I_bihom hI k_seg p q_deg
  let M₂ := bihomSliceModule I_sat hI_sat k_seg p q_deg
  let π := bihomSatMap k_seg I_bihom hI p q_deg
  have hπ_surj : Function.Surjective π := by
    intro y
    have hpiece : ∀ n : ℤ, ∃ x, π x = M₂.proj n y := by
      intro n
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q_deg + n
      · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
        let Gc := bihomComponent (p + n * (k_seg : ℤ)).toNat (q_deg + n).toNat G
        refine ⟨⟨Ideal.Quotient.mk I_bihom Gc, fun d₁ d₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · exact ⟨n, by omega, by omega⟩
          · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q_deg := y
        change Ideal.Quotient.mk I_sat Gc = (bihomSliceProjFun I_sat hI_sat k_seg p q_deg n y').1
        rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG, bihomQuotProj_mk]
      · refine ⟨0, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q_deg := y
        change (0 : BihomRing N M_gen ⧸ I_sat) = (bihomSliceProjFun I_sat hI_sat k_seg p q_deg n y').1
        rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    choose f hf using hpiece
    refine ⟨∑ n ∈ (M₂.proj_support y).toFinset, f n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M₂.sum_proj y (M₂.proj_support y).toFinset
      (fun _ hn => (M₂.proj_support y).mem_toFinset.mpr hn)]
    refine Finset.sum_congr rfl fun n _ => hf n
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim N M_gen k_seg) s),
      Function.Bijective (LocDegZero.map π σ) := by
    intro s σ
    refine ⟨?_, locDegZero_map_surjective π hπ_surj σ⟩
    intro x y hxy
    have hzero : LocDegZero.map π σ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    rcases (x - y).prop with ⟨k, m, _, hval⟩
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
        rw [map_smul]; exact congrArg Subtype.val ht
      exact h1
    rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
    have hG_sat : (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ t * G ∈ I_sat := by
      have h1 : Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
          (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ t)) *
            Ideal.Quotient.mk I_bihom G) = 0 := by
        rw [hG]; exact hpow_mem
      rw [← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, map_pow] at h1
      exact h1
    rcases hG_sat with ⟨r, hr⟩
    have hprod_div : ∃ Q : PolyRing ℂ (weightedSegreDim N M_gen k_seg),
        simplexProd ℂ σ = MvPolynomial.X (σ 0) * Q := by
      refine ⟨∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ j), ?_⟩
      unfold simplexProd
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (s + 1) => (MvPolynomial.X (σ j) : PolyRing ℂ _)) (Finset.mem_univ 0)]
    rcases hprod_div with ⟨Q, hQ⟩
    have hkill : (simplexProd ℂ σ) ^ (r + t) • m = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg ((simplexProd ℂ σ) ^ (r + t))) * m.1 = 0
      rw [← hG, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_add, map_mul, map_pow, map_pow]
      have heq : (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ r *
          (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ t * G =
          (weightedSegreEmb N M_gen k_seg Q) ^ r *
            ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ 0))) ^ r *
              ((weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ t * G)) := by
        rw [hQ, map_mul, mul_pow]; ring
      rw [heq]
      exact I_bihom.mul_mem_left _ (hr (σ 0))
    apply LocDegZero.ext
    rw [hval]
    change LocalizedModule.mk m (simplexPow ℂ σ k) =
      (0 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M₁.carrier)
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd ℂ σ)), LocalizedModule.mk_eq]
    exact ⟨simplexPow ℂ σ (r + t), by simp [simplexPow]; exact hkill⟩
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap π s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map π σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  have hH_bij : Function.Bijective (cechHMap π q) := by
    cases q with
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
  exact LinearEquiv.ofBijective (cechHMap π q) hH_bij

/-- Evaluation compatibility of `bihomCechH0Eval` with `bihomMulF`. -/
lemma bihomCechH0Eval_bihomMulF (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (k_seg α β : ℕ) (F : BihomRing N M_gen)
    (hF : IsBihomogeneous F α β) (p q : ℤ)
    (c : CechH 0 (bihomSliceModule I_bihom hI k_seg (p - (α : ℤ)) (q - (β : ℤ))))
    (xy : BihomPoint I_bihom) :
    bihomCechH0Eval I_bihom hI k_seg p q
        (cechHMap (bihomMulF I_bihom hI k_seg α β F hF p q) 0 c) xy =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F *
        bihomCechH0Eval I_bihom hI k_seg (p - (α : ℤ)) (q - (β : ℤ)) c xy := by
  let h := bihomPoint_exists_segre_ne_zero k_seg xy
  let ν := h.choose
  have hν : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  rcases (c.1 (vertexSimplex ν)).prop with ⟨a, m, _, hx⟩
  rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
  have hmap_val :
      ((cechHMap (bihomMulF I_bihom hI k_seg α β F hF p q) 0 c).1 (vertexSimplex ν)).val =
      LocalizedModule.mk (bihomMulF I_bihom hI k_seg α β F hF p q m)
        (simplexPow ℂ (vertexSimplex ν) a) := by
    change LocDegZero.mapLoc (bihomMulF I_bihom hI k_seg α β F hF p q) (vertexSimplex ν)
      (c.1 (vertexSimplex ν)).val = _
    rw [hx]
    exact LocDegZero.mapLoc_mk _ (vertexSimplex ν) m (simplexPow ℂ (vertexSimplex ν) a)
  change bihomLocEvalAt hI k_seg p q xy ν hν _ =
    MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F *
      bihomLocEvalAt hI k_seg (p - (α : ℤ)) (q - (β : ℤ)) xy ν hν (c.1 (vertexSimplex ν))
  rw [bihomLocEvalAt_mk hI k_seg p q xy ν hν _ a (bihomMulF I_bihom hI k_seg α β F hF p q m)
      (F * G) (by rw [map_mul, hG]; rfl) hmap_val,
    bihomLocEvalAt_mk hI k_seg (p - (α : ℤ)) (q - (β : ℤ)) xy ν hν _ a m G hG hx]
  rw [map_mul, mul_div_assoc]

/-- Evaluation compatibility of `bihomCechH0Eval` with `bihomQuotMap`. -/
lemma bihomCechH0Eval_bihomQuotMap (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (k_seg α β : ℕ) (F : BihomRing N M_gen)
    (hF : IsBihomogeneous F α β) (p q : ℤ)
    (c : CechH 0 (bihomSliceModule I_bihom hI k_seg p q))
    (y : BihomPoint (I_bihom ⊔ Ideal.span {F})) :
    let hJ := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hF
    let ι : BihomPoint (I_bihom ⊔ Ideal.span {F}) → BihomPoint I_bihom :=
      fun z => ⟨z.1, z.2.1, z.2.2.1, fun G hG => z.2.2.2 G (Ideal.mem_sup_left hG)⟩
    bihomCechH0Eval I_bihom hI k_seg p q c (ι y) =
      bihomCechH0Eval (I_bihom ⊔ Ideal.span {F}) hJ k_seg p q
        (cechHMap (bihomQuotMap I_bihom hI k_seg α β F hF p q) 0 c) y := by
  intro hJ ι
  let h := bihomPoint_exists_segre_ne_zero k_seg y
  let ν := h.choose
  have hν : bihomSegreEval k_seg y (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  rcases (c.1 (vertexSimplex ν)).prop with ⟨a, m, _, hx⟩
  rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
  have hL : bihomCechH0Eval I_bihom hI k_seg p q c (ι y) =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hI k_seg p q (ι y) ν hν (c.1 (vertexSimplex ν)) a m G hG hx
  have hmap_val :
      ((cechHMap (bihomQuotMap I_bihom hI k_seg α β F hF p q) 0 c).1 (vertexSimplex ν)).val =
      LocalizedModule.mk (bihomQuotMap I_bihom hI k_seg α β F hF p q m)
        (simplexPow ℂ (vertexSimplex ν) a) := by
    change LocDegZero.mapLoc (bihomQuotMap I_bihom hI k_seg α β F hF p q) (vertexSimplex ν)
      (c.1 (vertexSimplex ν)).val = _
    rw [hx]
    exact LocDegZero.mapLoc_mk _ (vertexSimplex ν) m (simplexPow ℂ (vertexSimplex ν) a)
  have hR : bihomCechH0Eval (I_bihom ⊔ Ideal.span {F}) hJ k_seg p q
        (cechHMap (bihomQuotMap I_bihom hI k_seg α β F hF p q) 0 c) y =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hJ k_seg p q y ν hν _ a (bihomQuotMap I_bihom hI k_seg α β F hF p q m) G
      (by
        change Ideal.Quotient.mk (I_bihom ⊔ Ideal.span {F}) G =
          Ideal.Quotient.factor (le_sup_left : I_bihom ≤ I_bihom ⊔ Ideal.span {F}) m.1
        rw [← hG, Ideal.Quotient.factor_mk])
      hmap_val
  rw [hL, hR]

/-- Evaluation compatibility of `bihomCechH0Eval` with `bihomSatMap`. -/
lemma bihomCechH0Eval_bihomSatMap (k_seg : ℕ) (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (p q : ℤ)
    (c : CechH 0 (bihomSliceModule I_bihom hI k_seg p q))
    (y : BihomPoint (bihomSatIdeal k_seg I_bihom)) :
    let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
    let ι : BihomPoint (bihomSatIdeal k_seg I_bihom) → BihomPoint I_bihom :=
      fun z => ⟨z.1, z.2.1, z.2.2.1, fun G hG => z.2.2.2 G (le_bihomSatIdeal k_seg I_bihom hG)⟩
    bihomCechH0Eval I_bihom hI k_seg p q c (ι y) =
      bihomCechH0Eval (bihomSatIdeal k_seg I_bihom) hI_sat k_seg p q
        (bihomSatCechHEquiv k_seg I_bihom hI p q 0 c) y := by
  intro hI_sat ι
  let h := bihomPoint_exists_segre_ne_zero k_seg y
  let ν := h.choose
  have hν : bihomSegreEval k_seg y (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  rcases (c.1 (vertexSimplex ν)).prop with ⟨a, m, _, hx⟩
  rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
  have hL : bihomCechH0Eval I_bihom hI k_seg p q c (ι y) =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hI k_seg p q (ι y) ν hν (c.1 (vertexSimplex ν)) a m G hG hx
  have hmap_val :
      ((bihomSatCechHEquiv k_seg I_bihom hI p q 0 c).1 (vertexSimplex ν)).val =
      LocalizedModule.mk (bihomSatMap k_seg I_bihom hI p q m)
        (simplexPow ℂ (vertexSimplex ν) a) := by
    change LocDegZero.mapLoc (bihomSatMap k_seg I_bihom hI p q) (vertexSimplex ν)
      (c.1 (vertexSimplex ν)).val = _
    rw [hx]
    exact LocDegZero.mapLoc_mk _ (vertexSimplex ν) m (simplexPow ℂ (vertexSimplex ν) a)
  have hR : bihomCechH0Eval (bihomSatIdeal k_seg I_bihom) hI_sat k_seg p q
        (bihomSatCechHEquiv k_seg I_bihom hI p q 0 c) y =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hI_sat k_seg p q y ν hν _ a (bihomSatMap k_seg I_bihom hI p q m) G
      (by
        change Ideal.Quotient.mk (bihomSatIdeal k_seg I_bihom) G =
          Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) m.1
        rw [← hG, Ideal.Quotient.factor_mk])
      hmap_val
  rw [hL, hR]

/-- **Polarized Cohomological Variety for `D = A - E` (`bihomDivisorVariety`):**
Given a bihomogeneous ideal `I_bihom ⊆ BihomRing N M_gen`, `1 ≤ k_seg`, `k₀_gen`, dimension `d`,
and padding ranks `r`, constructs the `PolarizedCohomVariety ℂ (weightedSegreDim N M_gen k_seg)`
whose degree-`n` complex is `mkSplitComplex` on
`fun q => CechH q (bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n)`
(finite-dimensional by `BivariateBlowupEuler.bihomSliceModule_finite` +
`ProjectiveSubvarietyCohomology.serre_finiteness`). -/
def bihomDivisorVariety {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ) :
    PolarizedCohomVariety ℂ (weightedSegreDim N M_gen k_seg) where
  dim := d
  Pt := BihomPoint I_bihom
  complex n :=
    letI := bihomSliceModule_finite hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n
    mkSplitComplex ℂ
      (fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n))
      (r n)
  ev n :=
    letI := bihomSliceModule_finite hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n
    (bihomCechH0Eval I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n).comp
      (mkSplitComplex_cohom_equiv ℂ
        (fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
          CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n))
        (r n) 0).toLinearMap

/-- Canonical cohomology isomorphism for `bihomDivisorVariety`. -/
def bihomDivisorVariety_cohom_equiv {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ)
    (n : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    cohom ((bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r).complex n) q ≃ₗ[ℂ]
      CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n) :=
  letI := bihomSliceModule_finite hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n
  mkSplitComplex_cohom_equiv ℂ
    (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
      CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n))
    (r n) q

lemma bihomDivisorVariety_ev_apply {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ)
    (n : ℤ) (t : cohom ((bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r).complex n) 0)
    (xy : BihomPoint I_bihom) :
    (bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r).ev n t xy =
      bihomCechH0Eval I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n
        (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r n 0 t) xy := rfl

/-- **Euler Characteristic Identification (`bihomDivisorVariety_eulerChar_eq`):**
For every `n : ℤ`, `eulerChar ((bihomDivisorVariety ...).complex n)` equals
`bihomEulerChar hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n`. -/
theorem bihomDivisorVariety_eulerChar_eq {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ) (n : ℤ) :
    eulerChar ((bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r).complex n) =
      bihomEulerChar hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n := by
  let M_mod := bihomSliceModule I_bihom hI k_seg (n * (1 - (k₀_gen : ℤ))) n
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_mod.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI (n * (1 - (k₀_gen : ℤ))) n
  change eulerChar (mkSplitComplex ℂ
      (fun q : Fin (weightedSegreDim N M_gen k_seg + 1) => CechH (q : ℕ) M_mod) (r n)) =
    eulerChar (projSubschemeComplex M_mod)
  rw [mkSplitComplex_eulerChar, eulerChar_eq_cohom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(projSubschemeComplex_cohom_equiv M_mod i).finrank_eq]

end BihomDivisorVariety

/-! ### Section 2: Zero-Dimensional Base Case (`dim = 0`) & Tensor Powers (`bpf_mul`) -/

section DimZeroAndBpf

variable {N M_gen : ℕ}

/-- Twist isomorphism `CechH q' (bihomSliceModule I hI k_seg (p + m * k_seg) (q + m)) ≃ₗ[ℂ]
CechH q' ((bihomSliceModule I hI k_seg p q).twist m)`. -/
def bihomSliceModule_twist_cechHEquiv (k_seg : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (p q m : ℤ) (q' : ℕ) :
    CechH q' (bihomSliceModule I_bihom hI k_seg (p + m * (k_seg : ℤ)) (q + m)) ≃ₗ[ℂ]
      CechH q' ((bihomSliceModule I_bihom hI k_seg p q).twist m) :=
  let f : GradedSHom (bihomSliceModule I_bihom hI k_seg (p + m * (k_seg : ℤ)) (q + m))
      ((bihomSliceModule I_bihom hI k_seg p q).twist m) :=
    { toLinearMap := {
        toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
          rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
          exact ⟨m + n, by rw [h1]; ring, by rw [h2]; ring⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      map_piece := fun n {x} hx => by
        change x.1 ∈ bihomQuotPiece I_bihom hI (p + (n + m) * (k_seg : ℤ)) (q + (n + m))
        have h1 : p + m * (k_seg : ℤ) + n * (k_seg : ℤ) = p + (n + m) * (k_seg : ℤ) := by ring
        have h2 : q + m + n = q + (n + m) := by ring
        rw [← h1, ← h2]
        exact hx }
  let g : GradedSHom ((bihomSliceModule I_bihom hI k_seg p q).twist m)
      (bihomSliceModule I_bihom hI k_seg (p + m * (k_seg : ℤ)) (q + m)) :=
    { toLinearMap := {
        toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
          rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
          exact ⟨n - m, by rw [h1]; ring, by rw [h2]; ring⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      map_piece := fun n {x} hx => by
        change x.1 ∈ bihomQuotPiece I_bihom hI (p + m * (k_seg : ℤ) + n * (k_seg : ℤ)) (q + m + n)
        have h1 : p + (n + m) * (k_seg : ℤ) = p + m * (k_seg : ℤ) + n * (k_seg : ℤ) := by ring
        have h2 : q + (n + m) = q + m + n := by ring
        rw [← h1, ← h2]
        exact hx }
  cechHEquivOfIso f g (fun _ => rfl) (fun _ => rfl) q'

/-- If `bihomSatIdeal k_seg J = ⊤`, then `CechH q' (bihomSliceModule J hJ k_seg p q)` is
`Subsingleton` for EVERY `q' : ℕ` and EVERY `p q : ℤ`. -/
lemma cechH_bihomSliceModule_subsingleton_of_sat_top (k_seg : ℕ)
    (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J)
    (htop : bihomSatIdeal k_seg J = ⊤) (p q : ℤ) (q' : ℕ) :
    Subsingleton (CechH q' (bihomSliceModule J hJ k_seg p q)) := by
  let e := bihomSatCechHEquiv k_seg J hJ p q q'
  let M_sat := bihomSliceModule (bihomSatIdeal k_seg J)
    (bihomSatIdeal_isBihomogeneousIdeal k_seg J hJ) k_seg p q
  have hsub_quot : Subsingleton (BihomRing N M_gen ⧸ bihomSatIdeal k_seg J) := by
    rw [htop]; infer_instance
  have hsub_M : Subsingleton M_sat.carrier :=
    ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
  have hloc_sub : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim N M_gen k_seg) s),
      Subsingleton (LocDegZero M_sat σ) := fun s σ =>
    ⟨fun a b => LocDegZero.ext (by
      rcases a.prop with ⟨k₁, m₁, _, ha⟩
      rcases b.prop with ⟨k₂, m₂, _, hb⟩
      rw [ha, hb, Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0,
        LocalizedModule.zero_mk, LocalizedModule.zero_mk])⟩
  have hcc_sub : ∀ s : ℕ, Subsingleton (CechCochain M_sat s) := fun s =>
    ⟨fun c₁ c₂ => funext fun σ => Subsingleton.elim (c₁ σ) (c₂ σ)⟩
  have hH_sub : Subsingleton (CechH q' M_sat) := by
    cases q' with
    | zero =>
      have := hcc_sub 0
      exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    | succ r =>
      have := hcc_sub (r + 1)
      exact ⟨fun a b => by
        induction a using cechH_succ_ind with
        | h ca =>
        induction b using cechH_succ_ind with
        | h cb =>
        congr 1; exact Subtype.ext (Subsingleton.elim ca.1 cb.1)⟩
  exact e.toEquiv.subsingleton

/-- For a bihomogeneous non-zerodivisor `F` of bidegree `(α, β)` with
`bihomSatIdeal k_seg (I_bihom ⊔ ⟨F⟩) = ⊤`, multiplication `bihomMulF` induces a bijection
on `CechH q'` for every `q' : ℕ` and every `(p, q) : ℤ × ℤ`. -/
lemma bihomMulF_cechHMap_bijective (k_seg α β : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β)
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0)
    (htop : bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) = ⊤) (p q : ℤ) (q' : ℕ) :
    Function.Bijective (cechHMap (bihomMulF I_bihom hI k_seg α β F hF p q) q') := by
  let hJ := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hF
  let f := bihomMulF I_bihom hI k_seg α β F hF p q
  let g := bihomQuotMap I_bihom hI k_seg α β F hF p q
  have hf : Function.Injective f := bihomMulF_injective I_bihom hI k_seg α β F hF hnzd p q
  have hg : Function.Surjective g := bihomQuotMap_surjective I_bihom hI k_seg α β F hF p q
  have hexact := bihom_section_graded_exact I_bihom hI k_seg α β F hF p q
  constructor
  · cases q' with
    | zero => exact cechH0_map_injective f hf
    | succ r =>
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx_ker : x ∈ LinearMap.ker (cechHMap f (r + 1)) := hx
      rw [← cechH_exact_at_sub f g hf hg hexact r] at hx_ker
      rcases hx_ker with ⟨c, rfl⟩
      have hsub := cechH_bihomSliceModule_subsingleton_of_sat_top k_seg
        (I_bihom ⊔ Ideal.span {F}) hJ htop p q r
      rw [Subsingleton.elim c 0, map_zero]
  · intro y
    have hsub := cechH_bihomSliceModule_subsingleton_of_sat_top k_seg
      (I_bihom ⊔ Ideal.span {F}) hJ htop p q q'
    have hy_ker : y ∈ LinearMap.ker (cechHMap g q') := Subsingleton.elim (cechHMap g q' y) 0
    rw [← cechH_exact_at_mid f g hf hg hexact q'] at hy_ker
    exact hy_ker

/-- Helper for `dim = 0`: for any saturated bihomogeneous ideal `I_bihom` with proper
0-dimensional Segre pullback (`projDim I_proj = 0`), there exist `(1, 0)` and `(0, 1)`
non-zerodivisors `L_X, L_Y` whose extensions both saturate to `⊤`. -/
lemma dim_zero_exists_nzd_sat_top {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0) :
    ∃ (L_X L_Y : BihomRing N M_gen),
      IsBihomogeneous L_X 1 0 ∧ IsBihomogeneous L_Y 0 1 ∧
      (∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom L_X * x = 0 → x = 0) ∧
      (∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom L_Y * x = 0 → x = 0) ∧
      bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {L_X}) = ⊤ ∧
      bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {L_Y}) = ⊤ := by
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
  have hno_irrel : irrelQuotIdeal I_proj ∉
      associatedPrimes (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj) := by
    have hsat_eq : I_proj = satIdeal I_proj := by
      rw [← comap_bihomSatIdeal_eq_satIdeal, hSat]
    rw [hsat_eq]
    exact satIdeal_no_irrel_associatedPrimes _
  have hht_pos : 1 ≤ (irrelQuotIdeal I_proj).height :=
    height_pos_of_no_irrel (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper hno_irrel
  have hht_fin : (irrelQuotIdeal I_proj).height ≠ ⊤ := by
    have hI_le : I_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
      homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper
    have : (irrelQuotIdeal I_proj).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
    have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) =
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj) ≤
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le I_proj).trans (le_of_eq hpoly_dim)
    have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I_proj)).trans hR_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
  have hht_eq1 : (irrelQuotIdeal I_proj).height = 1 := by
    rw [← ENat.natCast_toNat hht_fin]
    have hge1 : 1 ≤ (irrelQuotIdeal I_proj).height.toNat := by
      rw [← ENat.natCast_toNat hht_fin] at hht_pos
      exact_mod_cast hht_pos
    have hto0 : (irrelQuotIdeal I_proj).height.toNat - 1 = 0 := hdim0
    have hle1 : (irrelQuotIdeal I_proj).height.toNat ≤ 1 := by omega
    have heq1 : (irrelQuotIdeal I_proj).height.toNat = 1 := le_antisymm hle1 hge1
    rw [heq1]; rfl
  rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hSat] at hLX_nzd hLY_nzd
  have hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) (1 * k_seg) 1 := by
    have h1 := hLX_bihom.pow k_seg
    simpa [Nat.mul_one, Nat.mul_zero, one_mul] using h1.mul hLY_bihom
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hs_bihom with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let P_s : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    MvPolynomial.rename (weightedSegreEquiv N M_gen k_seg).symm Q₀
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
    change ((Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg).symm γ).sum fun _ k => k) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hγ1
  have hφPs : weightedSegreEmb N M_gen k_seg P_s = L_X ^ k_seg * L_Y := by
    dsimp only [weightedSegreEmb, P_s]
    rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
    have hid : (weightedSegreEquiv N M_gen k_seg) ∘ (weightedSegreEquiv N M_gen k_seg).symm = id := by
      funext z; simp
    rw [hid, MvPolynomial.rename_id]
    exact hQ₀_eq
  have hPs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj, P_s • x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
    change Ideal.Quotient.mk I_proj (P_s * A) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    change weightedSegreEmb N M_gen k_seg (P_s * A) ∈ I_bihom at hx
    rw [map_mul, hφPs] at hx
    have hmul0 : Ideal.Quotient.mk I_bihom (L_X ^ k_seg * L_Y) *
        Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg A) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M_gen ⧸ I_bihom),
        Ideal.Quotient.mk I_bihom (L_X ^ r) * z = 0 → z = 0 := by
      intro r; induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLX_nzd _ hz)
    rw [map_mul, mul_assoc] at hmul0
    change weightedSegreEmb N M_gen k_seg A ∈ I_bihom
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (hLY_nzd _ (hpow_nzd k_seg _ hmul0))
  have hdrop : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat + 1 =
      (irrelQuotIdeal I_proj).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper le_rfl hPs_hom hPs_nzd
  have hht_Ps_zero : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height = 0 := by
    have hto1 : (irrelQuotIdeal I_proj).height.toNat = 1 := by rw [hht_eq1]; rfl
    have hto0 : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat = 0 := by omega
    have hPs_le : I_proj ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
      sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper)
        ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
    have hle1 : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height ≤ (irrelQuotIdeal I_proj).height :=
      height_irrelQuotIdeal_le_of_prime_le
        (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper)
        hPs_le (fun _ _ hQ => le_trans le_sup_left hQ)
    rw [hht_eq1] at hle1
    have hfin : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1
    rw [← ENat.natCast_toNat hfin, hto0]; rfl
  have hsat_Ps_top : satIdeal (I_proj ⊔ Ideal.span {P_s}) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hPs_ne : I_proj ⊔ Ideal.span {P_s} ≠ ⊤ := by
      intro htop
      have hle : I_proj ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
        sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper)
          ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
      exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
    intro ν
    rcases exists_X_pow_mem_of_height_zero
      (isGradedSubmodule_sup_span_singleton _
        (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hPs_hom)
      hPs_ne hht_Ps_zero ν with ⟨r, hr⟩
    exact ⟨r, by rw [mul_one]; exact hr⟩
  have hsat_top_of_mem : ∀ J : Ideal (BihomRing N M_gen),
      I_bihom ≤ J → L_X ^ k_seg * L_Y ∈ J → bihomSatIdeal k_seg J = ⊤ := by
    intro J hIJ hmem
    rw [Ideal.eq_top_iff_one]
    have h1_mem : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
        satIdeal (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) := by
      have hle : I_proj ⊔ Ideal.span {P_s} ≤
          Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J := by
        refine sup_le (Ideal.comap_mono hIJ) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        change weightedSegreEmb N M_gen k_seg P_s ∈ J
        rwa [hφPs]
      have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
          satIdeal (I_proj ⊔ Ideal.span {P_s}) := by rw [hsat_Ps_top]; trivial
      intro ν
      rcases h1 ν with ⟨r, hr⟩
      exact ⟨r, hle hr⟩
    rw [← comap_bihomSatIdeal_eq_satIdeal] at h1_mem
    simpa using h1_mem
  have hLX_mem : L_X ^ k_seg * L_Y ∈ I_bihom ⊔ Ideal.span {L_X} := by
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton]
    have hk1 : k_seg = 1 + (k_seg - 1) := by omega
    refine ⟨L_X ^ (k_seg - 1) * L_Y, ?_⟩
    conv_lhs => rw [hk1, pow_add, pow_one]
    ring
  have hLY_mem : L_X ^ k_seg * L_Y ∈ I_bihom ⊔ Ideal.span {L_Y} := by
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton]
    exact ⟨L_X ^ k_seg, by ring⟩
  exact ⟨L_X, L_Y, hLX_bihom, hLY_bihom, hLX_nzd, hLY_nzd,
    hsat_top_of_mem _ le_sup_left hLX_mem, hsat_top_of_mem _ le_sup_left hLY_mem⟩

/-- **Unconditional Zero-Dimensional Higher Vanishing (`bihom_dim_zero_slice_vanishing`):**
For any saturated bihomogeneous ideal `I_bihom` with proper 0-dimensional Segre pullback,
`CechH q' (bihomSliceModule I_bihom hI k_seg p q)` vanishes for ALL `q' ≥ 1` and ALL `p q : ℤ`! -/
theorem bihom_dim_zero_slice_vanishing {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0)
    (p q : ℤ) (q' : ℕ) (hq' : 1 ≤ q') :
    Subsingleton (CechH q' (bihomSliceModule I_bihom hI k_seg p q)) := by
  rcases dim_zero_exists_nzd_sat_top hk_seg I_bihom hI hSat hProper hdim0 with
    ⟨L_X, L_Y, hLX_bihom, hLY_bihom, hLX_nzd, hLY_nzd, hLX_top, hLY_top⟩
  have hshiftX : ∀ (a b : ℤ),
      Nonempty (CechH q' (bihomSliceModule I_bihom hI k_seg a b) ≃ₗ[ℂ]
        CechH q' (bihomSliceModule I_bihom hI k_seg (a + 1) b)) := by
    intro a b
    have hbij := bihomMulF_cechHMap_bijective k_seg 1 0 I_bihom hI L_X hLX_bihom hLX_nzd hLX_top
      (a + 1) b q'
    have heq1 : a + 1 - ((1 : ℕ) : ℤ) = a := by omega
    have heq2 : b - ((0 : ℕ) : ℤ) = b := by omega
    let e := LinearEquiv.ofBijective _ hbij
    rw [heq1, heq2] at e
    exact ⟨e⟩
  have hshiftY : ∀ (a b : ℤ),
      Nonempty (CechH q' (bihomSliceModule I_bihom hI k_seg a b) ≃ₗ[ℂ]
        CechH q' (bihomSliceModule I_bihom hI k_seg a (b + 1))) := by
    intro a b
    have hbij := bihomMulF_cechHMap_bijective k_seg 0 1 I_bihom hI L_Y hLY_bihom hLY_nzd hLY_top
      a (b + 1) q'
    have heq1 : a - ((0 : ℕ) : ℤ) = a := by omega
    have heq2 : b + 1 - ((1 : ℕ) : ℤ) = b := by omega
    let e := LinearEquiv.ofBijective _ hbij
    rw [heq1, heq2] at e
    exact ⟨e⟩
  have hshiftX_nat : ∀ (t : ℕ) (a b : ℤ),
      Nonempty (CechH q' (bihomSliceModule I_bihom hI k_seg a b) ≃ₗ[ℂ]
        CechH q' (bihomSliceModule I_bihom hI k_seg (a + (t : ℤ)) b)) := by
    intro t
    induction t with
    | zero =>
      intro a b
      rw [Nat.cast_zero, add_zero]
      exact ⟨LinearEquiv.refl ℂ _⟩
    | succ t ih =>
      intro a b
      rcases ih a b with ⟨e1⟩
      rcases hshiftX (a + (t : ℤ)) b with ⟨e2⟩
      have harg : a + (t : ℤ) + 1 = a + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [harg] at e2
      exact ⟨e1.trans e2⟩
  have hshiftY_nat : ∀ (t : ℕ) (a b : ℤ),
      Nonempty (CechH q' (bihomSliceModule I_bihom hI k_seg a b) ≃ₗ[ℂ]
        CechH q' (bihomSliceModule I_bihom hI k_seg a (b + (t : ℤ)))) := by
    intro t
    induction t with
    | zero =>
      intro a b
      rw [Nat.cast_zero, add_zero]
      exact ⟨LinearEquiv.refl ℂ _⟩
    | succ t ih =>
      intro a b
      rcases ih a b with ⟨e1⟩
      rcases hshiftY a (b + (t : ℤ)) with ⟨e2⟩
      have harg : b + (t : ℤ) + 1 = b + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [harg] at e2
      exact ⟨e1.trans e2⟩
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule I_bihom hI k_seg p q).carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI p q
  rcases CechSerre.serre_vanishing (bihomSliceModule I_bihom hI k_seg p q) with ⟨m₀, hm₀⟩
  let m : ℕ := m₀.toNat
  have hmZ : m₀ ≤ (m : ℤ) := by omega
  have hsub_tw : Subsingleton (CechH q' ((bihomSliceModule I_bihom hI k_seg p q).twist (m : ℤ))) :=
    hm₀ (m : ℤ) hmZ q' hq'
  rcases hshiftX_nat (m * k_seg) p q with ⟨eX⟩
  rcases hshiftY_nat m (p + ((m * k_seg : ℕ) : ℤ)) q with ⟨eY⟩
  have hcast : ((m * k_seg : ℕ) : ℤ) = (m : ℤ) * (k_seg : ℤ) := by push_cast; ring
  rw [hcast] at eX eY
  let e_all := (eX.trans eY).trans (bihomSliceModule_twist_cechHEquiv k_seg I_bihom hI p q (m : ℤ) q')
  exact e_all.toEquiv.subsingleton

/-- `dim_zero_vanishing` for `bihomDivisorVariety`. -/
theorem bihomDivisorVariety_dim_zero_vanishing {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ) :
    HasHigherVanishing (bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r) := by
  refine ⟨0, fun n _ q hq => ?_⟩
  have hsub := bihom_dim_zero_slice_vanishing hk_seg I_bihom hI hSat hProper hdim0
    (n * (1 - (k₀_gen : ℤ))) n q hq
  exact (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r n q).toEquiv.subsingleton

/-- `dim_zero_bpf` for `bihomDivisorVariety`: on a 0-dimensional saturated `I_bihom`, `D = A - E`
is base-point-free at `k = 1`. -/
theorem bihomDivisorVariety_dim_zero_bpf {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ) :
    IsBasePointFree (bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r) 1 := by
  rcases dim_zero_exists_nzd_sat_top hk_seg I_bihom hI hSat hProper hdim0 with
    ⟨L_X, L_Y, hLX_bihom, hLY_bihom, hLX_nzd, hLY_nzd, hLX_top, hLY_top⟩
  have hne_of_sat_top : ∀ (F : BihomRing N M_gen),
      bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) = ⊤ →
      ∀ xy : BihomPoint I_bihom, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F ≠ 0 := by
    intro F htop xy hF0
    have h1 : (1 : BihomRing N M_gen) ∈ bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) := by
      rw [htop]; trivial
    rcases h1 with ⟨t, ht⟩
    rcases bihomPoint_exists_segre_ne_zero k_seg xy with ⟨ν, hν⟩
    have hmem := ht ν
    rw [mul_one] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨G₁, hG₁, G₂, hG₂, hsum⟩
    rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
    have hev := congrArg (MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2)) hsum
    rw [map_add, map_mul, xy.2.2.2 G₁ hG₁, hF0, zero_mul, add_zero, map_pow] at hev
    exact pow_ne_zero t hν hev.symm
  have hXY_bihom : IsBihomogeneous (L_X * L_Y) 1 1 := by
    simpa using hLX_bihom.mul hLY_bihom
  let mXY : (bihomSliceModule I_bihom hI k_seg 1 1).carrier :=
    ⟨Ideal.Quotient.mk I_bihom (L_X * L_Y), fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hXY_bihom] at hne
      split_ifs at hne with heq
      · exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
      · exact absurd (map_zero _) hne⟩
  have hmXY_piece : mXY ∈ (bihomSliceModule I_bihom hI k_seg 1 1).piece 0 := by
    change Ideal.Quotient.mk I_bihom (L_X * L_Y) ∈ bihomQuotPiece I_bihom hI (1 + 0 * (k_seg : ℤ)) (1 + 0)
    simpa using mk_mem_bihomQuotPiece (I := I_bihom) (hI := hI) hXY_bihom
  let c₁₁ : CechH 0 (bihomSliceModule I_bihom hI k_seg 1 1) :=
    ⟨fun σ => ⟨LocalizedModule.mk mXY (simplexPow ℂ σ 0), ⟨0, mXY, by simpa using hmXY_piece, rfl⟩⟩, by
      funext τ
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) •
        LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg 1 1) τ j
          ⟨LocalizedModule.mk mXY (simplexPow ℂ (face τ j) 0), ⟨0, mXY, by simpa using hmXY_piece, rfl⟩⟩) = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
      have hres_eq :
          LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg 1 1) τ 0
            ⟨LocalizedModule.mk mXY (simplexPow ℂ (face τ 0) 0),
              ⟨0, mXY, by simpa using hmXY_piece, rfl⟩⟩ =
          LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg 1 1) τ 1
            ⟨LocalizedModule.mk mXY (simplexPow ℂ (face τ 1) 0),
              ⟨0, mXY, by simpa using hmXY_piece, rfl⟩⟩ := by
        apply LocDegZero.ext
        change LocDegZero.resLoc _ τ 0 (LocalizedModule.mk mXY (simplexPow ℂ (face τ 0) 0)) =
          LocDegZero.resLoc _ τ 1 (LocalizedModule.mk mXY (simplexPow ℂ (face τ 1) 0))
        rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk]
        simp
      rw [hres_eq, add_neg_cancel]⟩
  have hpull : ∀ t : ℕ, ∃ c : CechH 0 (bihomSliceModule I_bihom hI k_seg (1 - (t : ℤ)) 1),
      ∀ xy : BihomPoint I_bihom,
        (MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_X) ^ t *
          bihomCechH0Eval I_bihom hI k_seg (1 - (t : ℤ)) 1 c xy =
        bihomCechH0Eval I_bihom hI k_seg 1 1 c₁₁ xy := by
    intro t
    induction t with
    | zero =>
      refine ⟨c₁₁, fun xy => by simp⟩
    | succ t ih =>
      rcases ih with ⟨c_prev, hc_prev⟩
      have hbij := bihomMulF_cechHMap_bijective k_seg 1 0 I_bihom hI L_X hLX_bihom hLX_nzd hLX_top
        (1 - (t : ℤ)) 1 0
      rcases hbij.2 c_prev with ⟨c_new, hc_new⟩
      have harg1 : (1 - (t : ℤ)) - ((1 : ℕ) : ℤ) = 1 - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      have harg2 : (1 : ℤ) - ((0 : ℕ) : ℤ) = 1 := by omega
      have hcast : ∀ (p' q' : ℤ) (hp : p' = 1 - ((t + 1 : ℕ) : ℤ)) (hq : q' = 1)
          (c : CechH 0 (bihomSliceModule I_bihom hI k_seg p' q')),
          (∀ xy, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_X *
              bihomCechH0Eval I_bihom hI k_seg p' q' c xy =
            bihomCechH0Eval I_bihom hI k_seg (1 - (t : ℤ)) 1 c_prev xy) →
          ∃ c' : CechH 0 (bihomSliceModule I_bihom hI k_seg (1 - ((t + 1 : ℕ) : ℤ)) 1),
            ∀ xy, (MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_X) ^ (t + 1) *
                bihomCechH0Eval I_bihom hI k_seg (1 - ((t + 1 : ℕ) : ℤ)) 1 c' xy =
              bihomCechH0Eval I_bihom hI k_seg 1 1 c₁₁ xy := by
        rintro _ _ rfl rfl c hc
        refine ⟨c, fun xy => ?_⟩
        rw [pow_succ, mul_assoc, hc xy, hc_prev xy]
      exact hcast _ _ harg1 harg2 c_new (fun xy => by
        rw [← bihomCechH0Eval_bihomMulF I_bihom hI k_seg 1 0 L_X hLX_bihom (1 - (t : ℤ)) 1 c_new xy,
          hc_new])
  rcases hpull k₀_gen with ⟨c_target, hc_target⟩
  intro xy
  have hev_c₁₁ : bihomCechH0Eval I_bihom hI k_seg 1 1 c₁₁ xy =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) (L_X * L_Y) := by
    let h := bihomPoint_exists_segre_ne_zero k_seg xy
    change bihomLocEvalAt hI k_seg 1 1 xy h.choose h.choose_spec (c₁₁.1 (vertexSimplex h.choose)) = _
    rw [bihomLocEvalAt_mk hI k_seg 1 1 xy h.choose h.choose_spec _ 0 mXY (L_X * L_Y) rfl rfl]
    simp
  have htarget_ne : bihomCechH0Eval I_bihom hI k_seg (1 - (k₀_gen : ℤ)) 1 c_target xy ≠ 0 := by
    intro h0
    have hprod := hc_target xy
    rw [h0, mul_zero, hev_c₁₁, map_mul] at hprod
    exact mul_ne_zero (hne_of_sat_top L_X hLX_top xy) (hne_of_sat_top L_Y hLY_top xy) hprod.symm
  have h1 : (1 : ℤ) * (1 - (k₀_gen : ℤ)) = 1 - (k₀_gen : ℤ) := one_mul _
  have hcast_ev : ∀ (p' : ℤ) (hp : p' = (1 : ℤ) * (1 - (k₀_gen : ℤ)))
      (c : CechH 0 (bihomSliceModule I_bihom hI k_seg p' 1)),
      bihomCechH0Eval I_bihom hI k_seg p' 1 c xy ≠ 0 →
      ∃ c' : CechH 0 (bihomSliceModule I_bihom hI k_seg ((1 : ℤ) * (1 - (k₀_gen : ℤ))) 1),
        bihomCechH0Eval I_bihom hI k_seg ((1 : ℤ) * (1 - (k₀_gen : ℤ))) 1 c' xy ≠ 0 := by
    rintro _ rfl c hc; exact ⟨c, hc⟩
  rcases hcast_ev (1 - (k₀_gen : ℤ)) h1.symm c_target htarget_ne with ⟨c_adj, hc_adj⟩
  refine ⟨(bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r 1 0).symm c_adj, ?_⟩
  have hcancel :=
    (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r 1 0).apply_symm_apply c_adj
  intro h0
  exact hc_adj ((congrArg (fun u => bihomCechH0Eval I_bihom hI k_seg ((1 : ℤ) * (1 - (k₀_gen : ℤ))) 1 u xy)
    hcancel).symm.trans h0)

/-- `bpf_mul` for `bihomDivisorVariety`: base-point-freeness is preserved under positive tensor
powers `k D ↦ (l * k) D`. -/
theorem bihomDivisorVariety_bpf_mul {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (d : ℕ) (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ)
    {k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l)
    (hbpf : IsBasePointFree (bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r) (k : ℤ)) :
    IsBasePointFree (bihomDivisorVariety hk_seg k₀_gen I_bihom hI d r) ((l * k : ℕ) : ℤ) := by
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ xy : BihomPoint I_bihom,
      ∃ c : CechH 0 (bihomSliceModule I_bihom hI k_seg (((n * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * k : ℕ) : ℤ)),
        bihomCechH0Eval I_bihom hI k_seg (((n * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * k : ℕ) : ℤ) c xy ≠ 0 := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ xy
      cases n with
      | zero =>
        rcases hbpf xy with ⟨t, ht⟩
        have h1k : ((1 * k : ℕ) : ℤ) = (k : ℤ) := by simp
        have hcast0 : ∀ (q' : ℤ) (hq : q' = ((1 * k : ℕ) : ℤ))
            (c : CechH 0 (bihomSliceModule I_bihom hI k_seg (q' * (1 - (k₀_gen : ℤ))) q')),
            bihomCechH0Eval I_bihom hI k_seg (q' * (1 - (k₀_gen : ℤ))) q' c xy ≠ 0 →
            ∃ c' : CechH 0 (bihomSliceModule I_bihom hI k_seg (((1 * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((1 * k : ℕ) : ℤ)),
              bihomCechH0Eval I_bihom hI k_seg (((1 * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((1 * k : ℕ) : ℤ) c' xy ≠ 0 := by
          rintro _ rfl c hc; exact ⟨c, hc⟩
        exact hcast0 (k : ℤ) h1k.symm
          ((bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r (k : ℤ) 0) t) ht
      | succ n' =>
        rcases ih (Nat.succ_pos n') xy with ⟨c₁, hc₁⟩
        rcases hbpf xy with ⟨t₂, ht₂⟩
        let c₂ : CechH 0 (bihomSliceModule I_bihom hI k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)) :=
          (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r (k : ℤ) 0) t₂
        have hc₂ : bihomCechH0Eval I_bihom hI k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c₂ xy ≠ 0 := ht₂
        let cmul := bihomCechH0Mul hI k_seg
          ((((n' + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n' + 1) * k : ℕ) : ℤ)
          ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c₁ c₂
        have hp_eq : (((n' + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)) + (k : ℤ) * (1 - (k₀_gen : ℤ)) =
            ((((n' + 1 + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) := by push_cast; ring
        have hq_eq : (((n' + 1) * k : ℕ) : ℤ) + (k : ℤ) = (((n' + 1 + 1) * k : ℕ) : ℤ) := by
          push_cast; ring
        have hcast : ∀ (p' q' : ℤ)
            (hp : p' = (((n' + 1 + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)))
            (hq : q' = (((n' + 1 + 1) * k : ℕ) : ℤ))
            (c : CechH 0 (bihomSliceModule I_bihom hI k_seg p' q')),
            bihomCechH0Eval I_bihom hI k_seg p' q' c xy ≠ 0 →
            ∃ c' : CechH 0 (bihomSliceModule I_bihom hI k_seg
              ((((n' + 1 + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n' + 1 + 1) * k : ℕ) : ℤ)),
              bihomCechH0Eval I_bihom hI k_seg
                ((((n' + 1 + 1) * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n' + 1 + 1) * k : ℕ) : ℤ) c' xy ≠ 0 := by
          rintro _ _ rfl rfl c hc; exact ⟨c, hc⟩
        apply hcast _ _ hp_eq hq_eq cmul
        dsimp only [cmul]
        rw [bihomCechH0Eval_mul]
        exact mul_ne_zero hc₁ hc₂
  intro xy
  rcases hpow l hl xy with ⟨c, hc⟩
  refine ⟨(bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r ((l * k : ℕ) : ℤ) 0).symm c, ?_⟩
  have hcancel :=
    (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI d r ((l * k : ℕ) : ℤ) 0).apply_symm_apply c
  intro h0
  exact hc ((congrArg (fun u => bihomCechH0Eval I_bihom hI k_seg
    (((l * k : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((l * k : ℕ) : ℤ) u xy) hcancel).symm.trans h0)

end DimZeroAndBpf

/-! ### Section 3: Bivariate Snapper–Kleiman Positivity for `D = A - E` -/

section BivariateSnapperKleimanForAE

variable {N M_gen : ℕ}

/-- Geometric divisor class `A = O(1, 0)` in `Div2 = ℝ × ℝ` (bidegree `(1, 0)`). -/
def A_geom : Div2 := A_div2

/-- Geometric exceptional divisor class `E = k₀_gen • O(1, 0) - O(0, 1)` in `Div2 = ℝ × ℝ`,
so that `A_geom - E_geom k₀_gen = (1 - k₀_gen, -1)` represents `O(1 - k₀_gen, 1) = O_{Bl}(A - E)`
and `(k_seg + k₀_gen) • A_geom - E_geom k₀_gen = (k_seg, -1)` represents `O(k_seg, 1) = O_{ℙ^{N'}}(1)`. -/
def E_geom (k₀_gen : ℕ) : Div2 := ((k₀_gen : ℝ), 1)

lemma A_geom_sub_E_geom (k₀_gen : ℕ) :
    A_geom - E_geom k₀_gen = (1 - (k₀_gen : ℝ), (-1 : ℝ)) := by
  ext <;> simp [A_geom, E_geom, A_div2]

lemma ample_geom_eq_segre (k_seg k₀_gen : ℕ) :
    ((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen =
      (k_seg : ℝ) • A_div2 - E_div2 := by
  ext
  · simp only [A_geom, E_geom, A_div2, E_div2, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
      mul_one, sub_zero]
    push_cast; ring
  · simp [A_geom, E_geom, A_div2, E_div2]

/-- **Unconditional Vanishing of `(d + 1)`-st Forward Difference (`bihomDivisor_eulerChar_diff_vanish`):**
For every bihomogeneous ideal `I_bihom` with `d = projDim (comap (weightedSegreEmb N M_gen k_seg) I_bihom)`,
the `(d + 1)`-st forward difference of `m ↦ bihomEulerChar hk_seg I_bihom hI (m * (1 - k₀_gen)) m`
vanishes identically on `ℤ`. -/
theorem bihomDivisor_eulerChar_diff_vanish {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) :
    let d := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)
    ∀ n : ℤ, fwdDiffIter (d + 1)
      (fun m => bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m) n = 0 := by
  intro d n
  rcases exists_bivariate_poly_of_diff_vanish d
    (fun a b => bihomEulerChar hk_seg I_bihom hI a (-b))
    (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hI i j hij a b) with
    ⟨Q, hQ_deg, hQ_eval⟩
  let P := linePoly (1 - (k₀_gen : ℚ)) (-1) Q
  have hP_deg : P.natDegree ≤ d := linePoly_natDegree_le d _ _ Q hQ_deg
  have hP_eval : ∀ m : ℤ,
      (bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m : ℚ) = P.eval (m : ℚ) := by
    intro m
    have h1 := hQ_eval (m * (1 - (k₀_gen : ℤ))) (-m)
    rw [neg_neg] at h1
    rw [h1, linePoly_eval]
    refine congrArg (fun v => MvPolynomial.eval v Q) ?_
    ext idx; fin_cases idx
    · simp; ring
    · simp
  exact (fwdDiffIter_of_poly d _ P hP_deg hP_eval).1 n

/-- **Bivariate Snapper–Kleiman Positivity for `D = A - E` (`bihomDivisor_eulerChar_diff_pos`):**
Combines `SnapperKleimanBlowup.bivariate_snapper_kleiman_poly` and
`NefAmpleCore.blowup_divisor_top_intersection_pos` (with `k₀ = k_seg + k₀_gen > 1`). -/
theorem bihomDivisor_eulerChar_diff_pos {k_seg k₀_gen : ℕ} {σ : ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim_pos : 1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
    (hnef : ∀ Q : MvPolynomial (Fin 2) ℚ,
      (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
      ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom),
        0 ≤ snapperKleimanForm
          (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
          (snapperKleimanCoeffs
            (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
          (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r
            (A_geom - (1 + σ) • E_geom k₀_gen)
            (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) :
    let d := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d ∧
      (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
      0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (A_geom - E_geom k₀_gen)) ∧
      0 < fwdDiffIter d
        (fun m => bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m) 0 := by
  intro d
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
  have hno_irrel : irrelQuotIdeal I_proj ∉
      associatedPrimes (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj) := by
    have hsat_eq : I_proj = satIdeal I_proj := by
      rw [← comap_bihomSatIdeal_eq_satIdeal, hSat]
    rw [hsat_eq]
    exact satIdeal_no_irrel_associatedPrimes _
  rcases bivariate_snapper_kleiman_poly I_proj
    (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg) hProper hno_irrel k_seg
    (fun a b => bihomEulerChar hk_seg I_bihom hI a (-b))
    (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hI i j hij a b)
    (fun m' => by
      rw [neg_neg, mul_comm (k_seg : ℤ) m']
      exact bihomEulerChar_segre_eq hk_seg I_bihom hI d m') with
    ⟨Q, hQ_deg, hQ_eval, hQ_ample⟩
  have hk₀_gt1 : (1 : ℝ) < ((k_seg + k₀_gen : ℕ) : ℝ) := by
    have : 1 < k_seg + k₀_gen := by omega
    exact_mod_cast this
  have hample_geom :
      0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (constArg d (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
    rw [ample_geom_eq_segre]
    exact hQ_ample
  have htop_pos :
      0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (constArg d (A_geom - E_geom k₀_gen)) :=
    (blowup_divisor_top_intersection_pos hdim_pos
      (snapperKleimanForm d (snapperKleimanCoeffs d Q))
      (snapperKleimanForm_isSymm d _)
      hk₀_gt1 hσ A_geom (E_geom k₀_gen) (hnef Q hQ_eval) hample_geom).2
  let P := linePoly (1 - (k₀_gen : ℚ)) (-1) Q
  have hP_deg : P.natDegree ≤ d := linePoly_natDegree_le d _ _ Q hQ_deg
  have hP_eval : ∀ m : ℤ,
      (bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m : ℚ) = P.eval (m : ℚ) := by
    intro m
    have h1 := hQ_eval (m * (1 - (k₀_gen : ℤ))) (-m)
    rw [neg_neg] at h1
    rw [h1, linePoly_eval]
    refine congrArg (fun v => MvPolynomial.eval v Q) ?_
    ext idx; fin_cases idx
    · simp; ring
    · simp
  have hdiff_eq := (fwdDiffIter_of_poly d _ P hP_deg hP_eval).2
  have htop_eq :
      (((fwdDiffIter d (fun m => bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m) 0 : ℤ) : ℚ) : ℝ) =
        snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (A_geom - E_geom k₀_gen)) := by
    rw [hdiff_eq, A_geom_sub_E_geom]
    have hcast : ((1 - (k₀_gen : ℚ) : ℚ) : ℝ) = 1 - (k₀_gen : ℝ) := by push_cast; ring
    have hcast2 : ((-1 : ℚ) : ℝ) = (-1 : ℝ) := by norm_num
    rw [← hcast, ← hcast2]
    exact linePoly_top_coeff_eq_snapperKleiman d (1 - (k₀_gen : ℚ)) (-1) Q
  have hdiff_pos : 0 < fwdDiffIter d
      (fun m => bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m) 0 := by
    have hR : (0 : ℝ) <
        (((fwdDiffIter d (fun m => bihomEulerChar hk_seg I_bihom hI (m * (1 - (k₀_gen : ℤ))) m) 0 : ℤ) : ℚ) : ℝ) :=
      htop_eq ▸ htop_pos
    exact_mod_cast hR
  exact ⟨Q, hQ_deg, hQ_eval, htop_pos, hdiff_pos⟩

/-- Direct connection to `CurveBaseBlowup.blowup_discharge_hSK` at `k_seg = 1` on `MemBlowupBihom gens 1`. -/
theorem bihomDivisor_eulerChar_diff_pos_of_blowup_discharge_hSK {k₀_gen : ℕ} {σ : ℚ}
    (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens 1 I_bihom)
    (hdim_pos : 1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
    (hnef : ∀ Q : MvPolynomial (Fin 2) ℚ,
      (∀ a b : ℤ, (bihomEulerChar (le_refl 1) I_bihom hMem.1 a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
      ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom),
        0 ≤ snapperKleimanForm
          (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom))
          (snapperKleimanCoeffs
            (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) Q)
          (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)) r
            (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
            (((1 + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) :
    let d := projDim (Ideal.comap (weightedSegreEmb N M_gen 1).toRingHom I_bihom)
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d ∧
      (∀ a b : ℤ, (bihomEulerChar (le_refl 1) I_bihom hMem.1 a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
      0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (A_geom - E_geom k₀_gen)) ∧
      0 < fwdDiffIter d
        (fun m => bihomEulerChar (le_refl 1) I_bihom hMem.1 (m * (1 - (k₀_gen : ℤ))) m) 0 := by
  have _ := blowup_discharge_hSK hσ gens I_bihom hMem hdim_pos
  exact bihomDivisor_eulerChar_diff_pos (le_refl 1) hk₀_gen (by exact_mod_cast hσ)
    I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim_pos hnef

end BivariateSnapperKleimanForAE

/-! ### Section 4: Bihomogeneous Inductive Padding & Exact-Sequence Lifting -/

section BihomPaddingAndSES

variable {N M_gen : ℕ}

/-- Total cohomology dimension `∑_q finrank_ℂ CechH q (bihomSliceModule I hI k_seg (k*(1-k₀_gen)) k)`. -/
def bihomCohomSum {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) (k : ℤ) : ℕ :=
  letI := bihomSliceModule_finite hk_seg I_bihom hI (k * (1 - (k₀_gen : ℤ))) k
  ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1),
    Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k))

/-- Monotone symmetric window bound `∑_{u ∈ [-K, K]} bihomCohomSum I hI u`. -/
def bihomCohomBound {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) (K_rad : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), bihomCohomSum hk_seg k₀_gen I_bihom hI u

lemma bihomCohomBound_mono {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    {a b : ℕ} (hab : a ≤ b) :
    bihomCohomBound hk_seg k₀_gen I_bihom hI a ≤ bihomCohomBound hk_seg k₀_gen I_bihom hI b := by
  unfold bihomCohomBound
  apply Finset.sum_le_sum_of_subset
  intro u hu
  rw [Finset.mem_Icc] at hu ⊢
  omega

lemma bihomCohomSum_le_bound {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    {u : ℤ} {K_rad : ℕ} (hlo : -(K_rad : ℤ) ≤ u) (hhi : u ≤ (K_rad : ℤ)) :
    bihomCohomSum hk_seg k₀_gen I_bihom hI u ≤ bihomCohomBound hk_seg k₀_gen I_bihom hI K_rad :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-- Subadditivity of `bihomCohomSum` across any short exact sequence of `bihomSliceModule`s. -/
lemma bihomCohomSum_le_of_graded_ses {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen m : ℕ)
    (I_bihom J_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (hJ : IsBihomogeneousIdeal J_bihom) (k : ℤ)
    (f : GradedSHom
      (bihomSliceModule I_bihom hI k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
      (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k))
    (g : GradedSHom
      (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k)
      (bihomSliceModule J_bihom hJ k_seg (k * (1 - (k₀_gen : ℤ))) k))
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ x, g x = 0 ↔ ∃ y, f y = x) :
    bihomCohomSum hk_seg k₀_gen J_bihom hJ k ≤
      bihomCohomSum hk_seg k₀_gen I_bihom hI k +
        bihomCohomSum hk_seg k₀_gen I_bihom hI (k - (m : ℤ)) := by
  let M' := bihomSliceModule I_bihom hI k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ))
  let M := bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k
  let M'' := bihomSliceModule J_bihom hJ k_seg (k * (1 - (k₀_gen : ℤ))) k
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M'.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M''.carrier :=
    bihomSliceModule_finite hk_seg J_bihom hJ _ _
  unfold bihomCohomSum
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1),
      Module.finrank ℂ (CechH (q : ℕ) M'') ≤
        Module.finrank ℂ (CechH (q : ℕ) M) +
        (if h : (q : ℕ) + 1 < weightedSegreDim N M_gen k_seg + 1 then
          Module.finrank ℂ (CechH ((q : ℕ) + 1) M')
        else 0) := by
    intro q
    have h1 : Module.finrank ℂ (CechH (q : ℕ) M'') ≤
        Module.finrank ℂ (CechH (q : ℕ) M) + Module.finrank ℂ (CechH ((q : ℕ) + 1) M') :=
      cechH_finrank_le_of_ses f g hf hg hexact (q : ℕ)
    split_ifs with hlt
    · exact h1
    · have hsub : Subsingleton (CechH ((q : ℕ) + 1) M') :=
        cechH_subsingleton_of_gt M' (by omega)
      have h0 : Module.finrank ℂ (CechH ((q : ℕ) + 1) M') = 0 := Module.finrank_zero_of_subsingleton
      omega
  calc ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1), Module.finrank ℂ (CechH (q : ℕ) M'')
      ≤ ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1),
          (Module.finrank ℂ (CechH (q : ℕ) M) +
            (if h : (q : ℕ) + 1 < weightedSegreDim N M_gen k_seg + 1 then
              Module.finrank ℂ (CechH ((q : ℕ) + 1) M')
            else 0)) := Finset.sum_le_sum fun q _ => hterm q
    _ = ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1), Module.finrank ℂ (CechH (q : ℕ) M) +
        ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1),
          (if h : (q : ℕ) + 1 < weightedSegreDim N M_gen k_seg + 1 then
            Module.finrank ℂ (CechH ((q : ℕ) + 1) M')
          else 0) := Finset.sum_add_distrib
    _ ≤ ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1), Module.finrank ℂ (CechH (q : ℕ) M) +
        ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1), Module.finrank ℂ (CechH (q : ℕ) M') := by
        apply Nat.add_le_add_left
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last (weightedSegreDim N M_gen k_seg) :
            Fin (weightedSegreDim N M_gen k_seg + 1)) : ℕ) + 1 < weightedSegreDim N M_gen k_seg + 1 := by
          simp
        simp only [hlast, ↓reduceDIte, add_zero]
        have hcast : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
            (if h : ((j.castSucc : Fin (weightedSegreDim N M_gen k_seg + 1)) : ℕ) + 1 <
                weightedSegreDim N M_gen k_seg + 1 then
              Module.finrank ℂ (CechH (((j.castSucc : Fin (weightedSegreDim N M_gen k_seg + 1)) : ℕ) + 1) M')
            else 0) = Module.finrank ℂ (CechH (j.succ : ℕ) M') := fun j => by simp
        simp_rw [hcast]
        rw [Fin.sum_univ_succ]
        omega
    _ = ∑ q : Fin (weightedSegreDim N M_gen k_seg + 1),
          (Module.finrank ℂ (CechH (q : ℕ) M) + Module.finrank ℂ (CechH (q : ℕ) M')) :=
        Finset.sum_add_distrib.symm

lemma bihomCohomBound_le_of_graded_ses {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen m : ℕ)
    (I_bihom J_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (hJ : IsBihomogeneousIdeal J_bihom)
    (f : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hI k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
      (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k))
    (g : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k)
      (bihomSliceModule J_bihom hJ k_seg (k * (1 - (k₀_gen : ℤ))) k))
    (hf : ∀ k, Function.Injective (f k))
    (hg : ∀ k, Function.Surjective (g k))
    (hexact : ∀ k x, g k x = 0 ↔ ∃ y, f k y = x)
    {K_rad : ℕ} (hmK : m ≤ K_rad) :
    bihomCohomBound hk_seg k₀_gen J_bihom hJ K_rad ≤
      2 * bihomCohomBound hk_seg k₀_gen I_bihom hI (2 * K_rad) := by
  unfold bihomCohomBound
  calc ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), bihomCohomSum hk_seg k₀_gen J_bihom hJ u
      ≤ ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ),
          (bihomCohomSum hk_seg k₀_gen I_bihom hI u +
            bihomCohomSum hk_seg k₀_gen I_bihom hI (u - (m : ℤ))) :=
        Finset.sum_le_sum fun u _ =>
          bihomCohomSum_le_of_graded_ses hk_seg k₀_gen m I_bihom J_bihom hI hJ u
            (f u) (g u) (hf u) (hg u) (hexact u)
    _ = (∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), bihomCohomSum hk_seg k₀_gen I_bihom hI u) +
        (∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ),
          bihomCohomSum hk_seg k₀_gen I_bihom hI (u - (m : ℤ))) :=
        Finset.sum_add_distrib
    _ ≤ (∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ),
          bihomCohomSum hk_seg k₀_gen I_bihom hI u) +
        (∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ),
          bihomCohomSum hk_seg k₀_gen I_bihom hI u) := by
        apply Nat.add_le_add
        · apply Finset.sum_le_sum_of_subset
          intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
        · have hshift :
              ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ),
                bihomCohomSum hk_seg k₀_gen I_bihom hI (u - (m : ℤ)) =
              ∑ v ∈ (Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ)).image (fun u => u - (m : ℤ)),
                bihomCohomSum hk_seg k₀_gen I_bihom hI v := by
            rw [Finset.sum_image]
            intro a _ b _ h; exact sub_left_inj.mp h
          rw [hshift]
          apply Finset.sum_le_sum_of_subset
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          rw [Finset.mem_Icc] at hu ⊢; omega
    _ = 2 * ∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ),
          bihomCohomSum hk_seg k₀_gen I_bihom hI u := by omega

/-- Inductive padding validity predicate `BihomValidPad` for `bihomDivisorVariety`. -/
def BihomValidPad {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ) :
    ∀ (_d : ℕ) (I_bihom : Ideal (BihomRing N M_gen)) (_hI : IsBihomogeneousIdeal I_bihom),
    (ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ) → Prop
  | 0, _, _, _ => True
  | d + 1, I_bihom, hI, r =>
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (J_bihom : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J_bihom)
      (f : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hI k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
        (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k))
      (g : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hI k_seg (k * (1 - (k₀_gen : ℤ))) k)
        (bihomSliceModule J_bihom hJ k_seg (k * (1 - (k₀_gen : ℤ))) k)),
      (∀ k, Function.Injective (f k)) →
      (∀ k, Function.Surjective (g k)) →
      (∀ k x, g k x = 0 ↔ ∃ y, f k y = x) →
      ∃ r' : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ,
        BihomValidPad hk_seg k₀_gen d J_bihom hJ r' ∧
        ∀ (n : ℕ) (j : Fin (weightedSegreDim N M_gen k_seg)),
          r ((n * m : ℕ) : ℤ) j +
            Module.finrank ℂ (LinearMap.ker (cechHMap (f (((n + 1) * m : ℕ) : ℤ)) j.succ)) +
            r' (((n + 1) * m : ℕ) : ℤ) j =
          r (((n + 1) * m : ℕ) : ℤ) j

/-- Growth criterion for `BihomValidPad` (reusing `padStep`, `interpSeq`, `iter_step_ge` from
`ConcreteNakaiSystem`). -/
theorem bihomValidPad_of_growth {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ) :
    ∀ (d : ℕ) (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
      (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ),
      (∀ j : Fin (weightedSegreDim N M_gen k_seg), r 0 j = 0) →
      (∀ (k : ℕ) (j : Fin (weightedSegreDim N M_gen k_seg)),
        (d + 2) * r (k : ℤ) j + padStep d (bihomCohomBound hk_seg k₀_gen I_bihom hI) (k + 1) ≤
          r ((k + 1 : ℕ) : ℤ) j) →
      BihomValidPad hk_seg k₀_gen d I_bihom hI r := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _; trivial
  | succ d ih =>
    intro I_bihom hI r hr0 hgrow m hm J_bihom hJ f g hf hg hexact
    let err : ℕ → Fin (weightedSegreDim N M_gen k_seg) → ℕ := fun n j =>
      Module.finrank ℂ (LinearMap.ker (cechHMap (f (((n + 1) * m : ℕ) : ℤ)) j.succ))
    have herr_le : ∀ (n : ℕ) (j : Fin (weightedSegreDim N M_gen k_seg)),
        err n j ≤ bihomCohomBound hk_seg k₀_gen I_bihom hI ((n + 1) * m) := by
      intro n j
      have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
          (bihomSliceModule I_bihom hI k_seg
            (((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) * (1 - (k₀_gen : ℤ)))
            ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ))).carrier :=
        bihomSliceModule_finite hk_seg I_bihom hI _ _
      have h1 : err n j ≤
          Module.finrank ℂ (CechH (j.succ : ℕ)
            (bihomSliceModule I_bihom hI k_seg
              (((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) * (1 - (k₀_gen : ℤ)))
              ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)))) :=
        Submodule.finrank_le _
      have hsub : ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) = ((n * m : ℕ) : ℤ) := by push_cast; ring
      rw [hsub] at h1
      have h2 : Module.finrank ℂ (CechH (j.succ : ℕ)
            (bihomSliceModule I_bihom hI k_seg
              (((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * m : ℕ) : ℤ))) ≤
          bihomCohomSum hk_seg k₀_gen I_bihom hI ((n * m : ℕ) : ℤ) :=
        Finset.single_le_sum
          (f := fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
            Module.finrank ℂ (CechH (q : ℕ)
              (bihomSliceModule I_bihom hI k_seg
                (((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * m : ℕ) : ℤ))))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)
      have h3 : bihomCohomSum hk_seg k₀_gen I_bihom hI ((n * m : ℕ) : ℤ) ≤
          bihomCohomBound hk_seg k₀_gen I_bihom hI ((n + 1) * m) := by
        apply bihomCohomSum_le_bound hk_seg k₀_gen I_bihom hI
        · omega
        · have : n * m ≤ (n + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ n)
          omega
      omega
    let rMult : ℕ → Fin (weightedSegreDim N M_gen k_seg) → ℕ := fun q j =>
      match q with
      | 0 => 0
      | q' + 1 => r (((q' + 1) * m : ℕ) : ℤ) j - r ((q' * m : ℕ) : ℤ) j - err q' j
    let r' : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ := fun k j =>
      if hk : k ≤ 0 then 0
      else
        let q := (k.toNat - 1) / m
        let rem := (k.toNat - 1) % m + 1
        if rem = m then rMult (q + 1) j
        else interpSeq (d + 2) (rMult q j)
          (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) rem
    have hr'_zero : ∀ j, r' 0 j = 0 := fun j => by simp [r']
    have hr'_mult : ∀ q j, r' ((q * m : ℕ) : ℤ) j = rMult q j := by
      intro q j
      cases q with
      | zero => simp [r', rMult]
      | succ q' =>
        have hpos : 0 < (q' + 1) * m := Nat.mul_pos (Nat.succ_pos q') (by omega)
        have hnotle : ¬ (((q' + 1) * m : ℕ) : ℤ) ≤ 0 := by omega
        have heq_sub : (q' + 1) * m - 1 = (m - 1) + m * q' := by
          have h1 : (q' + 1) * m = m + m * q' := by ring
          omega
        have hdiv : ((q' + 1) * m - 1) / m = q' := by
          rw [heq_sub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : ((q' + 1) * m - 1) % m = m - 1 := by
          rw [heq_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [r', hnotle, ↓reduceDIte, Int.toNat_natCast, hdiv, hmod]
        have hrem : m - 1 + 1 = m := by omega
        simp [hrem]
    have hblock : ∀ q j,
        r ((q * m : ℕ) : ℤ) j + err q j +
          ((d + 2) ^ m * rMult q j +
            (d + 2) ^ m * padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m)) ≤
        r (((q + 1) * m : ℕ) : ℤ) j := by
      intro q j
      have hiter := iter_step_ge (f := fun k => r (k : ℤ) j) (c := d + 3)
        (step := padStep (d + 1) (bihomCohomBound hk_seg k₀_gen I_bihom hI))
        (fun k => hgrow k j) (q * m) m hm
      have hqm : q * m + m = (q + 1) * m := by ring
      rw [hqm] at hiter
      have hrMult_le : rMult q j ≤ r ((q * m : ℕ) : ℤ) j := by
        cases q with
        | zero => simp [rMult]
        | succ q' => simp only [rMult]; omega
      have hpow_gap : (d + 2) ^ m + 1 ≤ (d + 3) ^ m := pow_add_one_le_succ_pow d m hm
      have hstep_J : padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) ≤
          padStep d (fun t => 2 * bihomCohomBound hk_seg k₀_gen I_bihom hI (2 * t)) ((q + 1) * m) := by
        apply padStep_mono_M d
        intro t ht
        have hmt : m ≤ t := le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos q)) ht
        exact bihomCohomBound_le_of_graded_ses hk_seg k₀_gen m I_bihom J_bihom hI hJ f g hf hg hexact hmt
      have hpow_le : (d + 2) ^ m ≤ (d + 2) ^ ((q + 1) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (Nat.succ_pos q))
      have hstep_expand :
          err q j + (d + 2) ^ m * padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) ≤
            padStep (d + 1) (bihomCohomBound hk_seg k₀_gen I_bihom hI) ((q + 1) * m) := by
        simp only [padStep]
        exact Nat.add_le_add (herr_le q j) (Nat.mul_le_mul hpow_le hstep_J)
      have hmul_r : r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * rMult q j ≤
          (d + 3) ^ m * r ((q * m : ℕ) : ℤ) j := by
        calc r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * rMult q j
            ≤ r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * r ((q * m : ℕ) : ℤ) j :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hrMult_le) _
          _ = ((d + 2) ^ m + 1) * r ((q * m : ℕ) : ℤ) j := by ring
          _ ≤ (d + 3) ^ m * r ((q * m : ℕ) : ℤ) j := Nat.mul_le_mul_right _ hpow_gap
      omega
    have hr'_grow : ∀ (k : ℕ) (j : Fin (weightedSegreDim N M_gen k_seg)),
        (d + 2) * r' (k : ℤ) j + padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (k + 1) ≤
          r' ((k + 1 : ℕ) : ℤ) j := by
      intro k j
      set q := k / m
      set rem := k % m + 1
      have hdiv_mod : q * m + (rem - 1) = k := by
        change (k / m) * m + (k % m + 1 - 1) = k
        rw [Nat.add_sub_cancel, mul_comm]
        exact Nat.div_add_mod k m
      have hrem_pos : 1 ≤ rem := by omega
      have hrem_le : rem ≤ m := by
        have := Nat.mod_lt k (by omega : 0 < m)
        omega
      have hk1_eq : q * m + rem = k + 1 := by omega
      have hnotle1 : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hr'_k1 : r' ((k + 1 : ℕ) : ℤ) j =
          if rem = m then rMult (q + 1) j
          else interpSeq (d + 2) (rMult q j)
            (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) rem := by
        simp only [r', hnotle1, ↓reduceDIte, Int.toNat_natCast, Nat.add_sub_cancel]; rfl
      have hr'_k : r' (k : ℤ) j =
          interpSeq (d + 2) (rMult q j)
            (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) (rem - 1) := by
        by_cases hrem1 : rem = 1
        · have hk_eq : k = q * m := by omega
          rw [hk_eq, hr'_mult q j, hrem1]; simp [interpSeq]
        · have hk_pos : 0 < k := by omega
          have hnotle0 : ¬ ((k : ℕ) : ℤ) ≤ 0 := by omega
          have heq_prev : k - 1 = (rem - 2) + m * q := by
            have hcomm : m * q = q * m := mul_comm m q
            omega
          have hq_prev : (k - 1) / m = q := by
            rw [heq_prev, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hrem_prev : (k - 1) % m + 1 = rem - 1 := by
            rw [heq_prev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
          have hne_m : rem - 1 ≠ m := by omega
          simp only [r', hnotle0, ↓reduceDIte, Int.toNat_natCast, hq_prev, hrem_prev, hne_m,
            ↓reduceIte]
      rw [hr'_k, hr'_k1]
      split_ifs with hrem_m
      · have hqmm : q * m + m = (q + 1) * m := by ring
        have hk1_mult : k + 1 = (q + 1) * m := by omega
        have hstep_mono : ∀ t ≤ m,
            padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + t) ≤
              padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) := fun t ht =>
          padStep_mono_k d (fun a b hab => bihomCohomBound_mono hk_seg k₀_gen J_bihom hJ hab) (by omega)
        have hinterp := interpSeq_le (d + 2) (rMult q j)
          (padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m)) (by omega)
          (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) m hstep_mono
        have hrec_m : interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) m =
            (d + 2) * interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) (m - 1) +
              padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) := by
          cases m with
          | zero => omega
          | succ m' => simp only [interpSeq, Nat.add_sub_cancel]; rw [hqmm]
        have hbound_m := hblock q j
        rw [hrem_m, hk1_mult]
        have hrMult_succ : rMult (q + 1) j =
            r (((q + 1) * m : ℕ) : ℤ) j - r ((q * m : ℕ) : ℤ) j - err q j := rfl
        rw [hrMult_succ]
        have hle_pow : ((d + 2) ^ m - 1) * padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) ≤
            (d + 2) ^ m * padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) ((q + 1) * m) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      · have hrec : interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) rem =
            (d + 2) * interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + u)) (rem - 1) +
              padStep d (bihomCohomBound hk_seg k₀_gen J_bihom hJ) (q * m + rem) := by
          obtain ⟨r0, hr0_eq⟩ : ∃ r0, rem = r0 + 1 := ⟨rem - 1, by omega⟩
          rw [hr0_eq]; simp [interpSeq]
        rw [hrec, hk1_eq]
    refine ⟨r', ih J_bihom hJ r' hr'_zero hr'_grow, fun n j => ?_⟩
    rw [hr'_mult (n + 1) j]
    have hblk := hblock n j
    change r ((n * m : ℕ) : ℤ) j + err n j +
      (r (((n + 1) * m : ℕ) : ℤ) j - r ((n * m : ℕ) : ℤ) j - err n j) =
      r (((n + 1) * m : ℕ) : ℤ) j
    omega

/-- Canonical valid padding function for `bihomDivisorVariety`. -/
def bihomDefaultPad {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) (d : ℕ) :
    ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ :=
  fun k _ => if k ≤ 0 then 0 else defaultPadSeq d (bihomCohomBound hk_seg k₀_gen I_bihom hI) k.toNat

theorem bihomDefaultPad_valid {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom) (d : ℕ) :
    BihomValidPad hk_seg k₀_gen d I_bihom hI (bihomDefaultPad hk_seg k₀_gen I_bihom hI d) := by
  apply bihomValidPad_of_growth hk_seg k₀_gen d I_bihom hI _
  · intro j; simp [bihomDefaultPad]
  · intro k j
    have hnotle : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
    simp only [bihomDefaultPad, hnotle, ↓reduceIte, Int.toNat_natCast, defaultPadSeq]
    cases k with
    | zero => simp [defaultPadSeq]
    | succ k' =>
      have hnot0 : ¬ ((k' : ℤ) < 0) := by omega
      simp [hnot0]

/-- Exact-sequence lifting on `bihomDivisorVariety` from a graded SES via `splitComplexSES_of_cohomSES`. -/
lemma bihom_split_ses_of_graded_ses {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen dI dJ m n : ℕ)
    (I_bihom J_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (hJ : IsBihomogeneousIdeal J_bihom)
    (r r' : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ)
    (f : GradedSHom
      (bihomSliceModule I_bihom hI k_seg
        (((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) * (1 - (k₀_gen : ℤ)))
        ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)))
      (bihomSliceModule I_bihom hI k_seg
        ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
    (g : GradedSHom
      (bihomSliceModule I_bihom hI k_seg
        ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ))
      (bihomSliceModule J_bihom hJ k_seg
        ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hdim : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
      r ((n * m : ℕ) : ℤ) j +
        Module.finrank ℂ (LinearMap.ker (cechHMap f j.succ)) +
        r' (((n + 1) * m : ℕ) : ℤ) j =
      r (((n + 1) * m : ℕ) : ℤ) j) :
    let V := bihomDivisorVariety hk_seg k₀_gen I_bihom hI dI r
    let Y := bihomDivisorVariety hk_seg k₀_gen J_bihom hJ dJ r'
    ∃ ses : BoundedFDComplexSES
        (V.complex ((n * m : ℕ) : ℤ))
        (V.complex (((n + 1) * m : ℕ) : ℤ))
        (Y.complex (((n + 1) * m : ℕ) : ℤ)),
      ∀ t : cohom (V.complex (((n + 1) * m : ℕ) : ℤ)) 0,
        bihomDivisorVariety_cohom_equiv hk_seg k₀_gen J_bihom hJ dJ r' (((n + 1) * m : ℕ) : ℤ) 0
          (cohomMapG ses 0 t) =
        cechHMap g 0
          (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI dI r (((n + 1) * m : ℕ) : ℤ) 0 t) := by
  intro V Y
  have hsub : ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) = ((n * m : ℕ) : ℤ) := by push_cast; ring
  have hgen : ∀ (kA : ℤ) (hkA : kA = ((n * m : ℕ) : ℤ))
      (f' : GradedSHom
        (bihomSliceModule I_bihom hI k_seg (kA * (1 - (k₀_gen : ℤ))) kA)
        (bihomSliceModule I_bihom hI k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
      (hf' : Function.Injective f')
      (hexact' : ∀ x, g x = 0 ↔ ∃ y, f' y = x)
      (hdim' : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
        r kA j + Module.finrank ℂ (LinearMap.ker (cechHMap f' j.succ)) +
          r' (((n + 1) * m : ℕ) : ℤ) j = r (((n + 1) * m : ℕ) : ℤ) j),
      ∃ ses : BoundedFDComplexSES
          (V.complex kA)
          (V.complex (((n + 1) * m : ℕ) : ℤ))
          (Y.complex (((n + 1) * m : ℕ) : ℤ)),
        ∀ t : cohom (V.complex (((n + 1) * m : ℕ) : ℤ)) 0,
          bihomDivisorVariety_cohom_equiv hk_seg k₀_gen J_bihom hJ dJ r' (((n + 1) * m : ℕ) : ℤ) 0
            (cohomMapG ses 0 t) =
          cechHMap g 0
            (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI dI r (((n + 1) * m : ℕ) : ℤ) 0 t) := by
    intro kA _ f' hf' hexact' hdim'
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hI k_seg (kA * (1 - (k₀_gen : ℤ))) kA).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hI k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule J_bihom hJ k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)).carrier :=
      bihomSliceModule_finite hk_seg J_bihom hJ _ _
    exact splitComplexSES_of_cohomSES
      (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg (kA * (1 - (k₀_gen : ℤ))) kA))
      (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
      (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        CechH (i : ℕ) (bihomSliceModule J_bihom hJ k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
      (fun i => cechHMap f' i)
      (fun i => cechHMap g i)
      (fun j => cechConnecting f' g hf' hg hexact' j)
      (cechH0_map_injective f' hf')
      (fun i => cechH_exact_at_mid f' g hf' hg hexact' i)
      (fun j => cechH_exact_at_quot f' g hf' hg hexact' j)
      (fun j => cechH_exact_at_sub f' g hf' hg hexact' j)
      (cechH_top_surjective f' g hf' hg hexact')
      (r kA) (r (((n + 1) * m : ℕ) : ℤ)) (r' (((n + 1) * m : ℕ) : ℤ))
      hdim'
  have hres := hgen ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) hsub f hf hexact
    (fun j => by
      rw [show r ((((n + 1) * m : ℕ) : ℤ) - (m : ℤ)) j = r ((n * m : ℕ) : ℤ) j from
        congrFun (congrArg r hsub) j]
      exact hdim j)
  rw [hsub] at hres
  exact hres

/-- Concrete specialization of `bihom_split_ses_of_graded_ses` to a bihomogeneous non-zerodivisor
`F` of bidegree `(α, β)` via `BivariateBlowupEuler.bihom_section_graded_exact` and
`bihomSatCechHEquiv` (preserving saturation `J_sat = bihomSatIdeal k_seg (I_bihom ⊔ ⟨F⟩)`). -/
theorem bihom_section_split_ses {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) (k₀_gen dI dJ α β m n : ℕ)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β)
    (hα : (α : ℤ) = (m : ℤ) * (1 - (k₀_gen : ℤ))) (hβ : β = m)
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0)
    (r r' : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ)
    (hdim : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
      r ((n * m : ℕ) : ℤ) j +
        Module.finrank ℂ (LinearMap.ker (cechHMap
          (bihomMulF I_bihom hI k_seg α β F hF
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)) j.succ)) +
        r' (((n + 1) * m : ℕ) : ℤ) j =
      r (((n + 1) * m : ℕ) : ℤ) j) :
    let hJ₀ := isBihomogeneousIdeal_sup_span_singleton I_bihom hI hF
    let J_sat := bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})
    let hJ_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀
    let V := bihomDivisorVariety hk_seg k₀_gen I_bihom hI dI r
    let Y := bihomDivisorVariety hk_seg k₀_gen J_sat hJ_sat dJ r'
    let ι : Y.Pt → V.Pt := fun z =>
      ⟨z.1, z.2.1, z.2.2.1, fun G hG =>
        z.2.2.2 G (le_bihomSatIdeal k_seg _ (Ideal.mem_sup_left hG))⟩
    ∃ ses : BoundedFDComplexSES
        (V.complex ((n * m : ℕ) : ℤ))
        (V.complex (((n + 1) * m : ℕ) : ℤ))
        (Y.complex (((n + 1) * m : ℕ) : ℤ)),
      ∀ (t : cohom (V.complex (((n + 1) * m : ℕ) : ℤ)) 0) (y : Y.Pt),
        V.ev (((n + 1) * m : ℕ) : ℤ) t (ι y) =
          Y.ev (((n + 1) * m : ℕ) : ℤ) (cohomMapG ses 0 t) y := by
  intro hJ₀ J_sat hJ_sat V Y ι
  let p_hi : ℤ := (((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))
  let q_hi : ℤ := (((n + 1) * m : ℕ) : ℤ)
  have hp_lo : p_hi - (α : ℤ) = ((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)) := by
    dsimp only [p_hi]; rw [hα]; push_cast; ring
  have hq_lo : q_hi - (β : ℤ) = ((n * m : ℕ) : ℤ) := by
    dsimp only [q_hi]; rw [hβ]; push_cast; ring
  have hgen : ∀ (pL qL : ℤ) (hpL : pL = ((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)))
      (hqL : qL = ((n * m : ℕ) : ℤ))
      (f : GradedSHom (bihomSliceModule I_bihom hI k_seg pL qL)
        (bihomSliceModule I_bihom hI k_seg p_hi q_hi))
      (g : GradedSHom (bihomSliceModule I_bihom hI k_seg p_hi q_hi)
        (bihomSliceModule (I_bihom ⊔ Ideal.span {F}) hJ₀ k_seg p_hi q_hi))
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (hexact : ∀ x, g x = 0 ↔ ∃ y, f y = x)
      (hdim' : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
        r ((n * m : ℕ) : ℤ) j + Module.finrank ℂ (LinearMap.ker (cechHMap f j.succ)) +
          r' q_hi j = r q_hi j)
      (hev_g : ∀ c y, bihomCechH0Eval I_bihom hI k_seg p_hi q_hi c (ι y) =
        bihomCechH0Eval J_sat hJ_sat k_seg p_hi q_hi
          (bihomSatCechHEquiv k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀ p_hi q_hi 0 (cechHMap g 0 c)) y),
      ∃ ses : BoundedFDComplexSES
          (V.complex ((n * m : ℕ) : ℤ)) (V.complex q_hi) (Y.complex q_hi),
        ∀ (t : cohom (V.complex q_hi) 0) (y : Y.Pt),
          V.ev q_hi t (ι y) = Y.ev q_hi (cohomMapG ses 0 t) y := by
    rintro _ _ rfl rfl f g hf hg hexact hdim' hev_g
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hI k_seg (((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * m : ℕ) : ℤ)).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hI k_seg p_hi q_hi).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule J_sat hJ_sat k_seg p_hi q_hi).carrier :=
      bihomSliceModule_finite hk_seg J_sat hJ_sat _ _
    let eSat := fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
      bihomSatCechHEquiv k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀ p_hi q_hi (i : ℕ)
    let ψ : ∀ i : Fin (weightedSegreDim N M_gen k_seg + 1),
        CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg p_hi q_hi) →ₗ[ℂ]
        CechH (i : ℕ) (bihomSliceModule J_sat hJ_sat k_seg p_hi q_hi) :=
      fun i => (eSat i).toLinearMap.comp (cechHMap g i)
    let δ : ∀ j : Fin (weightedSegreDim N M_gen k_seg),
        CechH (j.castSucc : ℕ) (bihomSliceModule J_sat hJ_sat k_seg p_hi q_hi) →ₗ[ℂ]
        CechH (j.succ : ℕ) (bihomSliceModule I_bihom hI k_seg (((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * m : ℕ) : ℤ)) :=
      fun j => (cechConnecting f g hf hg hexact j).comp (eSat j.castSucc).symm.toLinearMap
    rcases splitComplexSES_of_cohomSES
        (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
          CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg (((n * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) ((n * m : ℕ) : ℤ)))
        (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
          CechH (i : ℕ) (bihomSliceModule I_bihom hI k_seg p_hi q_hi))
        (fun i : Fin (weightedSegreDim N M_gen k_seg + 1) =>
          CechH (i : ℕ) (bihomSliceModule J_sat hJ_sat k_seg p_hi q_hi))
        (fun i => cechHMap f i)
        ψ δ
        (cechH0_map_injective f hf)
        (fun i => by
          ext x
          rw [cechH_exact_at_mid f g hf hg hexact i]
          simp [ψ, LinearMap.mem_ker])
        (fun j => by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            change cechConnecting f g hf hg hexact j
              ((eSat j.castSucc).symm ((eSat j.castSucc) (cechHMap g j.castSucc x))) = 0
            rw [(eSat j.castSucc).symm_apply_apply]
            have : cechHMap g j.castSucc x ∈ LinearMap.ker (cechConnecting f g hf hg hexact j) := by
              rw [← cechH_exact_at_quot f g hf hg hexact j]; exact ⟨x, rfl⟩
            exact this
          · intro hy
            have hy' : (eSat j.castSucc).symm y ∈ LinearMap.range (cechHMap g j.castSucc) := by
              simp only [Fin.val_castSucc]
              rw [cechH_exact_at_quot f g hf hg hexact j]; exact hy
            rcases hy' with ⟨x, hx⟩
            refine ⟨x, ?_⟩
            change (eSat j.castSucc) (cechHMap g j.castSucc x) = y
            rw [hx, (eSat j.castSucc).apply_symm_apply])
        (fun j => by
          ext z
          simp only [Fin.val_succ]
          rw [← cechH_exact_at_sub f g hf hg hexact j]
          constructor
          · rintro ⟨y, rfl⟩; exact ⟨(eSat j.castSucc).symm y, rfl⟩
          · rintro ⟨w, rfl⟩
            refine ⟨(eSat j.castSucc) w, ?_⟩
            change cechConnecting f g hf hg hexact j ((eSat j.castSucc).symm ((eSat j.castSucc) w)) = _
            rw [(eSat j.castSucc).symm_apply_apply])
        (by
          intro y
          rcases cechH_top_surjective f g hf hg hexact ((eSat (Fin.last _)).symm y) with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          change (eSat (Fin.last _)) (cechHMap g (Fin.last _) x) = y
          simp only [Fin.val_last]
          rw [hx, (eSat (Fin.last _)).apply_symm_apply])
        (r ((n * m : ℕ) : ℤ)) (r q_hi) (r' q_hi) hdim' with ⟨ses, hses0⟩
    refine ⟨ses, fun t y => ?_⟩
    change bihomCechH0Eval I_bihom hI k_seg p_hi q_hi
        (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI dI r q_hi 0 t) (ι y) =
      bihomCechH0Eval J_sat hJ_sat k_seg p_hi q_hi
        (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen J_sat hJ_sat dJ r' q_hi 0 (cohomMapG ses 0 t)) y
    rw [show bihomDivisorVariety_cohom_equiv hk_seg k₀_gen J_sat hJ_sat dJ r' q_hi 0 (cohomMapG ses 0 t) =
        ψ 0 (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI dI r q_hi 0 t) from hses0 t]
    exact hev_g (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hI dI r q_hi 0 t) y
  exact hgen (p_hi - (α : ℤ)) (q_hi - (β : ℤ)) hp_lo hq_lo
    (bihomMulF I_bihom hI k_seg α β F hF p_hi q_hi)
    (bihomQuotMap I_bihom hI k_seg α β F hF p_hi q_hi)
    (bihomMulF_injective I_bihom hI k_seg α β F hF hnzd p_hi q_hi)
    (bihomQuotMap_surjective I_bihom hI k_seg α β F hF p_hi q_hi)
    (bihom_section_graded_exact I_bihom hI k_seg α β F hF p_hi q_hi)
    hdim (fun c y => by
      let y₀ : BihomPoint (I_bihom ⊔ Ideal.span {F}) :=
        ⟨y.1, y.2.1, y.2.2.1, fun G hG => y.2.2.2 G (le_bihomSatIdeal k_seg _ hG)⟩
      have h1 := bihomCechH0Eval_bihomQuotMap I_bihom hI k_seg α β F hF p_hi q_hi c y₀
      have h2 := bihomCechH0Eval_bihomSatMap k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀ p_hi q_hi
        (cechHMap (bihomQuotMap I_bihom hI k_seg α β F hF p_hi q_hi) 0 c) y
      exact h1.trans h2)

end BihomPaddingAndSES

/-! ### Section 5: Bivariate `NakaiMoishezonSystem` & `bivariate_nakai_H1_vanishing` -/

section BivariateNakaiSystem

variable {N M_gen : ℕ}

/-- Helper connecting `ProjectiveSubvarietyCohomology.finite_pushforward_cohom_equiv` to a
`bihomSliceModule` family whenever `V(I_bihom)` admits a projective model `I_D ⊆ PolyRing ℂ r'`
for `D = A - E` with a basepoint-free linear system `s_0, ..., s_r` of degree `k`. -/
theorem bivariate_finite_pushforward_of_proj_model {k_seg k₀_gen r' r k : ℕ} (hk : 1 ≤ k)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (I_D : Ideal (PolyRing ℂ r')) (hID : IsGradedSubmodule (GradedSModule.polyModule ℂ r') I_D)
    (d : ℕ) (s : Fin (r + 1) → PolyRing ℂ r')
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (r' + 1),
      (MvPolynomial.X i : PolyRing ℂ r') ^ e ∈ I_D ⊔ Ideal.span (Set.range s))
    (hmodel : ∀ (m : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
      ∀ (hlt : (q : ℕ) < r' + 1),
      Nonempty (CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (m * (1 - (k₀_gen : ℤ))) m) ≃
        cohom ((projSubschemeVariety I_D hID d).complex m) ⟨q.1, hlt⟩))
    (_hvan_gt : ∀ (m : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), r' + 1 ≤ (q : ℕ) →
      Subsingleton (CechH (q : ℕ) (bihomSliceModule I_bihom hI k_seg (m * (1 - (k₀_gen : ℤ))) m)))
    (hdim_le : weightedSegreDim N M_gen k_seg ≤ r') :
    let M : Fin k → GradedSModule ℂ r := finite_pushforward_graded_module I_D hID hk s hs
    (∀ j : Fin k, Module.Finite (PolyRing ℂ r) (M j).carrier) ∧
    ∀ (j : Fin k) (n : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
      Nonempty
        (CechH (q : ℕ)
          (bihomSliceModule I_bihom hI k_seg
            ((n * (k : ℤ) + (j : ℤ)) * (1 - (k₀_gen : ℤ))) (n * (k : ℤ) + (j : ℤ))) ≃
          CechH (q : ℕ) ((M j).twist n)) := by
  intro M
  rcases finite_pushforward_cohom_equiv I_D hID d hk s hs hncz with ⟨hfin, heq⟩
  refine ⟨hfin, fun j n q hq => ?_⟩
  have hq_lt := q.isLt
  have hlt : (q : ℕ) < r' + 1 := by omega
  rcases hmodel (n * (k : ℤ) + (j : ℤ)) q hq hlt with ⟨e1⟩
  rcases heq j n ⟨q.1, hlt⟩ hq with ⟨e2⟩
  exact ⟨e1.trans e2⟩

/-- **Bivariate `NakaiMoishezonSystem` Constructor (`mkBivariateNakaiMoishezonSystem`):**
Instantiates `BlowupAmplenessBridge.NakaiMoishezonSystem` for the blow-up divisor `D = A - E`
(`bihomSliceModule I_bihom hI k_seg (n * (1 - k₀_gen)) n`) on `MemBlowupBihom gens k_seg`:
- `dim_zero_vanishing`, `dim_zero_bpf`, `bpf_mul` proved unconditionally in Section 2,
- `eulerChar_diff_vanish` proved unconditionally in Section 3,
- `eulerChar_diff_pos` proved via `bihomDivisor_eulerChar_diff_pos` +
  `NefAmpleCore.blowup_divisor_top_intersection_pos`,
- `effective_divisor_restriction` proved via `bihom_split_ses_of_graded_ses` + `BihomValidPad`,
- `finite_morphism_of_bpf` proved via `hbpf_pushforward`. -/
def mkBivariateNakaiMoishezonSystem {k_seg k₀_gen : ℕ} {σ : ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hnef : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom),
          0 ≤ snapperKleimanForm
            (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
            (snapperKleimanCoeffs
              (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
            (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r
              (A_geom - (1 + σ) • E_geom k₀_gen)
              (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)))
    (hhigher_bound : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
      ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
        Module.finrank ℂ (CechH (q : ℕ)
          (bihomSliceModule I_bihom hMem.1 k_seg (n * (1 - (k₀_gen : ℤ))) n)) ≤ B)
    (hdivisor_section : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d m : ℕ},
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d + 1 →
      1 ≤ m →
      0 < Module.finrank ℂ (CechH 0
        (bihomSliceModule I_bihom hMem.1 k_seg ((m : ℤ) * (1 - (k₀_gen : ℤ))) (m : ℤ))) →
      ∃ (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom)
        (ι : BihomPoint J_bihom → BihomPoint I_bihom)
        (f : ∀ k : ℤ, GradedSHom
          (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
          (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k))
        (g : ∀ k : ℤ, GradedSHom
          (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
          (bihomSliceModule J_bihom hJMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)),
        projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d ∧
        (∀ k, Function.Injective (f k)) ∧
        (∀ k, Function.Surjective (g k)) ∧
        (∀ k x, g k x = 0 ↔ ∃ y, f k y = x) ∧
        (∀ (n : ℕ)
          (c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
          (y : BihomPoint J_bihom),
          bihomCechH0Eval I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c (ι y) =
          bihomCechH0Eval J_bihom hJMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)
            (cechHMap (g (((n + 1) * m : ℕ) : ℤ)) 0 c) y) ∧
        (∀ (n : ℕ) (x : BihomPoint I_bihom), x ∉ Set.range ι →
          ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)),
            bihomCechH0Eval I_bihom hMem.1 k_seg
              ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c x ≠ 0))
    (hbpf_pushforward : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {k : ℕ}, 1 ≤ k →
      (∀ xy : BihomPoint I_bihom,
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)),
          bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c xy ≠ 0) →
      ∃ (r : ℕ) (M : Fin k → GradedSModule ℂ r)
        (_hfin : ∀ j : Fin k, Module.Finite (PolyRing ℂ r) (M j).carrier),
        ∀ (j : Fin k) (n : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
          Nonempty
            (CechH (q : ℕ)
              (bihomSliceModule I_bihom hMem.1 k_seg
                ((n * (k : ℤ) + (j : ℤ)) * (1 - (k₀_gen : ℤ))) (n * (k : ℤ) + (j : ℤ))) ≃
              CechH (q : ℕ) ((M j).twist n))) :
    NakaiMoishezonSystem ℂ (weightedSegreDim N M_gen k_seg) hN' where
  Mem V :=
    ∃ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      (r : ℤ → Fin (weightedSegreDim N M_gen k_seg) → ℕ),
      BihomValidPad hk_seg k₀_gen
        (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
        I_bihom hMem.1 r ∧
      V = bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1
        (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r
  dim_zero_vanishing := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ hdim0
    exact bihomDivisorVariety_dim_zero_vanishing hk_seg k₀_gen I_bihom hMem.1 hMem.2.1 hMem.2.2.2
      hdim0 _ r
  dim_zero_bpf := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ hdim0
    exact ⟨1, le_rfl,
      bihomDivisorVariety_dim_zero_bpf hk_seg k₀_gen I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim0 _ r⟩
  bpf_mul := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ k l hk hl hbpf
    exact bihomDivisorVariety_bpf_mul hk_seg k₀_gen I_bihom hMem.1 _ r hk hl hbpf
  eulerChar_diff_vanish := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ _ n
    have hfun : (fun m => eulerChar ((bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1
          (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r).complex m)) =
        (fun m => bihomEulerChar hk_seg I_bihom hMem.1 (m * (1 - (k₀_gen : ℤ))) m) :=
      funext (bihomDivisorVariety_eulerChar_eq hk_seg k₀_gen I_bihom hMem.1 _ r)
    rw [hfun]
    exact bihomDivisor_eulerChar_diff_vanish hk_seg k₀_gen I_bihom hMem.1 n
  eulerChar_diff_pos := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ hdim_pos
    have hfun : (fun m => eulerChar ((bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1
          (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r).complex m)) =
        (fun m => bihomEulerChar hk_seg I_bihom hMem.1 (m * (1 - (k₀_gen : ℤ))) m) :=
      funext (bihomDivisorVariety_eulerChar_eq hk_seg k₀_gen I_bihom hMem.1 _ r)
    rw [hfun]
    exact (bihomDivisor_eulerChar_diff_pos hk_seg hk₀_gen hσ I_bihom hMem.1 hMem.2.1 hMem.2.2.2
      hdim_pos (hnef I_bihom hMem hdim_pos)).choose_spec.2.2.2
  higher_bounded_ge_two := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ hdim_pos
    rcases hhigher_bound I_bihom hMem hdim_pos with ⟨n₁, B, hB⟩
    refine ⟨n₁, B, fun n hn q hq => ?_⟩
    rw [(bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 _ r n q).finrank_eq]
    exact hB n hn q hq
  effective_divisor_restriction := by
    rintro V ⟨I_bihom, hMem, r, hvalid, rfl⟩ d hdim m hm hh0_pos
    let dI := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)
    have hh0_cech : 0 < Module.finrank ℂ (CechH 0
        (bihomSliceModule I_bihom hMem.1 k_seg ((m : ℤ) * (1 - (k₀_gen : ℤ))) (m : ℤ))) := by
      have hfin_eq :=
        (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 dI r (m : ℤ) 0).finrank_eq
      simp only [Fin.val_zero] at hfin_eq
      exact Nat.lt_of_lt_of_eq hh0_pos hfin_eq
    rcases hdivisor_section I_bihom hMem hdim hm hh0_cech with
      ⟨J_bihom, hJMem, ι, f, g, hJdim, hf, hg, hexact, hev_compat, houtside⟩
    have hvalid_succ : BihomValidPad hk_seg k₀_gen (d + 1) I_bihom hMem.1 r := hdim ▸ hvalid
    rcases hvalid_succ m hm J_bihom hJMem.1 f g hf hg hexact with ⟨r', hr'_valid, hr'_dim⟩
    let dJ := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom)
    let Y := bihomDivisorVariety hk_seg k₀_gen J_bihom hJMem.1 dJ r'
    have hses_ex : ∀ n : ℕ,
        ∃ ses : BoundedFDComplexSES
          ((bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1 dI r).complex ((n * m : ℕ) : ℤ))
          ((bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1 dI r).complex (((n + 1) * m : ℕ) : ℤ))
          (Y.complex (((n + 1) * m : ℕ) : ℤ)),
          ∀ (t : cohom ((bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1 dI r).complex (((n + 1) * m : ℕ) : ℤ)) 0)
            (y : Y.Pt),
            (bihomDivisorVariety hk_seg k₀_gen I_bihom hMem.1 dI r).ev
                (((n + 1) * m : ℕ) : ℤ) t (ι y) =
              Y.ev (((n + 1) * m : ℕ) : ℤ) (cohomMapG ses 0 t) y := by
      intro n
      rcases bihom_split_ses_of_graded_ses hk_seg k₀_gen dI dJ m n I_bihom J_bihom hMem.1 hJMem.1
        r r' (f (((n + 1) * m : ℕ) : ℤ)) (g (((n + 1) * m : ℕ) : ℤ))
        (hf _) (hg _) (hexact _) (hr'_dim n) with ⟨ses, hses0⟩
      refine ⟨ses, fun t y => ?_⟩
      exact (bihomDivisorVariety_ev_apply hk_seg k₀_gen I_bihom hMem.1 dI r (((n + 1) * m : ℕ) : ℤ) t (ι y)).trans
        ((hev_compat n _ y).trans
          ((congrArg (fun u => bihomCechH0Eval J_bihom hJMem.1 k_seg
              ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) u y)
            (hses0 t).symm).trans
            (bihomDivisorVariety_ev_apply hk_seg k₀_gen J_bihom hJMem.1 dJ r' (((n + 1) * m : ℕ) : ℤ)
              (cohomMapG ses 0 t) y).symm))
    choose ses hses_ev using hses_ex
    refine ⟨Y, ι, ses, ⟨J_bihom, hJMem, r', hJdim.symm ▸ hr'_valid, rfl⟩, hJdim, hses_ev,
      fun n x hx => ?_⟩
    rcases houtside n x hx with ⟨c, hc⟩
    refine ⟨(bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 dI r
      (((n + 1) * m : ℕ) : ℤ) 0).symm c, ?_⟩
    have hcancel :=
      (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 dI r
        (((n + 1) * m : ℕ) : ℤ) 0).apply_symm_apply c
    intro h0
    have h0' := (bihomDivisorVariety_ev_apply hk_seg k₀_gen I_bihom hMem.1 dI r
      (((n + 1) * m : ℕ) : ℤ) _ x).symm.trans h0
    exact hc ((congrArg (fun u => bihomCechH0Eval I_bihom hMem.1 k_seg
      ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) u x) hcancel).symm.trans h0')
  finite_morphism_of_bpf := by
    rintro V ⟨I_bihom, hMem, r, _, rfl⟩ k hk hbpf
    let dI := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)
    have hbpf_cech : ∀ xy : BihomPoint I_bihom,
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)),
          bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c xy ≠ 0 := by
      intro xy
      rcases hbpf xy with ⟨t, ht⟩
      refine ⟨bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 dI r (k : ℤ) 0 t, ?_⟩
      intro h0
      exact ht ((bihomDivisorVariety_ev_apply hk_seg k₀_gen I_bihom hMem.1 dI r (k : ℤ) t xy).trans h0)
    rcases hbpf_pushforward I_bihom hMem hk hbpf_cech with ⟨r_tgt, M, hfin, heq⟩
    refine ⟨r_tgt, M, hfin, fun j n q hq => ?_⟩
    rcases heq j n q hq with ⟨e_cech⟩
    let e_split :=
      (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_bihom hMem.1 dI r (n * (k : ℤ) + (j : ℤ)) q).toEquiv
    exact ⟨e_split.trans e_cech⟩

/-- **Bivariate Nakai–Moishezon Vanishing for `D = A - E` (`bivariate_nakai_H1_vanishing`):**
Given a blow-up `I_blowup = bihomSatIdeal k_seg (reesBlowupIdeal gens)` (`1 ≤ k_seg`, `1 ≤ k₀_gen`)
with equal-degree homogeneous generators `gens` (`∃ j₀, gens j₀ ≠ 0`), applies
`BlowupAmplenessBridge.nakai_moishezon_vanishing_induction` to `mkBivariateNakaiMoishezonSystem`
to prove that there exists `n₀ : ℕ` such that for all `n ≥ n₀`:
`Subsingleton (CechH 1 (bihomSliceModule I_blowup hIB k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)))`! -/
theorem bivariate_nakai_H1_vanishing {k_seg k₀_gen : ℕ} {σ : ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (hnef : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom),
          0 ≤ snapperKleimanForm
            (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
            (snapperKleimanCoeffs
              (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
            (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r
              (A_geom - (1 + σ) • E_geom k₀_gen)
              (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)))
    (hhigher_bound : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
      ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
        Module.finrank ℂ (CechH (q : ℕ)
          (bihomSliceModule I_bihom hMem.1 k_seg (n * (1 - (k₀_gen : ℤ))) n)) ≤ B)
    (hdivisor_section : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d m : ℕ},
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d + 1 →
      1 ≤ m →
      0 < Module.finrank ℂ (CechH 0
        (bihomSliceModule I_bihom hMem.1 k_seg ((m : ℤ) * (1 - (k₀_gen : ℤ))) (m : ℤ))) →
      ∃ (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom)
        (ι : BihomPoint J_bihom → BihomPoint I_bihom)
        (f : ∀ k : ℤ, GradedSHom
          (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
          (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k))
        (g : ∀ k : ℤ, GradedSHom
          (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
          (bihomSliceModule J_bihom hJMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)),
        projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d ∧
        (∀ k, Function.Injective (f k)) ∧
        (∀ k, Function.Surjective (g k)) ∧
        (∀ k x, g k x = 0 ↔ ∃ y, f k y = x) ∧
        (∀ (n : ℕ)
          (c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
          (y : BihomPoint J_bihom),
          bihomCechH0Eval I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c (ι y) =
          bihomCechH0Eval J_bihom hJMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)
            (cechHMap (g (((n + 1) * m : ℕ) : ℤ)) 0 c) y) ∧
        (∀ (n : ℕ) (x : BihomPoint I_bihom), x ∉ Set.range ι →
          ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)),
            bihomCechH0Eval I_bihom hMem.1 k_seg
              ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c x ≠ 0))
    (hbpf_pushforward : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {k : ℕ}, 1 ≤ k →
      (∀ xy : BihomPoint I_bihom,
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)),
          bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c xy ≠ 0) →
      ∃ (r : ℕ) (M : Fin k → GradedSModule ℂ r)
        (_hfin : ∀ j : Fin k, Module.Finite (PolyRing ℂ r) (M j).carrier),
        ∀ (j : Fin k) (n : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
          Nonempty
            (CechH (q : ℕ)
              (bihomSliceModule I_bihom hMem.1 k_seg
                ((n * (k : ℤ) + (j : ℤ)) * (1 - (k₀_gen : ℤ))) (n * (k : ℤ) + (j : ℤ))) ≃
              CechH (q : ℕ) ((M j).twist n))) :
    let I_blowup := bihomSatIdeal k_seg (reesBlowupIdeal gens)
    let hIB : IsBihomogeneousIdeal I_blowup :=
      bihomSatIdeal_isBihomogeneousIdeal k_seg _ (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton
        (CechH 1 (bihomSliceModule I_blowup hIB k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) := by
  intro I_blowup hIB
  have hMemB : MemBlowupBihom gens k_seg I_blowup :=
    (memBlowupBihom_reesBlowupIdeal gens hgens hgen_ne).1
  let d := projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_blowup)
  let sys := mkBivariateNakaiMoishezonSystem hk_seg hk₀_gen hσ hN' gens
    hnef hhigher_bound hdivisor_section hbpf_pushforward
  let r_pad := bihomDefaultPad hk_seg k₀_gen I_blowup hIB d
  let V_blowup := bihomDivisorVariety hk_seg k₀_gen I_blowup hIB d r_pad
  have hV : sys.Mem V_blowup :=
    ⟨I_blowup, hMemB, r_pad, bihomDefaultPad_valid hk_seg k₀_gen I_blowup hIB d, rfl⟩
  rcases (nakai_moishezon_vanishing_induction sys d V_blowup hV rfl).1 with ⟨n_van, hn_van⟩
  refine ⟨n_van.toNat, fun n hn => ?_⟩
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hsub_cohom : Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN')) :=
    hn_van (n : ℤ) hnZ (finOne hN') (by simp [finOne])
  have e := (bihomDivisorVariety_cohom_equiv hk_seg k₀_gen I_blowup hIB d r_pad (n : ℤ) (finOne hN')).symm
  exact e.toEquiv.subsingleton

end BivariateNakaiSystem

end EllipticLog.BivariateNakaiVanishing
