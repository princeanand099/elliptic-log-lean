import EllipticLog.BivariateNakaiVanishing
import EllipticLog.BivariateBlowupEuler
import EllipticLog.SnapperKleimanBlowup
import EllipticLog.CurveBaseBlowup
import EllipticLog.ConcreteCurveChain
import EllipticLog.PeriodInterpolationBridge

/-!
# Bivariate Curve-Base Nefness & Kleiman Lifting Bridge for `D = A - E`

This module bridges the geometric blow-up divisor basis `(A_geom, E_geom k₀_gen)` of
`BivariateNakaiVanishing.bivariate_nakai_H1_vanishing` (lines 2587–2599) with the `(A_div2, E_div2)`
Snapper–Kleiman machinery of `SnapperKleimanBlowup`, `BivariateBlowupEuler`, `CurveBaseBlowup`,
`ConcreteCurveChain`, and `PeriodInterpolationBridge` (strictly on top of Mathlib, ZERO `sorry`,
ZERO `axiom`, ZERO `native_decide`):

1. **Unimodular Basis Change (`geomToDiv2`, `geomShiftPoly`, `snapperKleimanForm_geomShiftPoly`):**
   - `geomToDiv2 k₀_gen : Div2 →ₗ[ℝ] Div2` sends `A_div2 = (1, 0) ↦ A_geom = (1, 0)` and
     `E_div2 = (0, 1) ↦ E_geom k₀_gen = (k₀_gen, 1)`, so
     `A_div2 - (1 + σ) • E_div2 ↦ A_geom - (1 + σ) • E_geom k₀_gen` and
     `(k_seg + k₀_gen) • A_div2 - E_div2 ↦ (k_seg + k₀_gen) • A_geom - E_geom k₀_gen = (k_seg, -1)`.
   - `geomShiftPoly k₀_gen Q` pulls `Q : MvPolynomial (Fin 2) ℚ` back along `(a, b) ↦ (a + k₀_gen * b, b)`
     and satisfies the exact multilinear Snapper–Kleiman identity
     `snapperKleimanForm d (snapperKleimanCoeffs d (geomShiftPoly k₀_gen Q)) v = snapperKleimanForm d (snapperKleimanCoeffs d Q) (fun i => geomToDiv2 k₀_gen (v i))`
     for all `d : ℕ`, `Q`, and `v : Fin d → Div2`.
   - Proves `mixedArg_nef_mono_sigma`: monotonicity in `σ` (`0 < σ ≤ σ'`).

2. **Curve Base Case (`projDim = 1`) in `(A_geom, E_geom k₀_gen)`:**
   - `curve_geom_coeffs_nonneg`: unconditional nonnegativity `0 ≤ A_geom · C` and `0 ≤ O(0, 1) · C`
     for every saturated curve `I_bihom` (`projDim = 1`), and exact formula
     `(A_geom - (1 + σ) • E_geom k₀_gen) · C = (A_geom · C) - (1 + σ) * (E_geom k₀_gen · C)`.
   - `vertical_curve_geom_base_nef`: unconditional positivity `(A_geom - (1 + σ) • E_geom k₀_gen) · C > 0`
     for every vertical curve in the exceptional fiber (`A_geom · C = 0`, `-E_geom · C > 0`).
   - `horizontal_curve_geom_base_nef_of_concrete_curve`: wires
     `ConcreteCurveChain.unconditional_concrete_curve_inequality` (`(1 + σ) * H_sum ≤ d_W`) directly
     into `(A_geom, E_geom k₀_gen)`.
   - `horizontal_curve_geom_base_nef_period`: wires
     `PeriodInterpolationBridge.single_fiber_curve_bound_period` directly into `(A_geom, E_geom k₀_gen)`.
   - `curve_geom_base_nef_dichotomy`: unifies vertical curves (automatic) and horizontal curves.

3. **Saturated Hyperplane/Ray Lifting & Complete Discharge of `hnef`:**
   - `bihom_geom_hyperplane_ample_step`: unconditional saturated ample hyperplane-section step
     (`r ≤ d'`) on `MemBlowupBihom gens k_seg` via `BivariateBlowupEuler.bihom_hyperplane_ample` and
     `CurveBaseBlowup.memBlowupBihom_closed_sat_hyp`.
   - `bihom_geom_ray_section_of_pos_first`: unconditional saturated positive-first-coordinate ray
     section on `MemBlowupBihom gens k_seg` via `CurveBaseBlowup.memBlowupBihom_closed_ray`.
   - `kleiman_mixed_intersection_nonneg_geom`: direct geometric-basis wrapper around
     `SnapperKleimanBlowup.kleiman_mixed_intersection_nonneg`.
   - `bivariate_curve_nef_lift` & `bivariate_nakai_H1_vanishing_of_curve_nef`: lifts from `d = 1`
     to all `d ≥ 1` on `MemBlowupBihom gens k_seg` and discharges the exact `hnef` hypothesis of
     `BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`.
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
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.CurveBaseBlowup
open EllipticLog.BivariateNakaiVanishing
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveChain
open EllipticLog.PeriodInterpolationBridge

namespace EllipticLog.BivariateCurveNefBridge

/-! ### Section 1: Unimodular Basis Change Between `(A_div2, E_div2)` and `(A_geom, E_geom k₀_gen)` -/

section BasisChange

/-- Unimodular linear change of basis `Div2 →ₗ[ℝ] Div2` sending
`A_div2 = (1, 0) ↦ A_geom = (1, 0)` and `E_div2 = (0, 1) ↦ E_geom k₀_gen = (k₀_gen, 1)`. -/
def geomToDiv2 (k₀_gen : ℕ) : Div2 →ₗ[ℝ] Div2 where
  toFun v := (v.1 + (k₀_gen : ℝ) * v.2, v.2)
  map_add' x y := by
    ext
    · simp; ring
    · simp
  map_smul' r x := by
    ext
    · simp; ring
    · simp

/-- Inverse unimodular linear change of basis `Div2 →ₗ[ℝ] Div2` sending
`A_geom = (1, 0) ↦ A_div2 = (1, 0)` and `E_geom k₀_gen = (k₀_gen, 1) ↦ E_div2 = (0, 1)`. -/
def div2ToGeom (k₀_gen : ℕ) : Div2 →ₗ[ℝ] Div2 where
  toFun v := (v.1 - (k₀_gen : ℝ) * v.2, v.2)
  map_add' x y := by
    ext
    · simp; ring
    · simp
  map_smul' r x := by
    ext
    · simp; ring
    · simp

lemma geomToDiv2_div2ToGeom (k₀_gen : ℕ) (v : Div2) :
    geomToDiv2 k₀_gen (div2ToGeom k₀_gen v) = v := by
  ext <;> simp [geomToDiv2, div2ToGeom]

lemma div2ToGeom_geomToDiv2 (k₀_gen : ℕ) (v : Div2) :
    div2ToGeom k₀_gen (geomToDiv2 k₀_gen v) = v := by
  ext <;> simp [geomToDiv2, div2ToGeom]

lemma geomToDiv2_A_div2 (k₀_gen : ℕ) : geomToDiv2 k₀_gen A_div2 = A_geom := by
  ext <;> simp [geomToDiv2, A_geom, A_div2]

lemma geomToDiv2_E_div2 (k₀_gen : ℕ) : geomToDiv2 k₀_gen E_div2 = E_geom k₀_gen := by
  ext <;> simp [geomToDiv2, E_geom, E_div2]

lemma geomToDiv2_D1 (k₀_gen : ℕ) (σ : ℝ) :
    geomToDiv2 k₀_gen (A_div2 - (1 + σ) • E_div2) = A_geom - (1 + σ) • E_geom k₀_gen := by
  rw [map_sub, map_smul, geomToDiv2_A_div2, geomToDiv2_E_div2]

lemma geomToDiv2_D2 (k_seg k₀_gen : ℕ) :
    geomToDiv2 k₀_gen (((k_seg + k₀_gen : ℕ) : ℝ) • A_div2 - E_div2) =
      ((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen := by
  rw [map_sub, map_smul, geomToDiv2_A_div2, geomToDiv2_E_div2]

lemma geomToDiv2_D2_eq_segre (k_seg k₀_gen : ℕ) :
    geomToDiv2 k₀_gen (((k_seg + k₀_gen : ℕ) : ℝ) • A_div2 - E_div2) =
      (k_seg : ℝ) • A_div2 - E_div2 := by
  rw [geomToDiv2_D2, ample_geom_eq_segre]

lemma geomToDiv2_ray (k_seg k₀_gen : ℕ) (σ t : ℝ) :
    geomToDiv2 k₀_gen
      ((A_div2 - (1 + σ) • E_div2) + t • (((k_seg + k₀_gen : ℕ) : ℝ) • A_div2 - E_div2)) =
      (A_geom - (1 + σ) • E_geom k₀_gen) +
        t • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen) := by
  rw [map_add, map_smul, geomToDiv2_D1, geomToDiv2_D2]

/-- Pullback of a bivariate Euler polynomial `Q : MvPolynomial (Fin 2) ℚ` along `geomToDiv2 k₀_gen`:
`(geomShiftPoly k₀_gen Q)(a, b) = Q(a + k₀_gen * b, b)`. -/
def geomShiftPoly (k₀_gen : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C (k₀_gen : ℚ) * MvPolynomial.X 1,
    MvPolynomial.X 1] Q

lemma geomShiftPoly_eval (k₀_gen : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (a b : ℚ) :
    MvPolynomial.eval ![a, b] (geomShiftPoly k₀_gen Q) =
      MvPolynomial.eval ![a + (k₀_gen : ℚ) * b, b] Q := by
  have hcomp :
      (MvPolynomial.eval ![a, b]).comp
        (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C (k₀_gen : ℚ) * MvPolynomial.X 1,
          MvPolynomial.X 1]).toRingHom =
      MvPolynomial.eval ![a + (k₀_gen : ℚ) * b, b] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp Q

lemma geomShiftPoly_totalDegree_le (k₀_gen : ℕ) (Q : MvPolynomial (Fin 2) ℚ) :
    (geomShiftPoly k₀_gen Q).totalDegree ≤ Q.totalDegree := by
  unfold geomShiftPoly
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have halg : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (Q.coeff e) = MvPolynomial.C (Q.coeff e) := rfl
  rw [halg]
  let X0 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X (0 : Fin 2)
  let X1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X (1 : Fin 2)
  have hlin0 : (X0 + MvPolynomial.C (k₀_gen : ℚ) * X1).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have hlin1 : X1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X (1 : Fin 2)).le
  have h1 : (MvPolynomial.C (Q.coeff e) *
      ((X0 + MvPolynomial.C (k₀_gen : ℚ) * X1) ^ e 0 * X1 ^ e 1)).totalDegree ≤ e 0 + e 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hp0 : ((X0 + MvPolynomial.C (k₀_gen : ℚ) * X1) ^ e 0).totalDegree ≤ e 0 := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (e 0) hlin0
    have hp1 : (X1 ^ e 1).totalDegree ≤ e 1 := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (e 1) hlin1
    exact Nat.add_le_add hp0 hp1
  have h2 : e 0 + e 1 ≤ Q.totalDegree := by
    have hsum := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hsum
    exact hsum
  exact h1.trans h2

lemma linePoly_geomShiftPoly (k₀_gen : ℕ) (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ) :
    linePoly α β (geomShiftPoly k₀_gen Q) = linePoly (α + (k₀_gen : ℚ) * β) β Q := by
  unfold linePoly geomShiftPoly
  have hcomp :
      (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial ℚ)
          ![Polynomial.C α * Polynomial.X, Polynomial.C β * Polynomial.X]).toRingHom.comp
        (MvPolynomial.aeval (R := ℚ) (S₁ := MvPolynomial (Fin 2) ℚ)
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (k₀_gen : ℚ) * MvPolynomial.X (1 : Fin 2),
            MvPolynomial.X (1 : Fin 2)]).toRingHom =
      (MvPolynomial.aeval (R := ℚ) (S₁ := Polynomial ℚ)
          ![Polynomial.C (α + (k₀_gen : ℚ) * β) * Polynomial.X,
            Polynomial.C β * Polynomial.X]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i
      · simp
        ring
      · simp
  exact RingHom.congr_fun hcomp Q

/-- Helper: every symmetric `d`-multilinear map on `Div2 = ℝ × ℝ` equals `snapperKleimanForm d c`
where `c j = F (mixedArg d j A_div2 E_div2)`. -/
private lemma symm_multilinear_eq_snapperKleimanForm {d : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin d => Div2) ℝ)
    (hSymm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → Div2), F (v ∘ σ) = F v)
    (v : Fin d → Div2) :
    F v = snapperKleimanForm d (fun j => F (mixedArg d j.1 A_div2 E_div2)) v := by
  have hdecomp : ∀ (S : Finset (Fin d)),
      F (fun i => if i ∈ S then A_div2 else E_div2) = F (mixedArg d S.card A_div2 E_div2) := by
    intro S
    let T : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < S.card)
    have hT_card : T.card = S.card := by
      have hcard_S : S.card ≤ d := by simpa using Finset.card_le_univ S
      let e : {i : Fin d // i ∈ T} ≃ Fin S.card := {
        toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard_S⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun k => by ext; rfl
      }
      have := Fintype.card_congr e
      simpa using this
    let eS : {i : Fin d // i ∈ S} ≃ {i : Fin d // i ∈ T} :=
      Fintype.equivOfCardEq (by simp [hT_card])
    let eC : {i : Fin d // i ∈ Finset.univ \ S} ≃ {i : Fin d // i ∈ Finset.univ \ T} :=
      Fintype.equivOfCardEq (by simp [hT_card])
    let σ : Equiv.Perm (Fin d) := {
      toFun := fun i =>
        if hi : i ∈ S then (eS ⟨i, hi⟩).1
        else (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun j =>
        if hj : j ∈ T then (eS.symm ⟨j, hj⟩).1
        else (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte, (eS ⟨i, hi⟩).2]
          exact congrArg Subtype.val (eS.symm_apply_apply ⟨i, hi⟩)
        · have hnot : (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ T :=
            (Finset.mem_sdiff.mp (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
          simp only [hi, ↓reduceDIte, hnot]
          exact congrArg Subtype.val
            (eC.symm_apply_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      right_inv := fun j => by
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceDIte, (eS.symm ⟨j, hj⟩).2]
          exact congrArg Subtype.val (eS.apply_symm_apply ⟨j, hj⟩)
        · have hnot : (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.mp (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
          simp only [hj, ↓reduceDIte, hnot]
          exact congrArg Subtype.val
            (eC.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    }
    have hcomp : (mixedArg d S.card A_div2 E_div2) ∘ σ = (fun i => if i ∈ S then A_div2 else E_div2) := by
      funext i
      simp only [Function.comp_apply, mixedArg, σ, Equiv.coe_fn_mk]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        have hlt : (eS ⟨i, hi⟩).1.val < S.card := (Finset.mem_filter.mp (eS ⟨i, hi⟩).2).2
        simp [hlt]
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        have hnot : (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ T :=
          (Finset.mem_sdiff.mp (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
        have hnlt : ¬ (eC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1.val < S.card := by
          intro hlt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [hnlt]
    rw [← hcomp, hSymm σ]
  have hv_split : v = (fun i => (v i).1 • A_div2) + (fun i => (v i).2 • E_div2) := by
    funext i; ext <;> simp [A_div2, E_div2]
  conv_lhs => rw [hv_split]
  rw [MultilinearMap.map_add_univ]
  change ∑ S : Finset (Fin d),
      F (fun i => if i ∈ S then (v i).1 • A_div2 else (v i).2 • E_div2) =
    ∑ S : Finset (Fin d),
      F (mixedArg d S.card A_div2 E_div2) *
        (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2)
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfun : (fun i : Fin d => if i ∈ S then (v i).1 • A_div2 else (v i).2 • E_div2) =
      fun i => (if i ∈ S then (v i).1 else (v i).2) • (if i ∈ S then A_div2 else E_div2) := by
    funext i; split_ifs <;> rfl
  rw [hfun, MultilinearMap.map_smul_univ, hdecomp S, smul_eq_mul]
  have hprod : ∏ i : Fin d, (if i ∈ S then (v i).1 else (v i).2) =
      (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2) := by
    rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then (v i).1 else (v i).2)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · rw [Finset.compl_eq_univ_sdiff]
      exact Finset.prod_congr rfl fun i hi => by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [hnot]
  rw [hprod]
  ring

/-- Helper: two `snapperKleimanForm`s agreeing on `constArg d (x, 1)` for all `x : ℚ` have identical
coefficient vectors `c₁ = c₂`. -/
private lemma snapperKleimanCoeffs_eq_of_constArg_rat {d : ℕ}
    (c₁ c₂ : Fin (d + 1) → ℝ)
    (heq : ∀ x : ℚ,
      snapperKleimanForm d c₁ (constArg d ((x : ℝ), 1)) =
        snapperKleimanForm d c₂ (constArg d ((x : ℝ), 1))) :
    c₁ = c₂ := by
  let P₁ : Polynomial ℝ := ∑ j : Fin (d + 1), Polynomial.C ((Nat.choose d j.1 : ℝ) * c₁ j) * Polynomial.X ^ j.1
  let P₂ : Polynomial ℝ := ∑ j : Fin (d + 1), Polynomial.C ((Nat.choose d j.1 : ℝ) * c₂ j) * Polynomial.X ^ j.1
  have hP_eval : ∀ x : ℝ,
      P₁.eval x = snapperKleimanForm d c₁ (constArg d (x, 1)) ∧
      P₂.eval x = snapperKleimanForm d c₂ (constArg d (x, 1)) := by
    intro x
    constructor <;> {
      rw [snapperKleimanForm_constArg]
      simp [P₁, P₂, Polynomial.eval_finsetSum]
    }
  have hdiff_zero : P₁ - P₂ = 0 := by
    by_contra hne
    have hinf : Set.Infinite {r : ℝ | (P₁ - P₂).IsRoot r} := by
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Rat.cast_injective (α := ℝ)))
      rintro _ ⟨q, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub,
        (hP_eval (q : ℝ)).1, (hP_eval (q : ℝ)).2, heq q, sub_self]
    have hfin : {r : ℝ | (P₁ - P₂).IsRoot r}.Finite := by
      have hsub : {r : ℝ | (P₁ - P₂).IsRoot r} ⊆ ((P₁ - P₂).roots.toFinset : Set ℝ) := by
        intro r hr
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hr
      exact ((P₁ - P₂).roots.toFinset.finite_toSet).subset hsub
    exact hinf hfin
  have hPeq : P₁ = P₂ := sub_eq_zero.mp hdiff_zero
  funext j
  have hcoeff := congrArg (fun P : Polynomial ℝ => P.coeff j.1) hPeq
  have hcoeff_calc : ∀ c : Fin (d + 1) → ℝ,
      (∑ k : Fin (d + 1), Polynomial.C ((Nat.choose d k.1 : ℝ) * c k) * Polynomial.X ^ k.1).coeff j.1 =
        (Nat.choose d j.1 : ℝ) * c j := by
    intro c
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  dsimp only [P₁, P₂] at hcoeff
  rw [hcoeff_calc c₁, hcoeff_calc c₂] at hcoeff
  have hch_ne : (Nat.choose d j.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)))
  exact mul_left_cancel₀ hch_ne hcoeff

/-- **Exact Snapper–Kleiman Basis-Change Identity (`snapperKleimanForm_geomShiftPoly`):**
Pulling `Q` back along `geomToDiv2 k₀_gen` (`(a, b) ↦ (a + k₀_gen * b, b)`) transforms
`snapperKleimanForm d` by exact composition with `geomToDiv2 k₀_gen` on ALL `d`-tuples `v`. -/
theorem snapperKleimanForm_geomShiftPoly (d k₀_gen : ℕ) (Q : MvPolynomial (Fin 2) ℚ)
    (v : Fin d → Div2) :
    snapperKleimanForm d (snapperKleimanCoeffs d (geomShiftPoly k₀_gen Q)) v =
      snapperKleimanForm d (snapperKleimanCoeffs d Q) (fun i => geomToDiv2 k₀_gen (v i)) := by
  let F : MultilinearMap ℝ (fun _ : Fin d => Div2) ℝ :=
    (snapperKleimanForm d (snapperKleimanCoeffs d Q)).compLinearMap (fun _ => geomToDiv2 k₀_gen)
  have hF_symm : ∀ (σ : Equiv.Perm (Fin d)) (w : Fin d → Div2), F (w ∘ σ) = F w := by
    intro σ w
    change snapperKleimanForm d (snapperKleimanCoeffs d Q) ((fun i => geomToDiv2 k₀_gen (w i)) ∘ σ) = _
    exact snapperKleimanForm_isSymm d _ σ _
  have hF_eq : ∀ w : Fin d → Div2,
      F w = snapperKleimanForm d (fun j => F (mixedArg d j.1 A_div2 E_div2)) w :=
    symm_multilinear_eq_snapperKleimanForm F hF_symm
  have hcoeff_eq : snapperKleimanCoeffs d (geomShiftPoly k₀_gen Q) =
      fun j => F (mixedArg d j.1 A_div2 E_div2) := by
    apply snapperKleimanCoeffs_eq_of_constArg_rat
    intro x
    rw [← hF_eq]
    have hF_val : F (constArg d ((x : ℝ), 1)) =
        snapperKleimanForm d (snapperKleimanCoeffs d Q)
          (constArg d ((((x + (k₀_gen : ℚ) * 1 : ℚ) : ℝ)), ((1 : ℚ) : ℝ))) := by
      change snapperKleimanForm d (snapperKleimanCoeffs d Q)
          (fun _ => geomToDiv2 k₀_gen ((x : ℝ), 1)) = _
      congr 1
      funext _
      ext <;> simp [geomToDiv2, constArg]
    rw [hF_val]
    have h1 := linePoly_top_coeff_eq_snapperKleiman d x 1 (geomShiftPoly k₀_gen Q)
    have h2 := linePoly_top_coeff_eq_snapperKleiman d (x + (k₀_gen : ℚ) * 1) 1 Q
    rw [linePoly_geomShiftPoly] at h1
    simpa only [Rat.cast_one] using h1.symm.trans h2
  change snapperKleimanForm d (snapperKleimanCoeffs d (geomShiftPoly k₀_gen Q)) v = F v
  rw [hF_eq v, hcoeff_eq]

/-- Specialization of `snapperKleimanForm_geomShiftPoly` to `mixedArg d r` for `(A_geom, E_geom k₀_gen)`. -/
theorem snapperKleimanForm_geomShiftPoly_mixedArg (d r k_seg k₀_gen : ℕ) (σ : ℝ)
    (Q : MvPolynomial (Fin 2) ℚ) :
    snapperKleimanForm d (snapperKleimanCoeffs d (geomShiftPoly k₀_gen Q))
      (mixedArg d r (A_div2 - (1 + σ) • E_div2) (((k_seg + k₀_gen : ℕ) : ℝ) • A_div2 - E_div2)) =
    snapperKleimanForm d (snapperKleimanCoeffs d Q)
      (mixedArg d r (A_geom - (1 + σ) • E_geom k₀_gen)
        (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
  rw [snapperKleimanForm_geomShiftPoly]
  congr 1
  funext i
  unfold mixedArg
  split_ifs
  · exact geomToDiv2_D1 k₀_gen σ
  · exact geomToDiv2_D2 k_seg k₀_gen

/-- **Monotonicity in `σ` (`mixedArg_nef_mono_sigma`):**
If `0 < σ ≤ σ'` and all mixed intersections `mixedArg d j (A_geom - (1 + σ') • E_geom k₀_gen) ((k_seg + k₀_gen) • A_geom - E_geom k₀_gen)`
are nonnegative (`j ≤ d`), then all mixed intersections for `σ` are also nonnegative. -/
theorem mixedArg_nef_mono_sigma {d k_seg k₀_gen : ℕ} {σ σ' : ℝ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ) (hσσ' : σ ≤ σ')
    (Q : MvPolynomial (Fin 2) ℚ)
    (hnef' : ∀ r ≤ d,
      0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (mixedArg d r (A_geom - (1 + σ') • E_geom k₀_gen)
          (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) :
    ∀ r ≤ d,
      0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (mixedArg d r (A_geom - (1 + σ) • E_geom k₀_gen)
          (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
  let K : ℝ := ((k_seg + k₀_gen : ℕ) : ℝ)
  have hK_gt1 : (1 : ℝ) < K := by
    have : 1 < k_seg + k₀_gen := by omega
    dsimp only [K]
    exact_mod_cast this
  have hdenom : 0 < (1 + σ') * K - 1 := by nlinarith
  let α : ℝ := ((1 + σ) * K - 1) / ((1 + σ') * K - 1)
  let β : ℝ := (σ' - σ) / ((1 + σ') * K - 1)
  have hα_nn : 0 ≤ α := div_nonneg (by nlinarith) hdenom.le
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hdenom.le
  let D₁' : Div2 := A_geom - (1 + σ') • E_geom k₀_gen
  let D₂ : Div2 := K • A_geom - E_geom k₀_gen
  have hD₁_comb : A_geom - (1 + σ) • E_geom k₀_gen = α • D₁' + β • D₂ := by
    have hne : (1 + σ') * K - 1 ≠ 0 := hdenom.ne'
    ext
    · simp only [D₁', D₂, α, β, A_geom, E_geom, A_div2, Prod.fst_sub, Prod.fst_add,
        Prod.smul_fst, smul_eq_mul, mul_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      ring
    · simp only [D₁', D₂, α, β, A_geom, E_geom, A_div2, Prod.snd_sub, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, mul_zero, zero_sub, mul_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      ring
  let I_V := snapperKleimanForm d (snapperKleimanCoeffs d Q)
  have hSymm := snapperKleimanForm_isSymm d (snapperKleimanCoeffs d Q)
  have hgen : ∀ (k₀ r₀ : ℕ), k₀ ≤ r₀ → r₀ ≤ d →
      0 ≤ I_V (fun i : Fin d =>
        if i.val < k₀ then α • D₁' + β • D₂
        else if i.val < r₀ then D₁'
        else D₂) := by
    intro k₀
    induction k₀ with
    | zero =>
      intro r₀ _ hr₀
      have hfun : (fun i : Fin d =>
          if i.val < 0 then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂) =
          mixedArg d r₀ D₁' D₂ := by funext i; simp [mixedArg]
      rw [hfun]
      exact hnef' r₀ hr₀
    | succ m ihm =>
      intro r₀ hmr₀ hr₀
      have hm_lt : m < d := lt_of_lt_of_le hmr₀ hr₀
      let im : Fin d := ⟨m, hm_lt⟩
      have hupd_m : (fun i : Fin d =>
          if i.val < m + 1 then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂) =
          Function.update
            (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂)
            im (α • D₁' + β • D₂) := by
        funext i
        by_cases hi : i = im
        · subst hi; simp [im]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ m := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < m
          · simp [hlt, show i.val < m + 1 by omega]
          · simp [hlt, show ¬ i.val < m + 1 by omega]
      rw [hupd_m, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
        MultilinearMap.map_update_smul, smul_eq_mul, smul_eq_mul]
      have ht1 : 0 ≤ I_V (Function.update
          (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂)
          im D₁') := by
        have hEq : Function.update
            (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂)
            im D₁' =
            (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂) := by
          funext i
          by_cases hi : i = im
          · subst hi; simp [im, show m < r₀ by omega]
          · rw [Function.update_of_ne hi]
        rw [hEq]
        exact ihm r₀ (by omega) hr₀
      have ht2 : 0 ≤ I_V (Function.update
          (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂)
          im D₂) := by
        let ilast : Fin d := ⟨r₀ - 1, by omega⟩
        let τ : Equiv.Perm (Fin d) := Equiv.swap im ilast
        rw [← hSymm τ]
        have hcomp :
            (Function.update
              (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ then D₁' else D₂)
              im D₂) ∘ τ =
            (fun i : Fin d => if i.val < m then α • D₁' + β • D₂ else if i.val < r₀ - 1 then D₁' else D₂) := by
          funext i
          simp only [Function.comp_apply, τ]
          by_cases him : i = im
          · subst him
            rw [Equiv.swap_apply_left]
            by_cases hsame : ilast = im
            · rw [hsame, Function.update_self]
              have hm_eq : m = r₀ - 1 := (congrArg Fin.val hsame).symm
              simp [im, hm_eq]
            · rw [Function.update_of_ne hsame]
              have hm_lt' : m < r₀ - 1 := by
                have : ilast.val ≠ im.val := fun h => hsame (Fin.ext h)
                dsimp [ilast, im] at this; omega
              simp [im, ilast, show ¬ (r₀ - 1) < m by omega, show r₀ - 1 < r₀ by omega, hm_lt']
          · by_cases hil : i = ilast
            · subst hil
              rw [Equiv.swap_apply_right, Function.update_self]
              simp [ilast, show ¬ (r₀ - 1) < m by omega]
            · rw [Equiv.swap_apply_of_ne_of_ne him hil, Function.update_of_ne him]
              have hne_il : i.val ≠ r₀ - 1 := fun h => hil (Fin.ext h)
              by_cases hlt_m : i.val < m
              · simp [hlt_m]
              · by_cases hlt_r : i.val < r₀
                · simp [hlt_m, hlt_r, show i.val < r₀ - 1 by omega]
                · simp [hlt_m, hlt_r, show ¬ i.val < r₀ - 1 by omega]
        rw [hcomp]
        exact ihm (r₀ - 1) (by omega) (by omega)
      exact add_nonneg (mul_nonneg hα_nn ht1) (mul_nonneg hβ_nn ht2)
  intro r hr
  change 0 ≤ I_V (mixedArg d r (A_geom - (1 + σ) • E_geom k₀_gen) D₂)
  rw [hD₁_comb]
  have hfinal := hgen r r le_rfl hr
  have hfun_eq : (fun i : Fin d =>
      if i.val < r then α • D₁' + β • D₂ else if i.val < r then D₁' else D₂) =
      mixedArg d r (α • D₁' + β • D₂) D₂ := by
    funext i; unfold mixedArg; split_ifs <;> rfl
  rwa [hfun_eq] at hfinal

end BasisChange

/-! ### Section 2: Curve Base Case (`projDim = 1`) in `(A_geom, E_geom k₀_gen)` -/

section CurveBaseGeom

variable {N M_gen : ℕ}

/-- **Unconditional Curve Intersection Coefficients (`curve_geom_coeffs_nonneg`):**
For any saturated bihomogeneous ideal `I_bihom` (`1 ≤ k_seg`) with `projDim = 1` and bivariate
Euler polynomial `Q`:
1. `0 ≤ snapperKleimanCoeffs 1 Q 1` (`A_geom · C ≥ 0`),
2. `0 ≤ -(snapperKleimanCoeffs 1 Q 0)` (`O(0, 1) · C ≥ 0`),
3. `snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) = (k₀_gen : ℝ) * c₁ + c₀`,
4. `snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) = c₁ - (1 + σ) * ((k₀_gen : ℝ) * c₁ + c₀)`. -/
theorem curve_geom_coeffs_nonneg {k_seg k₀_gen : ℕ} {σ : ℝ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    0 ≤ snapperKleimanCoeffs 1 Q 1 ∧
    0 ≤ -(snapperKleimanCoeffs 1 Q 0) ∧
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) =
      (k₀_gen : ℝ) * snapperKleimanCoeffs 1 Q 1 + snapperKleimanCoeffs 1 Q 0 ∧
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
        (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) =
      snapperKleimanCoeffs 1 Q 1 -
        (1 + σ) * ((k₀_gen : ℝ) * snapperKleimanCoeffs 1 Q 1 + snapperKleimanCoeffs 1 Q 0) := by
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
      push_cast; ring
    have hc₁_int : ∃ n : ℤ, (n : ℚ) = c₁ :=
      ⟨eulerChar ((projSubschemeVariety
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_X)
        (isGradedSubmodule_comap_weightedSegreEmb J_X hJX k_seg) 0).complex 0), hconstX 0⟩
    rcases hc₁_int with ⟨n, hn⟩
    have hn_nn : 0 ≤ n :=
      nonneg_of_eulerChar_projSubscheme_const _ _ 0 n (fun m' => by
        exact_mod_cast (hconstX m').trans hn.symm)
    rw [← hn]; exact_mod_cast hn_nn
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
      push_cast; ring
    have hc₀_int : ∃ n : ℤ, (n : ℚ) = -c₀ :=
      ⟨eulerChar ((projSubschemeVariety
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_Y)
        (isGradedSubmodule_comap_weightedSegreEmb J_Y hJY k_seg) 0).complex 0), hconstY 0⟩
    rcases hc₀_int with ⟨n, hn⟩
    have hn_nn : 0 ≤ n :=
      nonneg_of_eulerChar_projSubscheme_const _ _ 0 n (fun m' => by
        exact_mod_cast (hconstY m').trans hn.symm)
    rw [← hn]; exact_mod_cast hn_nn
  have hsk0 : snapperKleimanCoeffs 1 Q 0 = (c₀ : ℝ) := by simp [snapperKleimanCoeffs, c₀]
  have hsk1 : snapperKleimanCoeffs 1 Q 1 = (c₁ : ℝ) := by simp [snapperKleimanCoeffs, c₁]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsk1]; exact_mod_cast hc₁_nn
  · rw [hsk0]; exact_mod_cast hc₀_nonpos
  · rw [E_geom, snapperKleimanForm_constArg, Fin.sum_univ_two]
    simp; ring
  · have hD : A_geom - (1 + σ) • E_geom k₀_gen = (1 - (1 + σ) * (k₀_gen : ℝ), -(1 + σ)) := by
      ext <;> simp [A_geom, E_geom, A_div2]
    rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two]
    simp; ring

/-- **Vertical Curve Case in `(A_geom, E_geom k₀_gen)` (`vertical_curve_geom_base_nef`):**
For any vertical curve `C` in the exceptional fiber (`A_geom · C = 0`, `-E_geom · C > 0`),
`(A_geom - (1 + σ) • E_geom k₀_gen) · C = -(1 + σ) * (E_geom · C) > 0` unconditionally. -/
theorem vertical_curve_geom_base_nef {k₀_gen : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hc1 : snapperKleimanCoeffs 1 Q 1 = 0)
    (hc0 : snapperKleimanCoeffs 1 Q 0 < 0) :
    0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) := by
  have hD : A_geom - (1 + σ) • E_geom k₀_gen = (1 - (1 + σ) * (k₀_gen : ℝ), -(1 + σ)) := by
    ext <;> simp [A_geom, E_geom, A_div2]
  rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two, hc1]
  simp
  nlinarith

/-- **Horizontal Curve Case in `(A_geom, E_geom k₀_gen)` (`horizontal_curve_geom_base_nef_of_ineq`):**
If `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C`, then
`0 ≤ (A_geom - (1 + σ) • E_geom k₀_gen) · C`. -/
theorem horizontal_curve_geom_base_nef_of_ineq {k₀_gen : ℕ} {σ : ℝ}
    (Q : MvPolynomial (Fin 2) ℚ)
    (hineq : (1 + σ) *
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) := by
  have hE : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) =
      (k₀_gen : ℝ) * snapperKleimanCoeffs 1 Q 1 + snapperKleimanCoeffs 1 Q 0 := by
    rw [E_geom, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp; ring
  have hA : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
      snapperKleimanCoeffs 1 Q 1 := by
    rw [A_geom, A_div2, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp
  have hD : A_geom - (1 + σ) • E_geom k₀_gen = (1 - (1 + σ) * (k₀_gen : ℝ), -(1 + σ)) := by
    ext <;> simp [A_geom, E_geom, A_div2]
  rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two]
  rw [hE, hA] at hineq
  simp
  linarith

/-- **Horizontal Strict-Transform Curve Base from `ConcreteCurveChain.unconditional_concrete_curve_inequality`:**
Wires `ConcreteCurveChain.unconditional_concrete_curve_inequality` directly into the geometric
`(A_geom, E_geom k₀_gen)` basis for all `r ≤ 1`. -/
theorem horizontal_curve_geom_base_nef_of_concrete_curve
    {A B : ℂ} {m K k_seg k₀_gen : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star H_sum : ℝ}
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
    (hA_deg : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
      curveWeightedDegree Γ w₀ w)
    (hE_mult : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) =
      H_sum)
    (hcurve_ample : 0 < ((k_seg + k₀_gen : ℕ) : ℝ) * curveWeightedDegree Γ w₀ w - H_sum) :
    ∀ r ≤ 1,
      0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
        (mixedArg 1 r (A_geom - (1 + σ) • E_geom k₀_gen)
          (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
  have hineq : (1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w :=
    unconditional_concrete_curve_inequality hm hK Γ hw₀ hv₀ hθ0 hθ1 hσ hw
      hvol hmargin hsep Q_pts hQ_pts ev hvan_order hpersist_bezout hcoord_order
  intro r hr
  interval_cases r
  · rw [mixedArg_zero]
    have hE : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) =
        (k₀_gen : ℝ) * snapperKleimanCoeffs 1 Q 1 + snapperKleimanCoeffs 1 Q 0 := by
      rw [E_geom, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp; ring
    have hA : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
        snapperKleimanCoeffs 1 Q 1 := by
      rw [A_geom, A_div2, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp
    rw [ample_geom_eq_segre]
    have hD : (k_seg : ℝ) • A_div2 - E_div2 = ((k_seg : ℝ), (-1 : ℝ)) := by
      ext <;> simp [A_div2, E_div2]
    rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two]
    rw [hA] at hA_deg; rw [hE] at hE_mult
    have hcast : ((k_seg + k₀_gen : ℕ) : ℝ) = (k_seg : ℝ) + (k₀_gen : ℝ) := by push_cast; ring
    rw [hcast, ← hA_deg, ← hE_mult] at hcurve_ample
    simp
    linarith
  · rw [mixedArg_self]
    exact horizontal_curve_geom_base_nef_of_ineq Q (by rw [hA_deg, hE_mult]; exact hineq)

/-- **Period/Torsion Single-Fiber Curve Base in `(A_geom, E_geom k₀_gen)` (`horizontal_curve_geom_base_nef_period`):**
Wires `PeriodInterpolationBridge.single_fiber_curve_bound_period` directly into the geometric
`(A_geom, E_geom k₀_gen)` basis. -/
theorem horizontal_curve_geom_base_nef_period {k₀_gen : ℕ}
    {w₁ wₘ w_j d_W θ σ K H_sum : ℝ}
    (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ) (hw_j : 0 < w_j)
    (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hmargin : (1 + σ) * θ < 1)
    (hH : 0 < H_sum)
    (hsep_line : (1 + σ) * K * θ * w₁ < wₘ)
    (hdich : ((w_j / θ) * H_sum ≤ w_j * d_W) ∨
             (1 / w₁ ≤ d_W ∧ H_sum ≤ K * θ / wₘ))
    (Q : MvPolynomial (Fin 2) ℚ)
    (hA_deg : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) = d_W)
    (hE_mult : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) = H_sum) :
    0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) := by
  have hineq := single_fiber_curve_bound_period hw₁ hwₘ hw_j hθ hσ hmargin hH hsep_line hdich
  exact horizontal_curve_geom_base_nef_of_ineq Q (by rw [hA_deg, hE_mult]; exact hineq.le)

/-- **Unified Vertical/Horizontal Curve Base Dichotomy (`curve_geom_base_nef_dichotomy`):**
For any curve `I_bihom ∈ MemBlowupBihom gens k_seg` (`projDim = 1`) with bivariate Euler polynomial `Q`:
- If `A_geom · C = 0` (vertical curve in the exceptional fiber), ampleness of `O(k_seg, 1)` forces
  `-E_geom · C > 0`, so `(A_geom - (1 + σ) • E_geom k₀_gen) · C > 0` AUTOMATICALLY.
- If `A_geom · C > 0` (horizontal strict-transform curve), the curve inequality
  `(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` yields `0 ≤ (A_geom - (1 + σ) • E_geom k₀_gen) · C`. -/
theorem curve_geom_base_nef_dichotomy {k_seg k₀_gen : ℕ} {σ : ℝ}
    (hk_seg : 1 ≤ k_seg) (hσ : 0 < σ)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hhoriz :
      0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
      (1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
        snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
      (constArg 1 (A_geom - (1 + σ) • E_geom k₀_gen)) := by
  have hcoeffs := curve_geom_coeffs_nonneg (k₀_gen := k₀_gen) (σ := σ) hk_seg I_bihom hMem.1 hMem.2.1 hdim1 Q hQ
  have hA_eq : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
      snapperKleimanCoeffs 1 Q 1 := by
    rw [A_geom, A_div2, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp
  rcases eq_or_lt_of_le hcoeffs.1 with hc1_zero | hc1_pos
  · -- Vertical curve (`A_geom · C = 0`): ampleness of `(k_seg, -1)` forces `c₀ < 0`.
    let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
    rcases bivariate_snapper_kleiman_poly I_proj
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg)
      hMem.2.2.2 (memBlowupBihom_no_irrel hMem) k_seg
      (fun a b => bihomEulerChar hk_seg I_bihom hMem.1 a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hMem.1 i j hij a b)
      (fun m' => by
        rw [neg_neg, mul_comm (k_seg : ℤ) m']
        exact bihomEulerChar_segre_eq hk_seg I_bihom hMem.1 _ m') with
      ⟨Q', _, hQ'_eval, hQ'_ample⟩
    have hQ_eq : Q = Q' := by
      apply sub_eq_zero.mp
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
    rw [hdim1, ← hQ_eq] at hQ'_ample
    have hD : (k_seg : ℝ) • A_div2 - E_div2 = ((k_seg : ℝ), (-1 : ℝ)) := by
      ext <;> simp [A_div2, E_div2]
    rw [hD, snapperKleimanForm_constArg, Fin.sum_univ_two, ← hc1_zero] at hQ'_ample
    simp at hQ'_ample
    exact (vertical_curve_geom_base_nef hσ Q hc1_zero.symm (by linarith)).le
  · -- Horizontal curve (`A_geom · C > 0`): apply `hhoriz`.
    exact horizontal_curve_geom_base_nef_of_ineq Q (hhoriz (by rw [hA_eq]; exact hc1_pos))

end CurveBaseGeom

/-! ### Section 3: Saturated Hyperplane/Ray Lifting & Complete Discharge of `hnef` -/

section KleimanLiftGeom

variable {N M_gen : ℕ}

/-- **Unconditional Saturated Ample Hyperplane-Section Step (`bihom_geom_hyperplane_ample_step`):**
For any `I_bihom ∈ MemBlowupBihom gens k_seg` (`1 ≤ k_seg`) with `projDim = d' + 1` (`1 ≤ d'`),
constructs a saturated ample hyperplane section `J_sat ∈ MemBlowupBihom gens k_seg` with
`projDim = d'` and exact Euler-characteristic shift along `((k_seg + k₀_gen) • A_geom - E_geom k₀_gen) = (k_seg, -1)`. -/
theorem bihom_geom_hyperplane_ample_step {k_seg d' : ℕ} (hk_seg : 1 ≤ k_seg) (hd' : 1 ≤ d')
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1) :
    ∃ (m' : ℕ) (J_sat : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_sat),
      1 ≤ m' ∧
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat) = d' ∧
      ∀ a b : ℤ,
        bihomEulerChar hk_seg J_sat hJMem.1 a (-b) =
          bihomEulerChar hk_seg I_bihom hMem.1 a (-b) -
            bihomEulerChar hk_seg I_bihom hMem.1 (a - (m' : ℤ) * (k_seg : ℤ)) (-(b + (m' : ℤ))) := by
  rcases bihom_hyperplane_ample hk_seg hd' I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim with
    ⟨m', s, hs_hom, hm', hJ0_bihom, hcomap0, hdim0, hshift0⟩
  let J_sat := bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen k_seg s})
  have hJ_comap : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat =
      satIdeal (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) := by
    rw [comap_bihomSatIdeal_eq_satIdeal, hcomap0]
  have hJ0_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ (weightedSegreDim N M_gen k_seg))
      (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) :=
    hcomap0 ▸ isGradedSubmodule_comap_weightedSegreEmb _ hJ0_bihom k_seg
  have hJ0_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s} ≠ ⊤ := by
    intro htop
    have hle : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s} ≤
        irrelIdeal (weightedSegreDim N M_gen k_seg) :=
      sup_le (homogeneous_le_irrelIdeal
          (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg) hMem.2.2.2)
        ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal hm' hs_hom))
    exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  have hJ0_hpos : 1 ≤ (irrelQuotIdeal
      (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height := by
    by_contra hlt
    push Not at hlt
    have h0 : (irrelQuotIdeal
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height = 0 := by
      cases hh : (irrelQuotIdeal
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height with
      | top => rw [hh] at hlt; simp at hlt
      | coe n =>
        rw [hh] at hlt
        have hn : n = 0 := by
          have : (n : ℕ∞) < 1 := hlt
          norm_cast at this
          omega
        subst hn; rfl
    have hdim_zero : projDim
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) = 0 := by
      unfold projDim; rw [h0]; simp
    omega
  have hJ_dim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat) = d' :=
    (congrArg projDim hJ_comap).trans ((projDim_satIdeal hJ0_hom hJ0_proper hJ0_hpos).trans hdim0)
  have hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat ≠ ⊤ := by
    intro htop
    have h0 : projDim (⊤ : Ideal (PolyRing ℂ (weightedSegreDim N M_gen k_seg))) = 0 := by
      unfold projDim
      have : Subsingleton (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ (⊤ : Ideal _)) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      simp
    rw [htop, h0] at hJ_dim
    omega
  have hJMem : MemBlowupBihom gens k_seg J_sat :=
    memBlowupBihom_closed_sat_hyp hMem s hs_hom hJ_proper
  refine ⟨m', J_sat, hJMem, hm', hJ_dim, fun a b => ?_⟩
  rw [bihomEulerChar_bihomSatIdeal_eq hk_seg _ hJ0_bihom a (-b), hshift0 a b]

/-- **Unconditional Saturated Positive-First-Coordinate Ray Section (`bihom_geom_ray_section_of_pos_first`):**
Whenever `0 < 1 - (1 + σ) * k₀_gen + t * k_seg` (so both cleared-denominator ray coordinates
`p₀, q₀` are positive integers), constructs a saturated bihomogeneous ray section
`J_bihom ∈ MemBlowupBihom gens k_seg` of exact dimension `d'` via `L_X ^ p₀ * L_Y ^ q₀` and
`CurveBaseBlowup.memBlowupBihom_closed_ray`. -/
theorem bihom_geom_ray_section_of_pos_first {k_seg k₀_gen d' : ℕ} {σ t : ℚ}
    (hk_seg : 1 ≤ k_seg) (hσ : 0 < σ) (ht : 0 < t)
    (hfirst_pos : 0 < 1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ))
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1)
    (Q_I : MvPolynomial (Fin 2) ℚ) (hQ_deg : Q_I.totalDegree ≤ d' + 1)
    (hQ_eval : ∀ a b : ℤ,
      (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I)
    (hpos : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
      (constArg (d' + 1)
        ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
          (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)))) :
    ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
      1 ≤ m' ∧
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d' ∧
      ∀ a b : ℤ,
        (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I -
            MvPolynomial.eval
              ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q_I := by
  let m' : ℕ := t.den * σ.den
  have hm'_pos : 1 ≤ m' := Nat.mul_pos t.pos σ.pos
  have ht_eq : (t.den : ℚ) * t = (t.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
  have hσ_eq : (σ.den : ℚ) * σ = (σ.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
  have hp_int : ∃ pZ : ℤ, (pZ : ℚ) = (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)) := by
    refine ⟨(m' : ℤ) - ((m' : ℤ) + (t.den : ℤ) * σ.num) * (k₀_gen : ℤ) +
      (σ.den : ℤ) * t.num * (k_seg : ℤ), ?_⟩
    push_cast [m']
    linear_combination (t.den : ℚ) * (k₀_gen : ℚ) * hσ_eq - (σ.den : ℚ) * (k_seg : ℚ) * ht_eq
  have hq_int : ∃ qZ : ℤ, (qZ : ℚ) = (m' : ℚ) * (1 + σ + t) := by
    refine ⟨(m' : ℤ) + (t.den : ℤ) * σ.num + (σ.den : ℤ) * t.num, ?_⟩
    push_cast [m']
    linear_combination -(t.den : ℚ) * hσ_eq - (σ.den : ℚ) * ht_eq
  rcases hp_int with ⟨pZ, hpZ⟩
  rcases hq_int with ⟨qZ, hqZ⟩
  have hpZ_pos : 1 ≤ pZ := by
    have h1 : (0 : ℚ) < (pZ : ℚ) := by rw [hpZ]; exact mul_pos (by exact_mod_cast hm'_pos) hfirst_pos
    have : (0 : ℤ) < pZ := by exact_mod_cast h1
    omega
  have hqZ_pos : 1 ≤ qZ := by
    have h1 : (0 : ℚ) < (qZ : ℚ) := by rw [hqZ]; exact mul_pos (by exact_mod_cast hm'_pos) (by linarith)
    have : (0 : ℤ) < qZ := by exact_mod_cast h1
    omega
  let p₀ : ℕ := pZ.toNat
  let q₀ : ℕ := qZ.toNat
  have hp₀_eq : (p₀ : ℚ) = (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)) := by
    have hcast : ((p₀ : ℕ) : ℚ) = (pZ : ℚ) := by
      have : (p₀ : ℤ) = pZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, hpZ]
  have hq₀_eq : (q₀ : ℚ) = (m' : ℚ) * (1 + σ + t) := by
    have hcast : ((q₀ : ℕ) : ℚ) = (qZ : ℚ) := by
      have : (q₀ : ℤ) = qZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, hqZ]
  rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hMem.2.1] at hLX_nzd hLY_nzd
  let F : BihomRing N M_gen := L_X ^ p₀ * L_Y ^ q₀
  have hF_bihom : IsBihomogeneous F p₀ q₀ := by
    have h1 := hLX_bihom.pow p₀
    have h2 := hLY_bihom.pow q₀
    simpa [Nat.mul_one, Nat.mul_zero] using h1.mul h2
  have hF_nzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0 := by
    intro x hx
    dsimp only [F] at hx
    rw [map_mul, mul_assoc] at hx
    have hpowX : ∀ (r : ℕ) (z : BihomRing N M_gen ⧸ I_bihom),
        Ideal.Quotient.mk I_bihom (L_X ^ r) * z = 0 → z = 0 := by
      intro r; induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLX_nzd _ hz)
    have hpowY : ∀ (r : ℕ) (z : BihomRing N M_gen ⧸ I_bihom),
        Ideal.Quotient.mk I_bihom (L_Y ^ r) * z = 0 → z = 0 := by
      intro r; induction r with
      | zero => intro z hz; simpa using hz
      | succ r' ihr =>
        intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
        exact ihr z (hLY_nzd _ hz)
    exact hpowY q₀ x (hpowX p₀ _ hx)
  let J₀ := I_bihom ⊔ Ideal.span {F}
  let hJ₀ := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hF_bihom
  let J_bihom := bihomSatIdeal k_seg J₀
  let hJ := bihomSatIdeal_isBihomogeneousIdeal k_seg J₀ hJ₀
  let J_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom
  have hshift : ∀ a b : ℤ,
      (bihomEulerChar hk_seg J_bihom hJ a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I -
          MvPolynomial.eval
            ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
              (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q_I := by
    intro a b
    rw [bihomEulerChar_bihomSatIdeal_eq hk_seg J₀ hJ₀ a (-b),
      bihomEulerChar_sub_of_nzd hk_seg I_bihom hMem.1 F hF_bihom hF_nzd a (-b)]
    push_cast
    rw [hQ_eval a b]
    have hq_arg : -b - (q₀ : ℤ) = -(b + (q₀ : ℤ)) := by ring
    rw [hq_arg, hQ_eval (a - (p₀ : ℤ)) (b + (q₀ : ℤ))]
    congr 1
    refine congrArg (fun v => MvPolynomial.eval v Q_I) ?_
    ext idx; fin_cases idx
    · simp [hp₀_eq]
    · simp [hq₀_eq]; ring
  rcases exists_bivariate_poly_of_diff_vanish (projDim J_proj)
    (fun a b => bihomEulerChar hk_seg J_bihom hJ a (-b))
    (fun i j hij a b => bihomChi_diff_vanish hk_seg J_bihom hJ i j hij a b) with
    ⟨Q_J, hQJ_deg, hQJ_eval⟩
  let D_ray : Div2 :=
    (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
      (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)
  have hQJ_pos : 0 < snapperKleimanForm d' (snapperKleimanCoeffs d' Q_J) (constArg d' D_ray) := by
    have hsk := snapperKleimanForm_hyperplane_section d'
      ((m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)))
      ((m' : ℚ) * (-(1 + σ) - t)) Q_I Q_J hQ_deg
      (fun a b => by rw [← hQJ_eval a b, hshift a b]) (constArg d' D_ray)
    rw [hsk]
    have hsnoc : Fin.snoc (constArg d' D_ray)
        ((((m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)) : ℚ) : ℝ),
         (((m' : ℚ) * (-(1 + σ) - t) : ℚ) : ℝ)) =
        Function.update (constArg (d' + 1) D_ray) (Fin.last d') ((m' : ℝ) • D_ray) := by
      ext idx
      · by_cases hlast : idx = Fin.last d'
        · subst hlast
          simp only [Fin.snoc_last, Function.update_self, D_ray, A_geom, E_geom, A_div2,
            Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, mul_one]
          push_cast; ring
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
          simp [Fin.snoc_castSucc, constArg]
      · by_cases hlast : idx = Fin.last d'
        · subst hlast
          simp only [Fin.snoc_last, Function.update_self, D_ray, A_geom, E_geom, A_div2,
            Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul, mul_zero, zero_sub, mul_one]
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
      have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈ J_proj := by rw [htop]; trivial
      simpa [J_proj] using h1
    have hQJ_zero : Q_J = 0 := by
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [← hQJ_eval a b, bihomEulerChar_eq_zero_of_eq_top hk_seg J_bihom hJ hJ_bihom_top a (-b)]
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
  -- Upper bound `projDim J_proj ≤ d'` via `P_s ^ (max p₀ q₀) ∈ J_proj` and `height_irrelQuotIdeal_le_of_prime_le`.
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
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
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
    have hLY0 : Ideal.Quotient.mk I_bihom L_Y *
        Ideal.Quotient.mk I_bihom (weightedSegreEmb N M_gen k_seg A) = 0 := by
      have hpow_nzd : ∀ (r : ℕ) (z : BihomRing N M_gen ⧸ I_bihom),
          Ideal.Quotient.mk I_bihom (L_X ^ r) * z = 0 → z = 0 := by
        intro r; induction r with
        | zero => intro z hz; simpa using hz
        | succ r' ihr =>
          intro z hz; rw [pow_succ', map_mul, mul_assoc] at hz
          exact ihr z (hLX_nzd _ hz)
      rw [map_mul, mul_assoc] at hmul0
      exact hpow_nzd k_seg _ hmul0
    change weightedSegreEmb N M_gen k_seg A ∈ I_bihom
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (hLY_nzd _ hLY0)
  have hdrop : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat + 1 =
      (irrelQuotIdeal I_proj).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg)
      hMem.2.2.2 le_rfl hPs_hom hPs_nzd
  have hPs_pow_mem : P_s ^ (max p₀ q₀) ∈ J_proj := by
    change weightedSegreEmb N M_gen k_seg (P_s ^ (max p₀ q₀)) ∈ J_bihom
    apply le_bihomSatIdeal k_seg J₀
    apply Ideal.mem_sup_right
    rw [Ideal.mem_span_singleton]
    have h1 : p₀ ≤ max p₀ q₀ * k_seg := by
      have hm : max p₀ q₀ * 1 ≤ max p₀ q₀ * k_seg := Nat.mul_le_mul_left _ hk_seg
      have hp : p₀ ≤ max p₀ q₀ := le_max_left p₀ q₀
      omega
    have h2 : q₀ ≤ max p₀ q₀ := le_max_right p₀ q₀
    refine ⟨L_X ^ (max p₀ q₀ * k_seg - p₀) * L_Y ^ (max p₀ q₀ - q₀), ?_⟩
    rw [map_pow, hφPs, mul_pow, ← pow_mul]
    dsimp only [F]
    have hmulX : L_X ^ (k_seg * max p₀ q₀) = L_X ^ p₀ * L_X ^ (max p₀ q₀ * k_seg - p₀) := by
      rw [← pow_add, mul_comm k_seg (max p₀ q₀), Nat.add_sub_cancel' h1]
    have hmulY : L_Y ^ (max p₀ q₀) = L_Y ^ q₀ * L_Y ^ (max p₀ q₀ - q₀) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hmulX, hmulY]; ring
  have hPs_le : I_proj ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg) hMem.2.2.2)
      ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
  have hht_J_le : (irrelQuotIdeal J_proj).height ≤
      (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height := by
    have hJ_le : J_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
      homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb J_bihom hJ k_seg) hJ_proper
    apply height_irrelQuotIdeal_le_of_prime_le hPs_le hJ_le
    intro Q hQ hJQ
    refine sup_le (le_trans (Ideal.comap_mono (le_trans le_sup_left (le_bihomSatIdeal k_seg J₀))) hJQ) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hQ.mem_of_pow_mem (max p₀ q₀) (hJQ hPs_pow_mem)
  have hJ_dim_le : projDim J_proj ≤ d' := by
    have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) =
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).IsPrime :=
      (irrelQuotIdeal_isMaximal hPs_le).isPrime
    have hPs_fin : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height ≠ ⊤ := by
      have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ (I_proj ⊔ Ideal.span {P_s})) ≤
          ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
      have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime
        (I := irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s}))).trans hR_le
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
    have hJ_fin : (irrelQuotIdeal J_proj).height ≠ ⊤ :=
      ne_top_of_le_ne_top hPs_fin hht_J_le
    have htoNat_le : (irrelQuotIdeal J_proj).height.toNat ≤
        (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat := by
      rw [← ENat.natCast_toNat hJ_fin, ← ENat.natCast_toNat hPs_fin] at hht_J_le
      exact_mod_cast hht_J_le
    have hdimI : (irrelQuotIdeal I_proj).height.toNat - 1 = d' + 1 := hdim
    change (irrelQuotIdeal J_proj).height.toNat - 1 ≤ d'
    omega
  have hJ_dim : projDim J_proj = d' := le_antisymm hJ_dim_le hd'_le
  have hJMem : MemBlowupBihom gens k_seg J_bihom :=
    memBlowupBihom_closed_ray J_bihom hJ (bihomSatIdeal_idem k_seg J₀)
      ((hMem.2.2.1.trans le_sup_left).trans (le_bihomSatIdeal k_seg J₀)) hJ_proper
  exact ⟨m', J_bihom, hJMem, hm'_pos, hJ_dim, hshift⟩

/-- **Geometric-Basis Wrapper Around `SnapperKleimanBlowup.kleiman_mixed_intersection_nonneg`:**
Applies `SnapperKleimanBlowup.kleiman_mixed_intersection_nonneg` directly in the pulled-back
`geomShiftPoly k₀_gen` basis and transfers the conclusion back to `(A_geom, E_geom k₀_gen)` via
`snapperKleimanForm_geomShiftPoly_mixedArg`. -/
theorem kleiman_mixed_intersection_nonneg_geom {N' k_seg k₀_gen : ℕ} {σ : ℚ}
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (Q : Ideal (PolyRing ℂ N') → MvPolynomial (Fin 2) ℚ)
    (hQ_deg : ∀ I, MemIdeal I → 1 ≤ projDim I → (Q I).totalDegree ≤ projDim I)
    (hample : ∀ I, MemIdeal I → 1 ≤ projDim I →
      0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I))
        (constArg (projDim I) (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)))
    (hcurve_base : ∀ I, MemIdeal I → projDim I = 1 →
      0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 (Q I))
        (constArg 1 (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)))
    (hhyperplane_ample : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∃ (m' : ℕ) (s : PolyRing ℂ N'), 1 ≤ m' ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        projDim (I ⊔ Ideal.span {s}) = d' ∧
        ∀ a b : ℤ,
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (I ⊔ Ideal.span {s})) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q I) -
              MvPolynomial.eval ![(a : ℚ) - (m' : ℚ) * (k_seg : ℚ), (b : ℚ) - (-(m' : ℚ))] (Q I))
    (hray_section : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∀ t : ℚ, 0 < t →
        0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
          (constArg (d' + 1)
            ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
              (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) →
        ∃ (m' : ℕ) (J : Ideal (PolyRing ℂ N')), 1 ≤ m' ∧
          MemIdeal J ∧ projDim J = d' ∧
          ∀ a b : ℤ,
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q J) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q I) -
                MvPolynomial.eval
                  ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                    (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] (Q I)) :
    ∀ (I : Ideal (PolyRing ℂ N')), MemIdeal I → 1 ≤ projDim I →
      ∀ r ≤ projDim I,
        0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I))
          (mixedArg (projDim I) r (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
            (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
  let Q_shift : Ideal (PolyRing ℂ N') → MvPolynomial (Fin 2) ℚ := fun I => geomShiftPoly k₀_gen (Q I)
  have hmain := kleiman_mixed_intersection_nonneg
    (k₀ := ((k_seg + k₀_gen : ℕ) : ℚ)) (σ := σ) MemIdeal Q_shift
    (fun I hMem hd => (geomShiftPoly_totalDegree_le k₀_gen (Q I)).trans (hQ_deg I hMem hd))
    (fun I hMem hd => by
      have h1 := snapperKleimanForm_geomShiftPoly (projDim I) k₀_gen (Q I)
        (constArg (projDim I) ((((k_seg + k₀_gen : ℕ) : ℚ) : ℝ) • A_div2 - E_div2))
      have hconst : (fun i : Fin (projDim I) =>
          geomToDiv2 k₀_gen (constArg (projDim I) ((((k_seg + k₀_gen : ℕ) : ℚ) : ℝ) • A_div2 - E_div2) i)) =
          constArg (projDim I) (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen) := by
        funext _; simpa only [constArg, Rat.cast_natCast] using geomToDiv2_D2 k_seg k₀_gen
      dsimp only [Q_shift]
      rw [h1, hconst]
      exact hample I hMem hd)
    (fun I hMem hdim1 => by
      have h1 := snapperKleimanForm_geomShiftPoly 1 k₀_gen (Q I)
        (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2))
      have hconst : (fun i : Fin 1 =>
          geomToDiv2 k₀_gen (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2) i)) =
          constArg 1 (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) := by
        funext _; exact geomToDiv2_D1 k₀_gen (σ : ℝ)
      dsimp only [Q_shift]
      rw [h1, hconst]
      exact hcurve_base I hMem hdim1)
    (fun I hMem d' hd' hdim => by
      rcases hhyperplane_ample I hMem hd' hdim with ⟨m', s, hm', hJ_mem, hJ_dim, hJ_eval⟩
      refine ⟨m', s, hm', hJ_mem, hJ_dim, fun a b => ?_⟩
      dsimp only [Q_shift]
      rw [geomShiftPoly_eval, geomShiftPoly_eval, geomShiftPoly_eval]
      have h1 := hJ_eval (a + (k₀_gen : ℤ) * b) b
      push_cast at h1 ⊢
      rw [h1]
      congr 1
      refine congrArg (fun v => MvPolynomial.eval v (Q I)) ?_
      ext idx; fin_cases idx
      · simp; ring
      · simp)
    (fun I hMem d' hd' hdim t ht hpos => by
      have hpos_geom : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
          (constArg (d' + 1)
            ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
              (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) := by
        have h1 := snapperKleimanForm_geomShiftPoly (d' + 1) k₀_gen (Q I)
          (constArg (d' + 1)
            ((A_div2 - (1 + (σ : ℝ)) • E_div2) +
              (t : ℝ) • ((((k_seg + k₀_gen : ℕ) : ℚ) : ℝ) • A_div2 - E_div2)))
        have hconst : (fun i : Fin (d' + 1) =>
            geomToDiv2 k₀_gen
              (constArg (d' + 1) ((A_div2 - (1 + (σ : ℝ)) • E_div2) +
                (t : ℝ) • ((((k_seg + k₀_gen : ℕ) : ℚ) : ℝ) • A_div2 - E_div2)) i)) =
            constArg (d' + 1)
              ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
                (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
          funext _; simpa only [constArg, Rat.cast_natCast] using geomToDiv2_ray k_seg k₀_gen (σ : ℝ) (t : ℝ)
        dsimp only [Q_shift] at hpos
        rw [h1, hconst] at hpos
        exact hpos
      rcases hray_section I hMem hd' hdim t ht hpos_geom with ⟨m', J, hm', hJ_mem, hJ_dim, hJ_eval⟩
      refine ⟨m', J, hm', hJ_mem, hJ_dim, fun a b => ?_⟩
      dsimp only [Q_shift]
      rw [geomShiftPoly_eval, geomShiftPoly_eval, geomShiftPoly_eval]
      have h1 := hJ_eval (a + (k₀_gen : ℤ) * b) b
      push_cast at h1 ⊢
      rw [h1]
      congr 1
      refine congrArg (fun v => MvPolynomial.eval v (Q I)) ?_
      ext idx; fin_cases idx
      · simp; ring
      · simp)
  intro I hMem hd r hr
  have h1 := hmain I hMem hd r hr
  simpa only [Q_shift, Rat.cast_natCast, snapperKleimanForm_geomShiftPoly_mixedArg] using h1

/-- **Complete Kleiman Lifting on `MemBlowupBihom gens k_seg` (`bivariate_curve_nef_lift`):**
Lifts the curve base case (`projDim = 1`, via vertical curves + horizontal curve inequality)
to ALL dimensions `d ≥ 1` on `MemBlowupBihom gens k_seg`, using:
- `bihom_geom_hyperplane_ample_step` (`r ≤ d'`, unconditionally!),
- `bihom_geom_ray_section_of_pos_first` (positive first-coordinate rays, unconditionally!),
- `hneg_ray_section` (negative first-coordinate rays `1 - (1 + σ) * k₀_gen + t * k_seg ≤ 0` on
  `MemBlowupBihom gens k_seg`),
- `SnapperKleimanBlowup.kleiman_top_self_intersection_nonneg` (`r = d' + 1`),
discharging the EXACT `hnef` hypothesis of `BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`
(lines 2587–2599)! -/
theorem bivariate_curve_nef_lift {k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg) (hσ : 0 < σ)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    -- Horizontal curve base inequality (`A_geom · C > 0 → (1 + σ) * (E_geom · C) ≤ A_geom · C`;
    -- vertical curves `A_geom · C = 0` are discharged unconditionally inside the proof):
    (hcurve_horiz : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (σ : ℝ)) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    -- Saturated effective ray section in the negative-first-coordinate regime
    -- `1 - (1 + σ) * k₀_gen + t * k_seg ≤ 0` (the positive regime is discharged unconditionally
    -- by `bihom_geom_ray_section_of_pos_first`):
    (hneg_ray_section : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d' : ℕ}, 1 ≤ d' →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ t : ℚ, 0 < t →
          1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ) ≤ 0 →
          0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
            (constArg (d' + 1)
              ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
                (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) →
          ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
            1 ≤ m' ∧
            projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d' ∧
            ∀ a b : ℤ,
              (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                  MvPolynomial.eval
                    ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                      (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q) :
    ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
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
              (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
              (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
  let D₁ : Div2 := A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen
  let D₂ : Div2 := ((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen
  have hexQ : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
      ∃ Q : MvPolynomial (Fin 2) ℚ,
        Q.totalDegree ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) ∧
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
        0 < snapperKleimanForm
          (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
          (snapperKleimanCoeffs
            (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
          (constArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) D₂) := by
    intro I_bihom hMem _
    let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
    rcases bivariate_snapper_kleiman_poly I_proj
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg)
      hMem.2.2.2 (memBlowupBihom_no_irrel hMem) k_seg
      (fun a b => bihomEulerChar hk_seg I_bihom hMem.1 a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hMem.1 i j hij a b)
      (fun m' => by
        rw [neg_neg, mul_comm (k_seg : ℤ) m']
        exact bihomEulerChar_segre_eq hk_seg I_bihom hMem.1 _ m') with
      ⟨Q, hQ_deg, hQ_eval, hQ_pos⟩
    refine ⟨Q, hQ_deg, hQ_eval, ?_⟩
    dsimp only [D₂]
    rw [ample_geom_eq_segre]
    exact hQ_pos
  have hind : ∀ (d : ℕ), 1 ≤ d →
      ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
        projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d →
        ∀ Q : MvPolynomial (Fin 2) ℚ,
          (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
          ∀ r ≤ d,
            0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d r D₁ D₂) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      intro I_bihom hMem hdim1 Q hQ r hr
      rcases hexQ I_bihom hMem (by omega) with ⟨Q', _, hQ'_eval, hQ'_pos⟩
      have hQ_eq : Q = Q' := by
        apply sub_eq_zero.mp
        apply mvPoly2_eq_zero_of_eval_int
        intro a b
        rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
      interval_cases r
      · rw [mixedArg_zero, hQ_eq]
        rw [hdim1] at hQ'_pos
        exact hQ'_pos.le
      · rw [mixedArg_self]
        exact curve_geom_base_nef_dichotomy hk_seg (by exact_mod_cast hσ) gens I_bihom hMem hdim1 Q hQ
          (hcurve_horiz I_bihom hMem hdim1 Q hQ)
    | succ d' hd' ih =>
      intro I_bihom hMem hdim Q hQ
      rcases hexQ I_bihom hMem (by omega) with ⟨Q', hQ'_deg, hQ'_eval, hQ'_pos⟩
      have hQ_eq : Q = Q' := by
        apply sub_eq_zero.mp
        apply mvPoly2_eq_zero_of_eval_int
        intro a b
        rw [map_sub, ← hQ a b, hQ'_eval a b, sub_self]
      have hQ_deg : Q.totalDegree ≤ d' + 1 := by rw [hQ_eq, ← hdim]; exact hQ'_deg
      have hQ_pos : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
          (constArg (d' + 1) D₂) := by rw [hQ_eq, ← hdim]; exact hQ'_pos
      -- Step 1: `r ≤ d'` via unconditional saturated ample hyperplane section.
      have hless : ∀ r ≤ d',
          0 ≤ snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
            (mixedArg (d' + 1) r D₁ D₂) := by
        rcases bihom_geom_hyperplane_ample_step hk_seg hd' gens I_bihom hMem hdim with
          ⟨m', J_sat, hJMem, hm', hJ_dim, hJ_shift⟩
        rcases hexQ J_sat hJMem (by omega) with ⟨Q_J, _, hQJ_eval, _⟩
        have hQJ_shift : ∀ a b : ℤ,
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                MvPolynomial.eval ![(a : ℚ) - (m' : ℚ) * (k_seg : ℚ), (b : ℚ) - (-(m' : ℚ))] Q := by
          intro a b
          rw [← hQJ_eval a b, hJ_shift a b]
          push_cast
          rw [hQ a b,
            show (b : ℚ) - -(m' : ℚ) = ((b + (m' : ℤ) : ℤ) : ℚ) by push_cast; ring,
            show (a : ℚ) - (m' : ℚ) * (k_seg : ℚ) = ((a - (m' : ℤ) * (k_seg : ℤ) : ℤ) : ℚ) by push_cast; ring,
            ← hQ (a - (m' : ℤ) * (k_seg : ℤ)) (b + (m' : ℤ))]
        intro r hr
        have hih_r := ih J_sat hJMem hJ_dim Q_J hQJ_eval r hr
        have hsk := snapperKleimanForm_hyperplane_section d' ((m' : ℚ) * (k_seg : ℚ)) (-(m' : ℚ))
          Q Q_J hQ_deg hQJ_shift (mixedArg d' r D₁ D₂)
        rw [hsk] at hih_r
        have hsnoc : Fin.snoc (mixedArg d' r D₁ D₂)
            ((((m' : ℚ) * (k_seg : ℚ) : ℚ) : ℝ), (((-(m' : ℚ)) : ℚ) : ℝ)) =
            Function.update (mixedArg (d' + 1) r D₁ D₂) (Fin.last d') ((m' : ℝ) • D₂) := by
          rw [← mixedArg_snoc d' r hr]
          ext idx
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₂, A_geom, E_geom, A_div2,
                Prod.smul_fst, Prod.fst_sub, smul_eq_mul, mul_one]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc]
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₂, A_geom, E_geom, A_div2,
                Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mul_zero, zero_sub]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc]
        rw [hsnoc, MultilinearMap.map_update_smul] at hih_r
        have hupd : Function.update (mixedArg (d' + 1) r D₁ D₂) (Fin.last d') D₂ =
            mixedArg (d' + 1) r D₁ D₂ := by
          funext idx
          by_cases hlast : idx = Fin.last d'
          · subst hlast; simp [mixedArg, Fin.last, not_lt.mpr hr]
          · rw [Function.update_of_ne hlast]
        rw [hupd] at hih_r
        exact nonneg_of_mul_nonneg_right hih_r (by exact_mod_cast hm')
      -- Step 2: `r = d' + 1` via `kleiman_top_self_intersection_nonneg` + ray sections.
      intro r hr
      by_cases hrd' : r ≤ d'
      · exact hless r hrd'
      · have hr_eq : r = d' + 1 := by omega
        subst hr_eq
        rw [mixedArg_self]
        apply kleiman_top_self_intersection_nonneg (d := d' + 1) (by omega)
          (snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q))
          (snapperKleimanForm_isSymm (d' + 1) _) (D₁ := D₁) (D₂ := D₂)
          (fun j hj => hless j (by omega)) hQ_pos
        intro t ht hpos_t
        have hray_ex :
            ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
              1 ≤ m' ∧
              projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d' ∧
              ∀ a b : ℤ,
                (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
                  MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                    MvPolynomial.eval
                      ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                        (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q := by
          by_cases hpos_first : 0 < 1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)
          · exact bihom_geom_ray_section_of_pos_first hk_seg hσ ht hpos_first gens I_bihom hMem hdim
              Q hQ_deg hQ hpos_t
          · exact hneg_ray_section I_bihom hMem hd' hdim Q hQ t ht (not_lt.mp hpos_first) hpos_t
        rcases hray_ex with ⟨m', J_bihom, hJMem, hm'_pos, hJ_dim, hJ_shift⟩
        rcases hexQ J_bihom hJMem (by omega) with ⟨Q_J, _, hQJ_eval, _⟩
        have hQJ_shift : ∀ a b : ℤ,
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                MvPolynomial.eval
                  ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                    (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q := by
          intro a b
          rw [← hQJ_eval a b, hJ_shift a b]
        have hih_top := ih J_bihom hJMem hJ_dim Q_J hQJ_eval d' le_rfl
        have hsk := snapperKleimanForm_hyperplane_section d'
          ((m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)))
          ((m' : ℚ) * (-(1 + σ) - t)) Q Q_J hQ_deg hQJ_shift (constArg d' D₁)
        rw [mixedArg_self, hsk] at hih_top
        have hsnoc : Fin.snoc (constArg d' D₁)
            ((((m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)) : ℚ) : ℝ),
             (((m' : ℚ) * (-(1 + σ) - t) : ℚ) : ℝ)) =
            Function.update (constArg (d' + 1) D₁) (Fin.last d')
              ((m' : ℝ) • (D₁ + (t : ℝ) • D₂)) := by
          ext idx
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₁, D₂, A_geom, E_geom, A_div2,
                Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, mul_one]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc, constArg]
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₁, D₂, A_geom, E_geom, A_div2,
                Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul, mul_zero, zero_sub, mul_one]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc, constArg]
        rw [hsnoc, MultilinearMap.map_update_smul, MultilinearMap.map_update_add,
          MultilinearMap.map_update_smul] at hih_top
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
        exact nonneg_of_mul_nonneg_right hih_top (by exact_mod_cast hm'_pos)
  intro I_bihom hMem hd Q hQ r hr
  exact hind (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
    hd I_bihom hMem rfl Q hQ r hr

/-- **End-to-End Bivariate Nakai–Moishezon Vanishing with Discharged `hnef`
(`bivariate_nakai_H1_vanishing_of_curve_nef`):**
Wires `bivariate_curve_nef_lift` directly into `BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`,
eliminating the `hnef` hypothesis completely in favor of the horizontal curve inequality and
negative-first-coordinate ray sections. -/
theorem bivariate_nakai_H1_vanishing_of_curve_nef {k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (hcurve_horiz : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (σ : ℝ)) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (hneg_ray_section : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d' : ℕ}, 1 ≤ d' →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ t : ℚ, 0 < t →
          1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ) ≤ 0 →
          0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
            (constArg (d' + 1)
              ((A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
                (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) →
          ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
            1 ≤ m' ∧
            projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d' ∧
            ∀ a b : ℤ,
              (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                  MvPolynomial.eval
                    ![(a : ℚ) - (m' : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                      (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q)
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
        (CechH 1 (bihomSliceModule I_blowup hIB k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) :=
  bivariate_nakai_H1_vanishing hk_seg hk₀_gen (by exact_mod_cast hσ) hN' gens hgens hgen_ne
    (bivariate_curve_nef_lift hk_seg hσ gens hcurve_horiz hneg_ray_section)
    hhigher_bound hdivisor_section hbpf_pushforward

end KleimanLiftGeom

end EllipticLog.BivariateCurveNefBridge
