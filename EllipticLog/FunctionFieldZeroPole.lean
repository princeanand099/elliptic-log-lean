import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Integral

/-!
# Algebraic-Curve Zero–Pole Theorem and Non-Exactness of Holomorphic 1-Forms

This module formalizes the algebraic-curve zero–pole machinery and the characteristic-zero
non-exactness of nonzero holomorphic 1-forms (Section 4.4, Proposition 4.5 Step 3):

1. `ratFunc_zero_pole`: Over an algebraically closed field `K`, for nonzero `p, q : Polynomial K`,
   the sum of finite zero/pole orders plus the order at infinity `(q.natDegree - p.natDegree)` is `0`.
2. `ratFunc_const_of_no_poles`: A rational function on `ℙ¹_K` with no finite poles and no pole
   at infinity is constant (`∃ c : K, p = Polynomial.C c * q`).
3. `deriv_pole_order_jump` and `no_pole_of_deriv_holomorphic`: In characteristic `0`, formal
   differentiation on `LaurentSeries K` increases any pole order `r ≥ 1` to `r + 1 ≥ 2`;
   contrapositively, if `df` is holomorphic (`orderTop ≥ 0`), then `f` has no pole (`orderTop ≥ 0`).
4. `norm_zero_pole_consequence` (and `norm_zero_pole_consequence_invPoly`): In a function field
   `L / RatFunc K` over an algebraically closed field `K` (such as `ℂ`), any `x : L` integral over
   both `K[X]` (no finite poles) and the valuation ring at infinity (or `K[X⁻¹]`) is constant
   (`∃ c : K, x = algebraMap K L c`).
5. `not_exact_of_holomorphic_nonzero`: Combining (3) and (4), no nonzero holomorphic 1-form on a
   smooth projective curve over an algebraically closed field of characteristic `0` is exact.
-/

noncomputable section

namespace EllipticLog

open Polynomial
open scoped Classical

/-! ### Part 1: Rational Function Zero–Pole Theorem on `ℙ¹_K` -/

section RatFuncZeroPole

/-- Helper: over an algebraically closed field, the sum of root multiplicities of a nonzero
polynomial over any finite set containing its roots equals its degree. -/
lemma sum_rootMultiplicity_eq_natDegree
    {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {p : Polynomial K} (hp : p ≠ 0) {S : Finset K} (hS : p.roots.toFinset ⊆ S) :
    ∑ a ∈ S, p.rootMultiplicity a = p.natDegree := by
  have hsub : ∑ a ∈ S, p.rootMultiplicity a = ∑ a ∈ p.roots.toFinset, p.rootMultiplicity a := by
    symm
    refine Finset.sum_subset hS ?_
    intro a _ ha
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hroot
    exact absurd (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)) ha
  rw [hsub]
  have hcount : ∑ a ∈ p.roots.toFinset, p.rootMultiplicity a =
      ∑ a ∈ p.roots.toFinset, p.roots.count a := by
    refine Finset.sum_congr rfl ?_
    intro a _
    exact (Polynomial.count_roots p).symm ▸ rfl
  rw [hcount, Multiset.toFinset_sum_count_eq]
  exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm

/-- **Rational function zero–pole theorem on `ℙ¹_K`**:
Over an algebraically closed field `K`, for any nonzero rational function `f = p / q`
(`p, q : Polynomial K`, `p ≠ 0`, `q ≠ 0`), the sum of all finite zero/pole orders plus
the order at infinity `q.natDegree - p.natDegree` vanishes. -/
theorem ratFunc_zero_pole
    {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (∑ a ∈ p.roots.toFinset ∪ q.roots.toFinset,
      ((p.rootMultiplicity a : ℤ) - (q.rootMultiplicity a : ℤ))) +
      ((q.natDegree : ℤ) - (p.natDegree : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hp_sum : ∑ a ∈ p.roots.toFinset ∪ q.roots.toFinset, (p.rootMultiplicity a : ℤ) =
      (p.natDegree : ℤ) := by
    norm_cast
    exact sum_rootMultiplicity_eq_natDegree hp Finset.subset_union_left
  have hq_sum : ∑ a ∈ p.roots.toFinset ∪ q.roots.toFinset, (q.rootMultiplicity a : ℤ) =
      (q.natDegree : ℤ) := by
    norm_cast
    exact sum_rootMultiplicity_eq_natDegree hq Finset.subset_union_right
  rw [hp_sum, hq_sum]
  ring

/-! ### Part 2: No Non-Constant Pole-Free Rational Function on `ℙ¹_K` -/

/-- **No non-constant pole-free rational function on `ℙ¹_K`**:
If `p, q : Polynomial K` (`q ≠ 0`) over an algebraically closed field `K` have no finite poles
(`∀ a, q.rootMultiplicity a ≤ p.rootMultiplicity a`) and no pole at infinity
(`p.natDegree ≤ q.natDegree`), then `p` is a constant multiple of `q`. -/
theorem ratFunc_const_of_no_poles
    {K : Type*} [Field K] [IsAlgClosed K]
    {p q : Polynomial K} (hq : q ≠ 0)
    (hfin : ∀ a : K, q.rootMultiplicity a ≤ p.rootMultiplicity a)
    (hinf : p.natDegree ≤ q.natDegree) :
    ∃ c : K, p = Polynomial.C c * q := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  · have hle : q.roots ≤ p.roots := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Polynomial.count_roots, Polynomial.count_roots]
      exact hfin a
    have hcard_p : p.roots.card = p.natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
    have hcard_q : q.roots.card = q.natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
    have hroots_eq : q.roots = p.roots :=
      Multiset.eq_of_le_of_card_le hle (by omega)
    have hp_fac : Polynomial.C p.leadingCoeff *
        (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod = p :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
    have hq_fac : Polynomial.C q.leadingCoeff *
        (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod = q :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits q)).symm
    have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
    calc
      p = Polynomial.C p.leadingCoeff *
            (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := hp_fac.symm
      _ = Polynomial.C (p.leadingCoeff / q.leadingCoeff * q.leadingCoeff) *
            (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
          rw [div_mul_cancel₀ _ hqlc, hroots_eq]
      _ = Polynomial.C (p.leadingCoeff / q.leadingCoeff) *
            (Polynomial.C q.leadingCoeff *
              (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod) := by
          rw [Polynomial.C_mul, mul_assoc]
      _ = Polynomial.C (p.leadingCoeff / q.leadingCoeff) * q := by
          rw [hq_fac]

end RatFuncZeroPole

/-! ### Part 3: Characteristic-0 Differential Pole-Order Jump -/

section LaurentDerivPole

/-- Explicit formula for the `n`-th coefficient of `LaurentSeries.derivative K f`. -/
lemma laurent_derivative_coeff {K : Type*} [Field K] (f : LaurentSeries K) (n : ℤ) :
    (LaurentSeries.derivative K f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

/-- **Characteristic-0 differential pole-order jump**:
Over a field `K` of characteristic `0`, if `f : LaurentSeries K` has a pole of order `r ≥ 1`,
written `f = HahnSeries.single (-r : ℤ) c + tail` with `c ≠ 0` and `tail` of valuation `> -r`,
then `LaurentSeries.derivative K f` has a pole of exact order `r + 1 ≥ 2` (in particular,
negative valuation `-r - 1 < 0` and nonzero `(-r - 1)`-th coefficient). -/
theorem deriv_pole_order_jump
    {K : Type*} [Field K] [CharZero K]
    {f tail : LaurentSeries K} {r : ℕ} {c : K}
    (hr : 1 ≤ r) (hc : c ≠ 0)
    (htail : (-(r : ℤ) : WithTop ℤ) < tail.orderTop)
    (hf : f = HahnSeries.single (-(r : ℤ)) c + tail) :
    (LaurentSeries.derivative K f).orderTop = ((-(r : ℤ) - 1 : ℤ) : WithTop ℤ) ∧
    (LaurentSeries.derivative K f).coeff (-(r : ℤ) - 1) ≠ 0 ∧
    (LaurentSeries.derivative K f).orderTop < (0 : WithTop ℤ) := by
  have hcoeff_ne : (LaurentSeries.derivative K f).coeff (-(r : ℤ) - 1) ≠ 0 := by
    rw [laurent_derivative_coeff, hf, HahnSeries.coeff_add]
    have hsub : (-(r : ℤ) - 1) + 1 = -(r : ℤ) := by ring
    rw [hsub, HahnSeries.coeff_single_same]
    have htail_zero : tail.coeff (-(r : ℤ)) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop htail
    rw [htail_zero, add_zero]
    have hr_ne : ((-(r : ℤ) : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hr_ne hc
  have hcoeff_lt : ∀ n : ℤ, n < -(r : ℤ) - 1 → (LaurentSeries.derivative K f).coeff n = 0 := by
    intro n hn
    rw [laurent_derivative_coeff, hf, HahnSeries.coeff_add]
    have hn1 : n + 1 < -(r : ℤ) := by omega
    have hsingle : (HahnSeries.single (-(r : ℤ)) c).coeff (n + 1) = 0 :=
      HahnSeries.coeff_single_of_ne (ne_of_lt hn1)
    have htail_lt : ((n + 1 : ℤ) : WithTop ℤ) < tail.orderTop :=
      lt_trans (WithTop.coe_lt_coe.mpr hn1) htail
    have htail0 : tail.coeff (n + 1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop htail_lt
    rw [hsingle, htail0, add_zero, mul_zero]
  have horder : (LaurentSeries.derivative K f).orderTop = ((-(r : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff_ne
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro n hn
      exact hcoeff_lt n (WithTop.coe_lt_coe.mp hn)
  refine ⟨horder, hcoeff_ne, ?_⟩
  rw [horder]
  exact WithTop.coe_lt_coe.mpr (by omega)

/-- **Contrapositive (holomorphic derivative implies no pole)**:
Over a field `K` of characteristic `0`, if `LaurentSeries.derivative K f` has nonnegative
valuation (`0 ≤ orderTop`), then `f` itself has nonnegative valuation (`0 ≤ orderTop`). -/
theorem no_pole_of_deriv_holomorphic
    {K : Type*} [Field K] [CharZero K]
    {f : LaurentSeries K}
    (h : (0 : WithTop ℤ) ≤ (LaurentSeries.derivative K f).orderTop) :
    (0 : WithTop ℤ) ≤ f.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro m hm
  have hm_int : m < 0 := WithTop.coe_lt_coe.mp hm
  have hm1_lt : ((m - 1 : ℤ) : WithTop ℤ) < (LaurentSeries.derivative K f).orderTop :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h
  have hd_zero : (LaurentSeries.derivative K f).coeff (m - 1) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop hm1_lt
  rw [laurent_derivative_coeff] at hd_zero
  have hadd : m - 1 + 1 = m := by ring
  rw [hadd] at hd_zero
  have hm_ne : (m : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hm_int)
  exact (mul_eq_zero.mp hd_zero).resolve_left hm_ne

end LaurentDerivPole

/-! ### Part 4: Function-Field Zero–Pole Consequence -/

section FunctionFieldZeroPole

/-- The subalgebra `K[X⁻¹] ⊆ RatFunc K` generated by `X⁻¹`. -/
def invPolySubalgebra (K : Type*) [Field K] : Subalgebra K (RatFunc K) :=
  Algebra.adjoin K {(RatFunc.X : RatFunc K)⁻¹}

/-- Every element of `K[X⁻¹]` lies in the valuation ring at infinity `(RatFunc.inftyValuation K).integer`. -/
lemma invPolySubalgebra_le_inftyValuation_integer (K : Type*) [Field K] :
    (invPolySubalgebra K).toSubring ≤ (RatFunc.inftyValuation K).integer := by
  intro x hx
  change x ∈ (invPolySubalgebra K) at hx
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    change RatFunc.inftyValuation K (RatFunc.X : RatFunc K)⁻¹ ≤ 1
    have h1 : (RatFunc.X : RatFunc K)⁻¹ = 1 / RatFunc.X := by simp
    rw [h1, RatFunc.inftyValuation.X_inv]
    exact WithZero.exp_le_exp.mpr (by norm_num)
  · intro c
    change RatFunc.inftyValuation K (algebraMap K (RatFunc K) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C K hc]
  · intro a b _ _ ha hb
    exact (RatFunc.inftyValuation K).integer.add_mem ha hb
  · intro a b _ _ ha hb
    exact (RatFunc.inftyValuation K).integer.mul_mem ha hb

/-- A rational function that is both a polynomial (`∈ K[X]`) and regular at infinity
(`∈ (RatFunc.inftyValuation K).integer`) is a constant (`∈ K`). -/
lemma ratFunc_eq_C_of_poly_and_infty
    {K : Type*} [Field K] {r : RatFunc K}
    (hpoly : ∃ p : Polynomial K, algebraMap (Polynomial K) (RatFunc K) p = r)
    (hinf : r ∈ (RatFunc.inftyValuation K).integer) :
    ∃ c : K, algebraMap K (RatFunc K) c = r := by
  rcases hpoly with ⟨p, rfl⟩
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  · change RatFunc.inftyValuation K (algebraMap (Polynomial K) (RatFunc K) p) ≤ 1 at hinf
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial K hp] at hinf
    have hdeg : (p.natDegree : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hinf
    have hdeg0 : p.natDegree = 0 := by omega
    refine ⟨p.coeff 0, ?_⟩
    have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    conv_rhs => rw [hp_eq]
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]

/-- **Function-field zero–pole consequence**:
In a function field `L / RatFunc K` over an algebraically closed field `K` (e.g. `K = ℂ`),
if `x : L` is integral over `Polynomial K` (no finite poles) AND integral over the
valuation ring at infinity `(RatFunc.inftyValuation K).integer` (no poles at infinity),
then `x` is a constant: `∃ c : K, x = algebraMap K L c`. -/
theorem norm_zero_pole_consequence
    {K L : Type*} [Field K] [IsAlgClosed K] [Field L]
    [Algebra K L] [Algebra (Polynomial K) L] [Algebra (RatFunc K) L]
    [IsScalarTower K (Polynomial K) L] [IsScalarTower (Polynomial K) (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [FunctionField K L]
    {x : L}
    (hfin : IsIntegral (Polynomial K) x)
    (hinf : IsIntegral (RatFunc.inftyValuation K).integer x) :
    ∃ c : K, x = algebraMap K L c := by
  let Rinf := (RatFunc.inftyValuation K).integer
  have : IsFractionRing Rinf (RatFunc K) :=
    (Valuation.integer.integers (RatFunc.inftyValuation K)).isFractionRing
  have : IsIntegrallyClosed Rinf :=
    Valuation.Integers.isIntegrallyClosed_integers (RatFunc.inftyValuation K)
  have hmp_poly :
      (minpoly (Polynomial K) x).map (algebraMap (Polynomial K) (RatFunc K)) =
        minpoly (RatFunc K) x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hfin).symm
  have hmp_inf :
      (minpoly Rinf x).map (algebraMap Rinf (RatFunc K)) = minpoly (RatFunc K) x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hinf).symm
  -- Every coefficient of `minpoly (RatFunc K) x` lies in `K[X] ∩ Rinf = K`.
  have hcoeff_in_K : ∀ n : ℕ,
      ∃ c : K, algebraMap K (RatFunc K) c = (minpoly (RatFunc K) x).coeff n := by
    intro n
    apply ratFunc_eq_C_of_poly_and_infty
    · refine ⟨(minpoly (Polynomial K) x).coeff n, ?_⟩
      rw [← hmp_poly, Polynomial.coeff_map]
    · rw [← hmp_inf, Polynomial.coeff_map]
      exact ((minpoly Rinf x).coeff n).property
  -- Lift `minpoly (RatFunc K) x` to a polynomial `P : Polynomial K` of the same degree.
  choose c hc using hcoeff_in_K
  let d := (minpoly (RatFunc K) x).natDegree
  let P : Polynomial K := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (c i)
  have hP_map : P.map (algebraMap K (RatFunc K)) = minpoly (RatFunc K) x := by
    ext n
    rw [Polynomial.coeff_map]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ≤ d
    · have hmem : n ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        exact hc n
      · intro b _ hbn; simp [hbn]
      · intro hn'; exact absurd hmem hn'
    · have hgt : d < n := by omega
      have hzero : (minpoly (RatFunc K) x).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [hzero]
      have hsum0 : (∑ i ∈ Finset.range (d + 1), if i = n then c i else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hin : i ≠ n := by
          have := Finset.mem_range.mp hi
          omega
        simp [hin]
      rw [hsum0, map_zero]
  -- Evaluate `P` at `x : L` to obtain `aeval x P = 0`.
  have hP_aeval : Polynomial.aeval x P = 0 := by
    have h1 : Polynomial.aeval x (P.map (algebraMap K (RatFunc K))) = Polynomial.aeval x P := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hP_map]
    exact minpoly.aeval (RatFunc K) x
  -- Since `minpoly (RatFunc K) x` is monic of degree `≥ 1`, `P` is nonzero.
  have hmp_int : IsIntegral (RatFunc K) x :=
    Algebra.IsIntegral.isIntegral x
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_map
    rw [h0, Polynomial.map_zero] at this
    exact minpoly.ne_zero hmp_int this.symm
  -- Over the algebraically closed field `K`, `P` splits into linear factors.
  have hP_fac : Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  rw [← hP_fac, map_mul, Polynomial.aeval_C] at hP_aeval
  have hlc_ne : algebraMap K L P.leadingCoeff ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hprod_zero :
      Polynomial.aeval x (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = 0 :=
    (mul_eq_zero.mp hP_aeval).resolve_left hlc_ne
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod_zero
  rcases Multiset.mem_map.mp hprod_zero with ⟨q, hq_mem, hq_zero⟩
  rcases Multiset.mem_map.mp hq_mem with ⟨a, _, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hq_zero
  exact ⟨a, hq_zero⟩

/-- Variant of `norm_zero_pole_consequence` assuming integrality over `K[X]` and `K[X⁻¹]`. -/
theorem norm_zero_pole_consequence_invPoly
    {K L : Type*} [Field K] [IsAlgClosed K] [Field L]
    [Algebra K L] [Algebra (Polynomial K) L] [Algebra (RatFunc K) L]
    [IsScalarTower K (Polynomial K) L] [IsScalarTower (Polynomial K) (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [FunctionField K L]
    {x : L}
    (hfin : IsIntegral (Polynomial K) x)
    (hinf : IsIntegral (invPolySubalgebra K) x) :
    ∃ c : K, x = algebraMap K L c := by
  have hinf' : IsIntegral (RatFunc.inftyValuation K).integer x := by
    let φ : invPolySubalgebra K →+* (RatFunc.inftyValuation K).integer :=
      Subring.inclusion (invPolySubalgebra_le_inftyValuation_integer K)
    rcases hinf with ⟨p, hp_monic, hp_eval⟩
    refine ⟨p.map φ, hp_monic.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp_eval using 1
    congr 1
  exact norm_zero_pole_consequence hfin hinf'

end FunctionFieldZeroPole

/-! ### Part 5: Non-Exactness of Nonzero Holomorphic 1-Forms -/

section NonExactHolomorphic

/-- **Non-exactness of nonzero holomorphic 1-forms (characteristic 0)**:
Let `L / RatFunc K` be a function field over an algebraically closed field `K` of characteristic `0`
(e.g. `K = ℂ`), equipped with an exterior derivative `d : Derivation K L Ω` and local Laurent-series
expansions `embed v : L →ₐ[K] LaurentSeries K`, `expand v : Ω →ₗ[K] LaurentSeries K` across all
places `v : Place` satisfying:
- Compatibility with formal differentiation: `expand v (d f) = LaurentSeries.derivative K (embed v f)`;
- Valuative integrality criterion: a function `f : L` with no pole at any place (`0 ≤ (embed v f).orderTop`)
  is integral over both `Polynomial K` (all finite places) and `(RatFunc.inftyValuation K).integer`
  (all places at infinity).

Then no nonzero holomorphic 1-form `ω : Ω` is exact: `¬ ∃ f : L, d f = ω`. -/
theorem not_exact_of_holomorphic_nonzero
    {K L Ω Place : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [Algebra K L] [Algebra (Polynomial K) L] [Algebra (RatFunc K) L]
    [IsScalarTower K (Polynomial K) L] [IsScalarTower (Polynomial K) (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [FunctionField K L]
    [AddCommGroup Ω] [Module K Ω] [Module L Ω] [IsScalarTower K L Ω]
    (d : Derivation K L Ω)
    (embed : Place → (L →ₐ[K] LaurentSeries K))
    (expand : Place → (Ω →ₗ[K] LaurentSeries K))
    (hcompat : ∀ (v : Place) (f : L), expand v (d f) = LaurentSeries.derivative K (embed v f))
    (hregular : ∀ (f : L), (∀ v : Place, (0 : WithTop ℤ) ≤ (embed v f).orderTop) →
      IsIntegral (Polynomial K) f ∧ IsIntegral (RatFunc.inftyValuation K).integer f)
    {ω : Ω} (hω_ne : ω ≠ 0)
    (hω_hol : ∀ v : Place, (0 : WithTop ℤ) ≤ (expand v ω).orderTop) :
    ¬ ∃ f : L, d f = ω := by
  rintro ⟨f, hf⟩
  have hf_no_poles : ∀ v : Place, (0 : WithTop ℤ) ≤ (embed v f).orderTop := by
    intro v
    apply no_pole_of_deriv_holomorphic
    rw [← hcompat v f, hf]
    exact hω_hol v
  rcases hregular f hf_no_poles with ⟨hfin, hinf⟩
  rcases norm_zero_pole_consequence hfin hinf with ⟨c, rfl⟩
  have hd0 : d (algebraMap K L c) = 0 := d.map_algebraMap c
  exact hω_ne (hf.symm.trans hd0)

end NonExactHolomorphic

end EllipticLog
