import EllipticLog.SmoothCurveModel
import EllipticLog.FunctionFieldZeroPole
import EllipticLog.EllipticCurveInequality
import EllipticLog.InvariantFrame
import EllipticLog.NormalBasis
import EllipticLog.ProjectiveEmbedding
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Concrete Algebraic Curve Normalization & Conormal RREF Instantiation (Proposition 4.5)

This module formalizes the concrete algebraic curve normalization, Kähler differential pullback,
conormal descending-RREF dichotomy, and single-fiber zero–pole bound for an irreducible affine
curve `Γ = V(p) ⊂ E° × 𝔸^m` defined by a prime ideal `p : Ideal (EllipticAffineRing ℂ A B m)`
over a nonsingular short Weierstrass elliptic curve `E : y² = x³ + A x + B`
(`4 * A ^ 3 + 27 * B ^ 2 ≠ 0`).

Main results:
1. **`ConcreteCurveModel` & `concreteCurve_functionField`**:
   Given a prime ideal `p` of `R = EllipticAffineRing ℂ A B m` and a Noether normalization
   parameter `t ∈ C_Γ = R ⧸ p` (transcendental over `ℂ` with `C_Γ` integral over `ℂ[t]`),
   the fraction field `L_Γ = FractionRing C_Γ` is a `FunctionField ℂ L_Γ`.
2. **Kähler Differential Pullback `omegaE_pullback` & `omegaE_pullback_ne_zero_of_nonconst`**:
   Constructs `Ω_Γ = KaehlerDifferential ℂ L_Γ` with `d_ext = KaehlerDifferential.D ℂ L_Γ` and
   the everywhere-regular pullback `ω_E_pullback : Ω_Γ` via `SmoothCurveModel.omegaE_regular_on_affine`,
   satisfying `(2 * y) • ω_E_pullback = d_ext x` and `(3 * x² + A) • ω_E_pullback = d_ext y`.
   Proves `ω_E_pullback ≠ 0` whenever `π_E` is nonconstant on `Γ` (i.e., `x` is transcendental
   over `ℂ` in `L_Γ`).
3. **`concrete_conormal_rref_dichotomy`**:
   Defines the derivation-vanishing chain `I_0 ⊆ I_1 ⊆ ...` in `R = EllipticAffineRing ℂ A B m`,
   puts the concrete Jacobian matrix `M` of generators of a prime ideal `q ≤ p` with respect to
   the invariant frame `(D_0, ..., D_m)` into descending RREF (`NormalBasis.IsDescRREF`), and
   proves:
   - Case 1 (`0` is a pivot with row `e_0`): `x` is algebraic over `ℂ` in `L_Γ` and hence
     constant on `Γ` (since `ℂ` is algebraically closed).
   - Case 2 (`0` is not a pivot and every pivot row is `e_i - e_0`): in `Ω_Γ`,
     `d_ext (X_i) = ω_E_pullback` for every pivot `i`, yielding an explicit `f ∈ L_Γ` with
     `d_ext f = ω_E_pullback`.
4. **`concrete_single_fiber_bound`**:
   When `π_E` is constant on `Γ`, proves that at least one affine coordinate `X_l` is
   transcendental (nonconstant) on `Γ` and establishes the concrete single-fiber zero–pole bound
   `(w l / θ) * H_sum ≤ w l * d_W`.
-/

noncomputable section

namespace EllipticLog.ConcreteCurveNormalization

open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.ProjectiveEmbedding
open EllipticLog.SmoothCurveModel
open EllipticLog.EllipticCurveInequality
open scoped Classical Matrix

/-! ### Section 1: Finite-Type `ℂ`-Algebra Structure and Complex Algebraicity -/

section AlgebraHelpers

/-- Over an algebraically closed field `K`, every element `z` of a `K`-algebra integral domain `L`
that is integral over `K` is a constant `algebraMap K L c`. -/
lemma eq_algebraMap_of_isIntegral_algClosed
    {K L : Type*} [Field K] [IsAlgClosed K] [CommRing L] [IsDomain L] [Algebra K L]
    {z : L} (hz : IsIntegral K z) :
    ∃ c : K, z = algebraMap K L c := by
  rcases hz with ⟨P, hP_monic, hP_eval⟩
  have hP_aeval : Polynomial.aeval z P = 0 := hP_eval
  have hP_fac : Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  rw [← hP_fac, map_mul, Polynomial.aeval_C] at hP_aeval
  have hlc_ne : algebraMap K L P.leadingCoeff ≠ 0 := by
    rw [hP_monic.leadingCoeff, map_one]
    exact one_ne_zero
  have hprod_zero :
      Polynomial.aeval z (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = 0 :=
    (mul_eq_zero.mp hP_aeval).resolve_left hlc_ne
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod_zero
  rcases Multiset.mem_map.mp hprod_zero with ⟨q, hq_mem, hq_zero⟩
  rcases Multiset.mem_map.mp hq_mem with ⟨a, _, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hq_zero
  exact ⟨a, hq_zero⟩

/-- In a `ℂ`-algebra integral domain `L`, an element `z` is transcendental over `ℂ` if and only if
it is nonconstant (`∀ c : ℂ, z ≠ algebraMap ℂ L c`). -/
lemma transcendental_iff_not_const_complex
    {L : Type*} [CommRing L] [IsDomain L] [Algebra ℂ L] (z : L) :
    Transcendental ℂ z ↔ ∀ c : ℂ, z ≠ algebraMap ℂ L c := by
  constructor
  · intro ht c hc
    apply ht
    refine ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, ?_⟩
    simp [hc]
  · intro hnc halg
    have hint : IsIntegral ℂ z := isAlgebraic_iff_isIntegral.mp halg
    rcases eq_algebraMap_of_isIntegral_algClosed hint with ⟨c, hc⟩
    exact hnc c hc

/-- `WeierstrassCoordRing K A B` is a finite-type `K`-algebra generated by `xGen A B` and `yGen A B`. -/
lemma weierstrassCoordRing_finiteType (K : Type*) [Field K] (A B : K) :
    Algebra.FiniteType K (WeierstrassCoordRing K A B) := by
  let S : Finset (WeierstrassCoordRing K A B) :=
    {WeierstrassCoordRing.xGen A B, WeierstrassCoordRing.yGen A B}
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hx_mem : WeierstrassCoordRing.xGen A B ∈ Algebra.adjoin K (S : Set (WeierstrassCoordRing K A B)) :=
    Algebra.subset_adjoin (by simp [S])
  have hy_mem : WeierstrassCoordRing.yGen A B ∈ Algebra.adjoin K (S : Set (WeierstrassCoordRing K A B)) :=
    Algebra.subset_adjoin (by simp [S])
  have hpoly : ∀ r : Polynomial K,
      (⟨r, 0⟩ : WeierstrassCoordRing K A B) ∈
        Algebra.adjoin K (S : Set (WeierstrassCoordRing K A B)) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      have : (⟨p + q, 0⟩ : WeierstrassCoordRing K A B) = ⟨p, 0⟩ + ⟨q, 0⟩ := by
        apply WeierstrassCoordRing.ext <;> simp
      rw [this]
      exact Subalgebra.add_mem _ hp hq
    | monomial n c =>
      have hpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing K A B) ^ k =
          ⟨Polynomial.X ^ k, 0⟩ := by
        intro k
        induction k with
        | zero => apply WeierstrassCoordRing.ext <;> simp
        | succ k ih =>
          rw [pow_succ, ih]
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
      have hmon : (⟨Polynomial.monomial n c, 0⟩ : WeierstrassCoordRing K A B) =
          algebraMap K (WeierstrassCoordRing K A B) c *
            (WeierstrassCoordRing.xGen A B) ^ n := by
        rw [hpow n]
        apply WeierstrassCoordRing.ext
        · change Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n + _
          simp [Polynomial.C_mul_X_pow_eq_monomial]
        · change (0 : Polynomial K) = Polynomial.C c * 0 + 0 * Polynomial.X ^ n
          simp
      rw [hmon]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ hx_mem n)
  have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
  rw [hu]
  exact Subalgebra.add_mem _ (hpoly u.p) (Subalgebra.mul_mem _ (hpoly u.q) hy_mem)

/-- `EllipticAffineRing K A B m` is a finite-type `K`-algebra. -/
lemma ellipticAffineRing_finiteType (K : Type*) [Field K] (A B : K) (m : ℕ) :
    Algebra.FiniteType K (EllipticAffineRing K A B m) :=
  Algebra.FiniteType.trans (weierstrassCoordRing_finiteType K A B) inferInstance

/-- The quotient coordinate ring `EllipticAffineRing K A B m ⧸ p` is a finite-type `K`-algebra. -/
lemma coordRing_finiteType (K : Type*) [Field K] (A B : K) (m : ℕ)
    (p : Ideal (EllipticAffineRing K A B m)) :
    Algebra.FiniteType K (EllipticAffineRing K A B m ⧸ p) := by
  have : Algebra.FiniteType K (EllipticAffineRing K A B m) :=
    ellipticAffineRing_finiteType K A B m
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective

end AlgebraHelpers

/-! ### Section 2: Rational-Function Derivation and Characteristic-0 Kähler Nonvanishing -/

section KaehlerTranscendental

/-- Explicit `ℂ`-derivation `d/dX` on `RatFunc ℂ` defined via `RatFunc.num` and `RatFunc.denom`. -/
def ratFuncDerivFun (f : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom) ^ 2

/-- Quotient-rule representation independence for `ratFuncDerivFun`: whenever
`f = algebraMap p / algebraMap q` with `q ≠ 0`,
`ratFuncDerivFun f = algebraMap (p' q - p q') / (algebraMap q) ^ 2`. -/
lemma ratFuncDerivFun_eq_div {f : RatFunc ℂ} {p q : Polynomial ℂ} (hq : q ≠ 0)
    (hf : f = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q) :
    ratFuncDerivFun f =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 := by
  unfold ratFuncDerivFun
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hfd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hfd_ne
  have hq_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hq
  have hdiv :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) f.num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) f.denom =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    rw [RatFunc.num_div_denom, hf]
  rw [div_eq_div_iff hfd_rf hq_rf] at hdiv
  have hcross : f.num * q = p * f.denom := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    simpa only [map_mul] using hdiv
  have hd := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hd
  have hnum :
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) * q ^ 2 =
        (Polynomial.derivative p * q - p * Polynomial.derivative q) * f.denom ^ 2 := by
    linear_combination f.denom * q * hd -
      (Polynomial.derivative f.denom * q + f.denom * Polynomial.derivative q) * hcross
  rw [div_eq_div_iff (pow_ne_zero 2 hfd_rf) (pow_ne_zero 2 hq_rf)]
  have hmap := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hnum
  simpa only [map_mul, map_pow] using hmap

/-- The `ℂ`-derivation `d/dX : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ)`. -/
def ratFuncDeriv : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := ratFuncDerivFun
  map_add' x y := by
    have hxd_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyd_ne : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hxd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hxd_ne
    have hyd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) y.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hyd_ne
    have hxy : x + y =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * y.denom + y.num * x.denom) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ hxd_rf hyd_rf, map_add, map_mul, map_mul, map_mul]
      ring
    rw [ratFuncDerivFun_eq_div (mul_ne_zero hxd_ne hyd_ne) hxy]
    unfold ratFuncDerivFun
    rw [div_add_div _ _ (pow_ne_zero 2 hxd_rf) (pow_ne_zero 2 hyd_rf),
      div_eq_div_iff (pow_ne_zero 2 (by rw [map_mul]; exact mul_ne_zero hxd_rf hyd_rf))
        (mul_ne_zero (pow_ne_zero 2 hxd_rf) (pow_ne_zero 2 hyd_rf))]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    ring
  map_smul' c x := by
    have hxd_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hcx : c • x =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c * x.num) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom := by
      rw [Algebra.smul_def]
      conv_lhs => rw [← RatFunc.num_div_denom x]
      rw [RatFunc.algebraMap_eq_C, map_mul, mul_div_assoc]
      rfl
    rw [ratFuncDerivFun_eq_div hxd_ne hcx]
    unfold ratFuncDerivFun
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      map_sub, map_mul, RingHom.id_apply, Algebra.smul_def, RatFunc.algebraMap_eq_C]
    have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = RatFunc.C c := rfl
    rw [hC]
    ring
  map_one_eq_zero' := by
    have h1 : (1 : RatFunc ℂ) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
      simp
    change ratFuncDerivFun 1 = 0
    rw [ratFuncDerivFun_eq_div one_ne_zero h1]
    simp
  leibniz' x y := by
    have hxd_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyd_ne : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hxd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hxd_ne
    have hyd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) y.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hyd_ne
    have hxy : x * y =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * y.num) /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, map_mul, map_mul]
    change ratFuncDerivFun (x * y) = x • ratFuncDerivFun y + y • ratFuncDerivFun x
    rw [ratFuncDerivFun_eq_div (mul_ne_zero hxd_ne hyd_ne) hxy]
    unfold ratFuncDerivFun
    have hx_eq : x = algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom := (RatFunc.num_div_denom x).symm
    have hy_eq : y = algebraMap (Polynomial ℂ) (RatFunc ℂ) y.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) y.denom := (RatFunc.num_div_denom y).symm
    set px := x.num
    set qx := x.denom
    set py := y.num
    set qy := y.denom
    rw [smul_eq_mul, smul_eq_mul, hx_eq, hy_eq]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    field_simp [hxd_rf, hyd_rf]
    ring

lemma ratFuncDeriv_X : ratFuncDeriv RatFunc.X = 1 := by
  have hX : (RatFunc.X : RatFunc ℂ) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  change ratFuncDerivFun RatFunc.X = 1
  rw [ratFuncDerivFun_eq_div one_ne_zero hX]
  simp

/-- Any `ℂ`-algebraic field `L` over `RatFunc ℂ` (embedding `X ↦ z`) admits a `ℂ`-derivation
`D : Derivation ℂ L L` with `D z = 1`, hence `KaehlerDifferential.D ℂ L z ≠ 0`. -/
theorem kaehler_D_ne_zero_of_isAlgebraic_over_transcendental
    {L : Type*} [Field L] [Algebra ℂ L]
    {z : L} (hz_trans : Transcendental ℂ z)
    (halg : ∀ w : L, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
      (P.map (Polynomial.aeval z).toRingHom).eval w = 0) :
    KaehlerDifferential.D ℂ L z ≠ 0 := by
  -- Step 1: Build the field embedding `ι : RatFunc ℂ →+* L` sending `RatFunc.X ↦ z`.
  have hinj_poly : Function.Injective (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] L) := by
    intro p q hpq
    by_contra hne
    have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
    apply hz_trans
    exact ⟨p - q, hsub, by simp [hpq]⟩
  let ι : RatFunc ℂ →+* L :=
    IsFractionRing.lift (K := RatFunc ℂ) hinj_poly
  let _ : Algebra (RatFunc ℂ) L := ι.toAlgebra
  have hι_poly : ∀ p : Polynomial ℂ, ι (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      Polynomial.aeval z p := fun p =>
    IsFractionRing.lift_algebraMap hinj_poly p
  have hι_X : ι RatFunc.X = z := by
    rw [← RatFunc.algebraMap_X]
    exact (hι_poly Polynomial.X).trans (Polynomial.aeval_X z)
  have hι_C : ∀ c : ℂ, ι (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ L c := by
    intro c
    rw [RatFunc.algebraMap_eq_C]
    exact (hι_poly (Polynomial.C c)).trans (Polynomial.aeval_C z c)
  -- Step 2: `L` is algebraic over `RatFunc ℂ` (via `ι`), hence separable and formally smooth.
  have : Algebra.IsAlgebraic (RatFunc ℂ) L := by
    constructor
    intro w
    rcases halg w with ⟨P, hP_ne, hP_eval⟩
    refine ⟨P.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)), ?_, ?_⟩
    · intro h0
      apply hP_ne
      exact Polynomial.map_injective _
        (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using h0)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc ℂ) L).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] L).toRingHom :=
        RingHom.ext hι_poly
      rw [hcomp, ← Polynomial.eval_map]
      exact hP_eval
  have : Algebra.IsIntegral (RatFunc ℂ) L :=
    Algebra.IsAlgebraic.isIntegral
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : Algebra.IsSeparable (RatFunc ℂ) L :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) L
  have : Algebra.FormallyEtale (RatFunc ℂ) L :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc ℂ) L
  -- Step 3: Lift `ratFuncDeriv` along `RatFunc ℂ → L` using `TrivSqZeroExt L L` and `FormallySmooth`.
  let φ : RatFunc ℂ →+* TrivSqZeroExt L L :=
    { toFun := fun r => TrivSqZeroExt.inl (ι r) + TrivSqZeroExt.inr (ι (ratFuncDeriv r))
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun r s => by
        simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel
      map_mul' := fun r s => by
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_mul, mul_add,
          TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl,
          TrivSqZeroExt.inr_mul_inr, add_zero, op_smul_eq_mul, map_add, TrivSqZeroExt.inr_add]
        rw [mul_comm (ι (ratFuncDeriv r)) (ι s)]
        abel }
  let _ : Algebra (RatFunc ℂ) (TrivSqZeroExt L L) := φ.toAlgebra
  let fstHom : TrivSqZeroExt L L →ₐ[RatFunc ℂ] L :=
    { toRingHom := TrivSqZeroExt.fstHom ℂ L L
      commutes' := fun r => by
        change TrivSqZeroExt.fst (TrivSqZeroExt.inl (ι r) + TrivSqZeroExt.inr (ι (ratFuncDeriv r))) = ι r
        simp }
  let I : Ideal (TrivSqZeroExt L L) := RingHom.ker fstHom.toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    change TrivSqZeroExt.fst a = 0 at ha
    change TrivSqZeroExt.fst b = 0 at hb
    ext
    · simp [ha, hb]
    · simp [ha, hb]
  have hfst_surj : Function.Surjective fstHom := fun l =>
    ⟨TrivSqZeroExt.inl l, by simp [fstHom]⟩
  let e : (TrivSqZeroExt L L ⧸ I) ≃ₐ[RatFunc ℂ] L :=
    Ideal.quotientKerAlgEquivOfSurjective hfst_surj
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective (RatFunc ℂ) L I hI2 e.symm.toAlgHom
  have hfst_g : ∀ w : L, TrivSqZeroExt.fst (g w) = w := by
    intro w
    have h1 := AlgHom.congr_fun hg w
    have h2 := congrArg e h1
    simp only [AlgHom.comp_apply] at h2
    have hleft : e ((Ideal.Quotient.mkₐ (RatFunc ℂ) I) (g w)) = fstHom (g w) := rfl
    have hright : e (e.symm.toAlgHom w) = w := e.apply_symm_apply w
    rw [hleft, hright] at h2
    exact h2
  let D : Derivation ℂ L L :=
    { toFun := fun w => TrivSqZeroExt.snd (g w)
      map_add' := fun u v => by simp
      map_smul' := fun c u => by
        have hgc : g (algebraMap ℂ L c) = TrivSqZeroExt.inl (algebraMap ℂ L c) := by
          rw [← hι_C c]
          change g (algebraMap (RatFunc ℂ) L (algebraMap ℂ (RatFunc ℂ) c)) = _
          rw [AlgHom.commutes]
          change TrivSqZeroExt.inl (ι (algebraMap ℂ (RatFunc ℂ) c)) +
            TrivSqZeroExt.inr (ι (ratFuncDeriv (algebraMap ℂ (RatFunc ℂ) c))) = _
          rw [ratFuncDeriv.map_algebraMap, map_zero, TrivSqZeroExt.inr_zero, add_zero, hι_C]
        rw [Algebra.smul_def, map_mul, hgc]
        simp [Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' := fun u v => by
        change TrivSqZeroExt.snd (g (u * v)) =
          u • TrivSqZeroExt.snd (g v) + v • TrivSqZeroExt.snd (g u)
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst_g u, hfst_g v]
        simp [smul_eq_mul, mul_comm] }
  have hDz : D z = 1 := by
    change TrivSqZeroExt.snd (g z) = 1
    rw [← hι_X]
    change TrivSqZeroExt.snd (g (algebraMap (RatFunc ℂ) L RatFunc.X)) = 1
    rw [AlgHom.commutes]
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (ι RatFunc.X) +
      TrivSqZeroExt.inr (ι (ratFuncDeriv RatFunc.X))) = 1
    rw [ratFuncDeriv_X, map_one]
    simp
  intro hDz0
  have h0 : D z = 0 := by
    rw [← D.liftKaehlerDifferential_comp_D z, hDz0, map_zero]
  rw [hDz] at h0
  exact one_ne_zero h0

end KaehlerTranscendental

/-! ### Section 3: Concrete Curve Function Field & Smooth Model (`ConcreteCurveModel`) -/

section ConcreteCurveModel

/-- A concrete irreducible affine curve `Γ = V(p) ⊂ E° × 𝔸^m` over a nonsingular short Weierstrass
elliptic curve `E : y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`), equipped with a Noether normalization
parameter `t ∈ C_Γ = R ⧸ p` witnessing transcendence degree `1` over `ℂ` (`t` transcendental over `ℂ`
and `C_Γ` integral over `ℂ[t]`). -/
structure ConcreteCurveModel (A B : ℂ) (m : ℕ) where
  hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0
  p : Ideal (EllipticAffineRing ℂ A B m)
  hp_prime : p.IsPrime
  t : EllipticAffineRing ℂ A B m ⧸ p
  ht_trans : Transcendental ℂ t
  ht_int : ∀ u : EllipticAffineRing ℂ A B m ⧸ p,
    ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧
      Polynomial.eval₂ (Polynomial.aeval t).toRingHom u P = 0

namespace ConcreteCurveModel

variable {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)

attribute [instance] ConcreteCurveModel.hp_prime

/-- The affine coordinate ring `C_Γ = EllipticAffineRing ℂ A B m ⧸ p`. -/
abbrev CoordRing : Type := EllipticAffineRing ℂ A B m ⧸ Γ.p

/-- The function field `L_Γ = FractionRing (EllipticAffineRing ℂ A B m ⧸ p)`. -/
abbrev FuncField : Type := FractionRing Γ.CoordRing

/-- The Kähler differential module `Ω_Γ = KaehlerDifferential ℂ L_Γ`. -/
abbrev DiffModule : Type := KaehlerDifferential ℂ Γ.FuncField

/-- The universal exterior derivative `d_ext : Derivation ℂ L_Γ Ω_Γ`. -/
def d_ext : Derivation ℂ Γ.FuncField Γ.DiffModule :=
  KaehlerDifferential.D ℂ Γ.FuncField

/-- Canonical quotient map `R →ₐ[ℂ] C_Γ`. -/
def coordMap : EllipticAffineRing ℂ A B m →ₐ[ℂ] Γ.CoordRing :=
  Ideal.Quotient.mkₐ ℂ Γ.p

/-- Canonical algebra map `R →ₐ[ℂ] L_Γ`. -/
def toFuncField : EllipticAffineRing ℂ A B m →ₐ[ℂ] Γ.FuncField :=
  (IsScalarTower.toAlgHom ℂ Γ.CoordRing Γ.FuncField).comp Γ.coordMap

/-- Canonical `ℂ`-algebra embedding `WeierstrassCoordRing ℂ A B →ₐ[ℂ] EllipticAffineRing ℂ A B m`. -/
def weierstrassToAffine : WeierstrassCoordRing ℂ A B →ₐ[ℂ] EllipticAffineRing ℂ A B m where
  toRingHom := MvPolynomial.C
  commutes' _ := rfl

/-- Canonical algebra map `WeierstrassCoordRing ℂ A B →ₐ[ℂ] L_Γ` (pullback along `π_E`). -/
def weierstrassToFuncField : WeierstrassCoordRing ℂ A B →ₐ[ℂ] Γ.FuncField :=
  Γ.toFuncField.comp weierstrassToAffine

lemma toFuncField_C (u : WeierstrassCoordRing ℂ A B) :
    Γ.toFuncField (MvPolynomial.C u) = Γ.weierstrassToFuncField u := rfl

/-- The elliptic `x`-coordinate in `L_Γ`. -/
def xCoord : Γ.FuncField := Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B)

/-- The elliptic `y`-coordinate in `L_Γ`. -/
def yCoord : Γ.FuncField := Γ.weierstrassToFuncField (WeierstrassCoordRing.yGen A B)

/-- The `i`-th affine coordinate `X_i` in `L_Γ`. -/
def XCoord (i : Fin m) : Γ.FuncField := Γ.toFuncField (MvPolynomial.X i)

/-- The Weierstrass relation `y² = x³ + A x + B` holds in `L_Γ`. -/
lemma weierstrass_rel :
    Γ.yCoord ^ 2 =
      Γ.xCoord ^ 3 + algebraMap ℂ Γ.FuncField A * Γ.xCoord + algebraMap ℂ Γ.FuncField B := by
  have h := congrArg Γ.weierstrassToFuncField (WeierstrassCoordRing.yGen_sq (R := ℂ) A B)
  have hA : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B A) =
      algebraMap ℂ Γ.FuncField A := Γ.weierstrassToFuncField.commutes A
  have hB : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B B) =
      algebraMap ℂ Γ.FuncField B := Γ.weierstrassToFuncField.commutes B
  simpa only [xCoord, yCoord, map_pow, map_add, map_mul, hA, hB] using h

/-- Injective `ℂ`-algebra homomorphism `ℂ[T] →ₐ[ℂ] C_Γ` sending `T ↦ t`. -/
def polyToCoord : Polynomial ℂ →ₐ[ℂ] Γ.CoordRing :=
  Polynomial.aeval Γ.t

lemma polyToCoord_injective : Function.Injective Γ.polyToCoord := by
  intro P Q hPQ
  by_contra hne
  apply Γ.ht_trans
  exact ⟨P - Q, sub_ne_zero.mpr hne, by simp [polyToCoord] at hPQ ⊢; exact sub_eq_zero.mpr hPQ⟩

/-- Injective ring homomorphism `ℂ[T] →+* L_Γ`. -/
def polyToFuncField : Polynomial ℂ →+* Γ.FuncField :=
  (algebraMap Γ.CoordRing Γ.FuncField).comp Γ.polyToCoord.toRingHom

lemma polyToFuncField_injective : Function.Injective Γ.polyToFuncField :=
  (IsFractionRing.injective Γ.CoordRing Γ.FuncField).comp Γ.polyToCoord_injective

/-- Field embedding `RatFunc ℂ →+* L_Γ` induced by `T ↦ t`. -/
def ratFuncToFuncField : RatFunc ℂ →+* Γ.FuncField :=
  IsFractionRing.lift (K := RatFunc ℂ) Γ.polyToFuncField_injective

/-- `Polynomial ℂ`-algebra structure on `C_Γ` via `T ↦ t`. -/
@[instance_reducible]
def instAlgebraPolyCoord : Algebra (Polynomial ℂ) Γ.CoordRing :=
  Γ.polyToCoord.toRingHom.toAlgebra

/-- `Polynomial ℂ`-algebra structure on `L_Γ` via `T ↦ t`. -/
@[instance_reducible]
def instAlgebraPolyFuncField : Algebra (Polynomial ℂ) Γ.FuncField :=
  Γ.polyToFuncField.toAlgebra

/-- `RatFunc ℂ`-algebra structure on `L_Γ` via `T ↦ t`. -/
@[instance_reducible]
def instAlgebraRatFuncFuncField : Algebra (RatFunc ℂ) Γ.FuncField :=
  Γ.ratFuncToFuncField.toAlgebra

lemma isScalarTower_C_poly_coord (Γ : ConcreteCurveModel A B m) :
    @IsScalarTower ℂ (Polynomial ℂ) Γ.CoordRing _ Γ.instAlgebraPolyCoord.toSMul _ := by
  let _ := Γ.instAlgebraPolyCoord
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change algebraMap ℂ Γ.CoordRing c = Polynomial.aeval Γ.t (Polynomial.C c)
  simp

lemma isScalarTower_C_poly_func (Γ : ConcreteCurveModel A B m) :
    @IsScalarTower ℂ (Polynomial ℂ) Γ.FuncField _ Γ.instAlgebraPolyFuncField.toSMul _ := by
  let _ := Γ.instAlgebraPolyFuncField
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change algebraMap ℂ Γ.FuncField c =
    algebraMap Γ.CoordRing Γ.FuncField (Polynomial.aeval Γ.t (Polynomial.C c))
  simp [IsScalarTower.algebraMap_apply ℂ Γ.CoordRing Γ.FuncField]

lemma isScalarTower_poly_ratFunc_func (Γ : ConcreteCurveModel A B m) :
    @IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField _
      Γ.instAlgebraRatFuncFuncField.toSMul Γ.instAlgebraPolyFuncField.toSMul := by
  let _ := Γ.instAlgebraPolyFuncField
  let _ := Γ.instAlgebraRatFuncFuncField
  refine IsScalarTower.of_algebraMap_eq fun P => ?_
  exact (IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective P).symm

lemma isScalarTower_C_ratFunc_func (Γ : ConcreteCurveModel A B m) :
    @IsScalarTower ℂ (RatFunc ℂ) Γ.FuncField _ Γ.instAlgebraRatFuncFuncField.toSMul _ := by
  let _ := Γ.instAlgebraRatFuncFuncField
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  have h1 := IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective (Polynomial.C c)
  change algebraMap ℂ Γ.FuncField c = Γ.ratFuncToFuncField (algebraMap ℂ (RatFunc ℂ) c)
  rw [RatFunc.algebraMap_eq_C]
  change _ = Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c))
  unfold ratFuncToFuncField
  rw [h1]
  simp [polyToFuncField, polyToCoord, IsScalarTower.algebraMap_apply ℂ Γ.CoordRing Γ.FuncField]

/-- **Concrete Curve Function Field (`concreteCurve_functionField`)**:
With `C_Γ = EllipticAffineRing ℂ A B m ⧸ p` integral over `ℂ[t]` (`t` transcendental over `ℂ`),
`L_Γ = FractionRing C_Γ` is a `FunctionField ℂ L_Γ` (i.e., finite-dimensional over `RatFunc ℂ`). -/
theorem concreteCurve_functionField :
    @FunctionField ℂ Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField := by
  let instPC : Algebra (Polynomial ℂ) Γ.CoordRing := Γ.instAlgebraPolyCoord
  let instRF : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  have : IsScalarTower ℂ (Polynomial ℂ) Γ.CoordRing := isScalarTower_C_poly_coord Γ
  have : IsScalarTower ℂ (RatFunc ℂ) Γ.FuncField := isScalarTower_C_ratFunc_func Γ
  have : Algebra.FiniteType ℂ Γ.CoordRing := coordRing_finiteType ℂ A B m Γ.p
  have : Algebra.FiniteType (Polynomial ℂ) Γ.CoordRing :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (Polynomial ℂ) Γ.CoordRing
  have : Algebra.IsIntegral (Polynomial ℂ) Γ.CoordRing := ⟨Γ.ht_int⟩
  have hfinPC : Module.Finite (Polynomial ℂ) Γ.CoordRing :=
    Algebra.IsIntegral.finite
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top (Polynomial ℂ) Γ.CoordRing _ _ instPC.toModule hfinPC
  have hspan_coord : ∀ a : Γ.CoordRing,
      algebraMap Γ.CoordRing Γ.FuncField a ∈
        Submodule.span (RatFunc ℂ) (algebraMap Γ.CoordRing Γ.FuncField '' (S : Set Γ.CoordRing)) := by
    intro a
    have ha : a ∈ Submodule.span (Polynomial ℂ) (S : Set Γ.CoordRing) := by
      rw [hS]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro P x _ hx
      have hsmul : algebraMap Γ.CoordRing Γ.FuncField (P • x) =
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) •
            algebraMap Γ.CoordRing Γ.FuncField x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact (IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective P).symm
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have hinv_mem : ∀ b : Γ.CoordRing, b ≠ 0 →
      (algebraMap Γ.CoordRing Γ.FuncField b)⁻¹ ∈
        Submodule.span (RatFunc ℂ) (algebraMap Γ.CoordRing Γ.FuncField '' (S : Set Γ.CoordRing)) := by
    intro b hb
    obtain ⟨P, hP_monic, hP_eval⟩ := Γ.ht_int b
    have hex_nz : ∃ Q : Polynomial (Polynomial ℂ), Q.coeff 0 ≠ 0 ∧
        Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b Q = 0 := by
      suffices ∀ n : ℕ, ∀ P : Polynomial (Polynomial ℂ), P ≠ 0 → P.natDegree ≤ n →
          Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b P = 0 →
          ∃ Q : Polynomial (Polynomial ℂ), Q.coeff 0 ≠ 0 ∧
            Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b Q = 0 by
        exact this P.natDegree P hP_monic.ne_zero le_rfl hP_eval
      intro n
      induction n with
      | zero =>
        intro P hP_ne hdeg hPe
        refine ⟨P, ?_, hPe⟩
        intro hc0
        apply hP_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), hc0, map_zero]
      | succ n ih =>
        intro P hP_ne hdeg hPe
        by_cases hc0 : P.coeff 0 ≠ 0
        · exact ⟨P, hc0, hPe⟩
        · push Not at hc0
          let P' := P.divX
          have hPeq : Polynomial.X * P' = P := by
            have h := Polynomial.X_mul_divX_add P
            rw [hc0, map_zero, add_zero] at h
            exact h
          have hP'_ne : P' ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hPeq
            exact hP_ne hPeq.symm
          have hP'_deg : P'.natDegree ≤ n := by
            have h1 : P.natDegree = P'.natDegree + 1 := by
              rw [← hPeq, Polynomial.natDegree_X_mul hP'_ne]
            omega
          have hP'_eval : Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b P' = 0 := by
            rw [← hPeq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hPe
            exact (mul_eq_zero.mp hPe).resolve_left hb
          exact ih P' hP'_ne hP'_deg hP'_eval
    obtain ⟨Q, hQ0, hQeval⟩ := hex_nz
    have hsplit : Polynomial.X * Q.divX + Polynomial.C (Q.coeff 0) = Q :=
      Polynomial.X_mul_divX_add Q
    have heval_split :
        b * Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b Q.divX +
          algebraMap (Polynomial ℂ) Γ.CoordRing (Q.coeff 0) = 0 := by
      have h := congrArg (Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b) hsplit
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at h
      rw [h, hQeval]
    set w : Γ.CoordRing := Polynomial.eval₂ (algebraMap (Polynomial ℂ) Γ.CoordRing) b Q.divX
    have hbw : algebraMap Γ.CoordRing Γ.FuncField b * algebraMap Γ.CoordRing Γ.FuncField w =
        -(Γ.polyToFuncField (Q.coeff 0)) := by
      have hmap := congrArg (algebraMap Γ.CoordRing Γ.FuncField) heval_split
      simp only [map_add, map_mul, map_zero] at hmap
      exact eq_neg_of_add_eq_zero_left hmap
    have hb_ne_L : algebraMap Γ.CoordRing Γ.FuncField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Γ.CoordRing Γ.FuncField)).mpr hb
    have hQ0_ne_L : Γ.polyToFuncField (Q.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ Γ.polyToFuncField_injective).mpr hQ0
    have hinv_eq : (algebraMap Γ.CoordRing Γ.FuncField b)⁻¹ =
        (-(algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff 0))⁻¹) •
          algebraMap Γ.CoordRing Γ.FuncField w := by
      rw [Algebra.smul_def, map_neg, map_inv₀]
      have h1 : algebraMap (RatFunc ℂ) Γ.FuncField
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff 0)) =
          Γ.polyToFuncField (Q.coeff 0) :=
        IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective (Q.coeff 0)
      rw [h1]
      apply mul_left_cancel₀ hb_ne_L
      rw [mul_inv_cancel₀ hb_ne_L]
      calc
        (1 : Γ.FuncField)
          = (-(Γ.polyToFuncField (Q.coeff 0))⁻¹) * (-(Γ.polyToFuncField (Q.coeff 0))) := by
            rw [neg_mul_neg, inv_mul_cancel₀ hQ0_ne_L]
        _ = (-(Γ.polyToFuncField (Q.coeff 0))⁻¹) *
              (algebraMap Γ.CoordRing Γ.FuncField b * algebraMap Γ.CoordRing Γ.FuncField w) := by
            rw [hbw]
        _ = algebraMap Γ.CoordRing Γ.FuncField b *
              (-(Γ.polyToFuncField (Q.coeff 0))⁻¹ *
                algebraMap Γ.CoordRing Γ.FuncField w) := by ring
    rw [hinv_eq]
    exact Submodule.smul_mem _ _ (hspan_coord w)
  have htop : Submodule.span (RatFunc ℂ)
      (algebraMap Γ.CoordRing Γ.FuncField '' (S : Set Γ.CoordRing)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Localization.induction_on x ?_
    rintro ⟨a, b⟩
    have hmk : Localization.mk a b =
        algebraMap Γ.CoordRing Γ.FuncField a * (algebraMap Γ.CoordRing Γ.FuncField b.1)⁻¹ := by
      rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div, div_eq_mul_inv]
    rw [hmk]
    have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hbi := hinv_mem b.1 hb_ne
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hbi
    · rintro _ ⟨s, _, rfl⟩
      rw [← map_mul]
      exact hspan_coord (a * s)
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hu
  exact Module.Finite.of_fg_top
    ⟨S.image (algebraMap Γ.CoordRing Γ.FuncField), by
      simpa [Finset.coe_image] using htop⟩

/-- Explicit regular Bézout pullback `ω_E_pullback : Ω_Γ` of `ω_E = dx / (2y)` along
`WeierstrassCoordRing ℂ A B →ₐ[ℂ] L_Γ`, using `SmoothCurveModel.omegaE_regular_on_affine`. -/
def omegaE_pullback : Γ.DiffModule :=
  let U := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose
  let V := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose_spec.choose
  ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord) • Γ.d_ext Γ.xCoord +
    (Polynomial.aeval Γ.xCoord V) • Γ.d_ext Γ.yCoord

/-- Differentiating the Weierstrass equation `y² = x³ + A x + B` in `Ω_Γ` gives
`(2 * y) • d y = (3 * x² + A) • d x`. -/
lemma two_y_smul_dy_eq :
    (2 * Γ.yCoord) • Γ.d_ext Γ.yCoord =
      (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) • Γ.d_ext Γ.xCoord := by
  have hd := congrArg Γ.d_ext Γ.weierstrass_rel
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_zero, add_zero] at hd
  have h2 : (2 : Γ.FuncField) = ((2 : ℕ) : Γ.FuncField) := by norm_cast
  have h3 : (3 : Γ.FuncField) = ((3 : ℕ) : Γ.FuncField) := by norm_cast
  have hlhs : (2 * Γ.yCoord) • Γ.d_ext Γ.yCoord = (2 : ℕ) • (Γ.yCoord ^ 1 • Γ.d_ext Γ.yCoord) := by
    rw [pow_one, mul_smul, h2, Nat.cast_smul_eq_nsmul]
  have hrhs : (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) • Γ.d_ext Γ.xCoord =
      (3 : ℕ) • (Γ.xCoord ^ 2 • Γ.d_ext Γ.xCoord) +
        algebraMap ℂ Γ.FuncField A • Γ.d_ext Γ.xCoord := by
    rw [add_smul, mul_smul, h3, Nat.cast_smul_eq_nsmul]
  rw [hlhs, hrhs]
  simpa using hd

/-- `(2 * y) • ω_E_pullback = d_ext x` holds unconditionally in `Ω_Γ`. -/
theorem two_y_smul_omegaE_pullback :
    (2 * Γ.yCoord) • Γ.omegaE_pullback = Γ.d_ext Γ.xCoord := by
  unfold omegaE_pullback
  set U := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose
  set V := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose_spec.choose
  have hUV : U * (X ^ 3 + C A * X + C B) + V * (3 * X ^ 2 + C A) = 1 :=
    (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose_spec.choose_spec
  have heval := congrArg (Polynomial.aeval Γ.xCoord) hUV
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    map_ofNat] at heval
  rw [← Γ.weierstrass_rel] at heval
  have h2ne : (2 : Γ.FuncField) ≠ 0 := by
    have : (2 : Γ.FuncField) = algebraMap ℂ Γ.FuncField (2 : ℂ) := by rw [map_ofNat]
    rw [this]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  rw [smul_add, smul_smul, smul_smul]
  have hterm2 :
      (2 * Γ.yCoord * Polynomial.aeval Γ.xCoord V) • Γ.d_ext Γ.yCoord =
        (Polynomial.aeval Γ.xCoord V * (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A)) •
          Γ.d_ext Γ.xCoord := by
    rw [mul_comm (2 * Γ.yCoord), mul_smul, Γ.two_y_smul_dy_eq, smul_smul]
  rw [hterm2, ← add_smul]
  have hcoeff :
      2 * Γ.yCoord * ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord) +
        Polynomial.aeval Γ.xCoord V * (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) = 1 := by
    have hcancel : 2 * Γ.yCoord * ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord) =
        Polynomial.aeval Γ.xCoord U * Γ.yCoord ^ 2 := by
      field_simp [h2ne]
    rw [hcancel]
    exact heval
  rw [hcoeff, one_smul]

/-- `(3 * x² + A) • ω_E_pullback = d_ext y` holds unconditionally in `Ω_Γ`. -/
theorem cubicDeriv_smul_omegaE_pullback :
    (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) • Γ.omegaE_pullback = Γ.d_ext Γ.yCoord := by
  unfold omegaE_pullback
  set U := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose
  set V := (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose_spec.choose
  have hUV : U * (X ^ 3 + C A * X + C B) + V * (3 * X ^ 2 + C A) = 1 :=
    (SmoothCurveModel.omegaE_regular_on_affine A B Γ.hΔ).choose_spec.choose_spec
  have heval := congrArg (Polynomial.aeval Γ.xCoord) hUV
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    map_ofNat] at heval
  rw [← Γ.weierstrass_rel] at heval
  have h2ne : (2 : Γ.FuncField) ≠ 0 := by
    have : (2 : Γ.FuncField) = algebraMap ℂ Γ.FuncField (2 : ℂ) := by rw [map_ofNat]
    rw [this]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  rw [smul_add, smul_smul, smul_smul]
  have hterm1 :
      ((3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) *
          ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord)) • Γ.d_ext Γ.xCoord =
        (Polynomial.aeval Γ.xCoord U * Γ.yCoord ^ 2) • Γ.d_ext Γ.yCoord := by
    have hrearr :
        (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) *
            ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord) =
          ((2 : Γ.FuncField)⁻¹ * Polynomial.aeval Γ.xCoord U * Γ.yCoord) *
            (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) := by ring
    rw [hrearr, mul_smul, ← Γ.two_y_smul_dy_eq, smul_smul]
    congr 1
    field_simp [h2ne]
  rw [hterm1, ← add_smul]
  have hcoeff :
      Polynomial.aeval Γ.xCoord U * Γ.yCoord ^ 2 +
        (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A) * Polynomial.aeval Γ.xCoord V = 1 := by
    rw [mul_comm (3 * Γ.xCoord ^ 2 + algebraMap ℂ Γ.FuncField A)]
    exact heval
  rw [hcoeff, one_smul]

/-- Whenever `y ≠ 0` in `L_Γ`, `ω_E_pullback = (2 * y)⁻¹ • d_ext x`. -/
theorem omegaE_pullback_eq_inv_two_y_smul (hy : Γ.yCoord ≠ 0) :
    Γ.omegaE_pullback = (2 * Γ.yCoord)⁻¹ • Γ.d_ext Γ.xCoord := by
  have h2ne : (2 : Γ.FuncField) ≠ 0 := by
    have : (2 : Γ.FuncField) = algebraMap ℂ Γ.FuncField (2 : ℂ) := by rw [map_ofNat]
    rw [this]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2y_ne : (2 : Γ.FuncField) * Γ.yCoord ≠ 0 := mul_ne_zero h2ne hy
  rw [← Γ.two_y_smul_omegaE_pullback, smul_smul, inv_mul_cancel₀ h2y_ne, one_smul]

/-- Every element of `L_Γ` is algebraic over `ℂ(z)` whenever `z ∈ L_Γ` is transcendental over `ℂ`
(transcendence degree `1` exchange lemma). -/
lemma isAlgebraic_over_any_transcendental
    {z : Γ.FuncField} (hz_trans : Transcendental ℂ z) :
    ∀ w : Γ.FuncField, ∃ P : Polynomial (Polynomial ℂ), P ≠ 0 ∧
      (P.map (Polynomial.aeval z).toRingHom).eval w = 0 := by
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  have : IsScalarTower ℂ (RatFunc ℂ) Γ.FuncField := isScalarTower_C_ratFunc_func Γ
  have : FunctionField ℂ Γ.FuncField := Γ.concreteCurve_functionField
  have hz_int : IsIntegral (RatFunc ℂ) z := Algebra.IsIntegral.isIntegral z
  obtain ⟨Qz, hQz_monic, hQz_eval⟩ := hz_int
  have hex_Fz : ∃ Fz : Polynomial (Polynomial ℂ), Fz ≠ 0 ∧
      Polynomial.eval₂ Γ.polyToFuncField z Fz = 0 := by
    let D : Polynomial ℂ := ∏ i ∈ Qz.support, (Qz.coeff i).denom
    let Fz : Polynomial (Polynomial ℂ) :=
      ∑ i ∈ Qz.support,
        Polynomial.monomial i (Qz.coeff i).num *
          Polynomial.C (∏ j ∈ Qz.support.erase i, (Qz.coeff j).denom)
    refine ⟨Fz, ?_, ?_⟩
    · intro h0
      have hdeg : Qz.coeff Qz.natDegree = 1 := hQz_monic.leadingCoeff
      have hsupp : Qz.natDegree ∈ Qz.support := by
        rw [Polynomial.mem_support_iff, hdeg]
        exact one_ne_zero
      have hsingle :
          Fz.coeff Qz.natDegree =
            (Qz.coeff Qz.natDegree).num *
              ∏ j ∈ Qz.support.erase Qz.natDegree, (Qz.coeff j).denom := by
        simp only [Fz, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single Qz.natDegree]
        · rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_monomial_same, mul_comm]
        · intro b _ hbn
          rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
          simp [hbn]
        · intro h; exact absurd hsupp h
      have hnum_ne : (Qz.coeff Qz.natDegree).num ≠ 0 := by
        intro hnum0
        have hq : Qz.coeff Qz.natDegree = 0 := by
          rw [← RatFunc.num_div_denom (Qz.coeff Qz.natDegree), hnum0, map_zero, zero_div]
        exact one_ne_zero (hdeg.symm.trans hq)
      have hprod_ne : (∏ j ∈ Qz.support.erase Qz.natDegree, (Qz.coeff j).denom) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
      rw [h0, Polynomial.coeff_zero] at hsingle
      exact mul_ne_zero hnum_ne hprod_ne hsingle.symm
    · have hsum_eq :
          Polynomial.eval₂ Γ.polyToFuncField z Fz =
            Γ.polyToFuncField D * Polynomial.eval₂ (algebraMap (RatFunc ℂ) Γ.FuncField) z Qz := by
        simp only [Fz, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_monomial,
          Polynomial.eval₂_C]
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hDi : D = (Qz.coeff i).denom * ∏ j ∈ Qz.support.erase i, (Qz.coeff j).denom :=
          (Finset.mul_prod_erase Qz.support (fun j => (Qz.coeff j).denom) hi).symm
        have hrf :
            algebraMap (RatFunc ℂ) Γ.FuncField (Qz.coeff i) *
              Γ.polyToFuncField (Qz.coeff i).denom =
            Γ.polyToFuncField (Qz.coeff i).num := by
          have hnd : (Qz.coeff i) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).denom =
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).num := by
            calc
              (Qz.coeff i) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).denom
                = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).num /
                    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).denom) *
                    algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).denom := by
                  rw [RatFunc.num_div_denom]
              _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Qz.coeff i).num :=
                  div_mul_cancel₀ _
                    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
                      (RatFunc.denom_ne_zero _))
          have hm := congrArg (algebraMap (RatFunc ℂ) Γ.FuncField) hnd
          simp only [map_mul] at hm
          have hcomp : ∀ r : Polynomial ℂ,
              algebraMap (RatFunc ℂ) Γ.FuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) r) =
                Γ.polyToFuncField r := fun r =>
            IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective r
          rw [hcomp, hcomp] at hm
          exact hm
        rw [hDi, map_mul]
        calc
          Γ.polyToFuncField (Qz.coeff i).num * z ^ i *
              Γ.polyToFuncField (∏ j ∈ Qz.support.erase i, (Qz.coeff j).denom)
            = (algebraMap (RatFunc ℂ) Γ.FuncField (Qz.coeff i) *
                Γ.polyToFuncField (Qz.coeff i).denom) * z ^ i *
                Γ.polyToFuncField (∏ j ∈ Qz.support.erase i, (Qz.coeff j).denom) := by
              rw [hrf]
          _ = Γ.polyToFuncField (Qz.coeff i).denom *
                Γ.polyToFuncField (∏ j ∈ Qz.support.erase i, (Qz.coeff j).denom) *
                (algebraMap (RatFunc ℂ) Γ.FuncField (Qz.coeff i) * z ^ i) := by ring
      rw [hsum_eq, hQz_eval, mul_zero]
  obtain ⟨Fz, hFz_ne, hFz_eval⟩ := hex_Fz
  have hinj_z : Function.Injective (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] Γ.FuncField) := by
    intro p q hpq
    by_contra hne
    exact hz_trans ⟨p - q, sub_ne_zero.mpr hne, by simp [hpq]⟩
  let ιz : RatFunc ℂ →+* Γ.FuncField := IsFractionRing.lift (K := RatFunc ℂ) hinj_z
  have hιz_poly : ∀ p : Polynomial ℂ, ιz (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      Polynomial.aeval z p := fun p =>
    IsFractionRing.lift_algebraMap (K := RatFunc ℂ) hinj_z p
  let dT : ℕ := Fz.support.sup (fun i => (Fz.coeff i).natDegree)
  let Gt : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (dT + 1),
      Polynomial.monomial j (∑ i ∈ Fz.support, Polynomial.monomial i ((Fz.coeff i).coeff j))
  have hGt_ne : Gt ≠ 0 := by
    intro h0
    rcases Polynomial.support_nonempty.mpr hFz_ne with ⟨i, hi⟩
    have hci_ne : Fz.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hex_j : ∃ j, (Fz.coeff i).coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hci_ne
      ext j
      exact hall j
    rcases hex_j with ⟨j, hij_ne⟩
    have hj_le : j ≤ dT := by
      have hj_deg : j ≤ (Fz.coeff i).natDegree := Polynomial.le_natDegree_of_ne_zero hij_ne
      exact le_trans hj_deg (Finset.le_sup (f := fun k => (Fz.coeff k).natDegree) hi)
    have hj_mem : j ∈ Finset.range (dT + 1) := Finset.mem_range.mpr (by omega)
    have hGt_j : Gt.coeff j = ∑ r ∈ Fz.support, Polynomial.monomial r ((Fz.coeff r).coeff j) := by
      simp only [Gt, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · exact Polynomial.coeff_monomial_same j _
      · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
      · intro h; exact absurd hj_mem h
    have hGt_ji : (Gt.coeff j).coeff i = (Fz.coeff i).coeff j := by
      rw [hGt_j, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · exact Polynomial.coeff_monomial_same i _
      · intro r _ hri; simp [Polynomial.coeff_monomial, hri]
      · intro h; exact absurd hi h
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hGt_ji
    exact hij_ne hGt_ji.symm
  have ht_alg_z :
      Polynomial.eval₂ (Polynomial.aeval z).toRingHom (algebraMap Γ.CoordRing Γ.FuncField Γ.t) Gt = 0 := by
    have hswap :
        Polynomial.eval₂ (Polynomial.aeval z).toRingHom (algebraMap Γ.CoordRing Γ.FuncField Γ.t) Gt =
          Polynomial.eval₂ Γ.polyToFuncField z Fz := by
      simp only [Gt, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have hterm : ∀ j ∈ Finset.range (dT + 1),
          (Polynomial.aeval z).toRingHom
              (∑ i ∈ Fz.support, Polynomial.monomial i ((Fz.coeff i).coeff j)) *
            (algebraMap Γ.CoordRing Γ.FuncField Γ.t) ^ j =
          ∑ i ∈ Fz.support,
            algebraMap ℂ Γ.FuncField ((Fz.coeff i).coeff j) *
              (algebraMap Γ.CoordRing Γ.FuncField Γ.t) ^ j * z ^ i := by
        intro j _
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Polynomial.aeval z (Polynomial.monomial i ((Fz.coeff i).coeff j)) * _ = _
        rw [Polynomial.aeval_monomial]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_mul]
      congr 1
      change ∑ j ∈ Finset.range (dT + 1), _ =
        algebraMap Γ.CoordRing Γ.FuncField (Polynomial.aeval Γ.t (Fz.coeff i))
      have hdeg_le : (Fz.coeff i).natDegree ≤ dT :=
        Finset.le_sup (f := fun k => (Fz.coeff k).natDegree) hi
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow, IsScalarTower.algebraMap_apply ℂ Γ.CoordRing Γ.FuncField]
    rw [hswap, hFz_eval]
  -- Switch the active `RatFunc ℂ`-algebra on `L_Γ` to `ιz.toAlgebra` to show `L_Γ` is algebraic over `ℂ(z)`.
  intro w
  have hw_int_t : @IsIntegral (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField w :=
    @Algebra.IsIntegral.isIntegral (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField _ w
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := ιz.toAlgebra
  have ht_isAlg : IsAlgebraic (RatFunc ℂ) (algebraMap Γ.CoordRing Γ.FuncField Γ.t) := by
    refine ⟨Gt.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)), ?_, ?_⟩
    · intro h0
      exact hGt_ne (Polynomial.map_injective _
        (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc ℂ) Γ.FuncField).comp
          (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] Γ.FuncField).toRingHom :=
        RingHom.ext hιz_poly
      rw [hcomp]
      exact ht_alg_z
  let Kzt : IntermediateField (RatFunc ℂ) Γ.FuncField :=
    IntermediateField.adjoin (RatFunc ℂ) {algebraMap Γ.CoordRing Γ.FuncField Γ.t}
  have : Algebra.IsAlgebraic (RatFunc ℂ) Kzt := by
    have hfin : FiniteDimensional (RatFunc ℂ) Kzt :=
      IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp ht_isAlg)
    exact Algebra.IsAlgebraic.of_finite (RatFunc ℂ) Kzt
  have hrat_mem : ∀ r : RatFunc ℂ, Γ.ratFuncToFuncField r ∈ Kzt := by
    intro r
    have hpoly_mem : ∀ p : Polynomial ℂ, Γ.polyToFuncField p ∈ Kzt := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]; exact Kzt.add_mem hp hq
      | monomial n c =>
        have hmeq : Γ.polyToFuncField (Polynomial.monomial n c) =
            ιz (algebraMap ℂ (RatFunc ℂ) c) *
              (algebraMap Γ.CoordRing Γ.FuncField Γ.t) ^ n := by
          have hc : ιz (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ Γ.FuncField c := by
            rw [RatFunc.algebraMap_eq_C]
            exact (hιz_poly (Polynomial.C c)).trans (Polynomial.aeval_C z c)
          rw [hc]
          simp [polyToFuncField, polyToCoord, Polynomial.aeval_monomial,
            IsScalarTower.algebraMap_apply ℂ Γ.CoordRing Γ.FuncField]
        rw [hmeq]
        refine Kzt.mul_mem (Kzt.algebraMap_mem _) (Kzt.pow_mem ?_ n)
        exact IntermediateField.subset_adjoin (RatFunc ℂ) _ (Set.mem_singleton _)
    rw [← RatFunc.num_div_denom r, map_div₀]
    have h1 := IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective r.num
    have h2 := IsFractionRing.lift_algebraMap (K := RatFunc ℂ) Γ.polyToFuncField_injective r.denom
    change Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) r.num) /
      Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) r.denom) ∈ Kzt
    unfold ratFuncToFuncField
    rw [h1, h2]
    exact Kzt.div_mem (hpoly_mem r.num) (hpoly_mem r.denom)
  have hw_alg_Kzt : IsAlgebraic Kzt w := by
    rcases hw_int_t with ⟨Pw, hPw_monic, hPw_eval⟩
    let liftHom : RatFunc ℂ →+* Kzt :=
      { toFun := fun r => ⟨Γ.ratFuncToFuncField r, hrat_mem r⟩
        map_one' := Subtype.ext (map_one _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun r s => Subtype.ext (map_add _ _ _)
        map_mul' := fun r s => Subtype.ext (map_mul _ _ _) }
    refine ⟨Pw.map liftHom, (hPw_monic.map liftHom).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPw_eval
  have : Algebra.IsIntegral (RatFunc ℂ) Kzt := Algebra.IsAlgebraic.isIntegral
  have hw_int_z : IsIntegral (RatFunc ℂ) w :=
    isIntegral_trans (R := RatFunc ℂ) (A := Kzt) (B := Γ.FuncField)
      (hx := isAlgebraic_iff_isIntegral.mp hw_alg_Kzt)
  have hw_alg_z : IsAlgebraic (RatFunc ℂ) w := isAlgebraic_iff_isIntegral.mpr hw_int_z
  rcases hw_alg_z with ⟨Pw, hPw_ne, hPw_eval⟩
  let Dw : Polynomial ℂ := ∏ i ∈ Pw.support, (Pw.coeff i).denom
  let Fw : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ Pw.support,
      Polynomial.monomial i (Pw.coeff i).num *
        Polynomial.C (∏ j ∈ Pw.support.erase i, (Pw.coeff j).denom)
  refine ⟨Fw, ?_, ?_⟩
  · intro h0
    rcases Polynomial.support_nonempty.mpr hPw_ne with ⟨i₀, hi₀⟩
    have hci₀ : Pw.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
    have hnum_ne : (Pw.coeff i₀).num ≠ 0 := by
      intro hnum0
      apply hci₀
      rw [← RatFunc.num_div_denom (Pw.coeff i₀), hnum0, map_zero, zero_div]
    have hprod_ne : (∏ j ∈ Pw.support.erase i₀, (Pw.coeff j).denom) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
    have hsingle :
        Fw.coeff i₀ = (Pw.coeff i₀).num * ∏ j ∈ Pw.support.erase i₀, (Pw.coeff j).denom := by
      simp only [Fw, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i₀]
      · rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_monomial_same, mul_comm]
      · intro b _ hbi
        rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
        simp [hbi]
      · intro h; exact absurd hi₀ h
    rw [h0, Polynomial.coeff_zero] at hsingle
    exact mul_ne_zero hnum_ne hprod_ne hsingle.symm
  · rw [Polynomial.eval_map]
    have hsum_eq :
        Polynomial.eval₂ (Polynomial.aeval z).toRingHom w Fw =
          Polynomial.aeval z Dw *
            Polynomial.eval₂ (algebraMap (RatFunc ℂ) Γ.FuncField) w Pw := by
      simp only [Fw, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_monomial,
        Polynomial.eval₂_C]
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hDi : Dw = (Pw.coeff i).denom * ∏ j ∈ Pw.support.erase i, (Pw.coeff j).denom :=
        (Finset.mul_prod_erase Pw.support (fun j => (Pw.coeff j).denom) hi).symm
      have hrf :
          ιz (Pw.coeff i) * Polynomial.aeval z (Pw.coeff i).denom =
            Polynomial.aeval z (Pw.coeff i).num := by
        have hnd : (Pw.coeff i) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).denom =
            algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).num := by
          calc
            (Pw.coeff i) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).denom
              = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).num /
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).denom) *
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).denom := by
                rw [RatFunc.num_div_denom]
            _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Pw.coeff i).num :=
                div_mul_cancel₀ _
                  ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
                    (RatFunc.denom_ne_zero _))
        have hm := congrArg ιz hnd
        simp only [map_mul, hιz_poly] at hm
        exact hm
      rw [hDi, map_mul]
      change (Polynomial.aeval z) (Pw.coeff i).num * w ^ i *
          (Polynomial.aeval z) (∏ j ∈ Pw.support.erase i, (Pw.coeff j).denom) =
        (Polynomial.aeval z) (Pw.coeff i).denom *
          (Polynomial.aeval z) (∏ j ∈ Pw.support.erase i, (Pw.coeff j).denom) *
          (ιz (Pw.coeff i) * w ^ i)
      rw [← hrf]
      ring
    rw [hsum_eq, ← Polynomial.aeval_def, hPw_eval, mul_zero]

/-- **Nonvanishing of `ω_E_pullback` when `π_E` is nonconstant on `Γ`**:
If `xCoord` is transcendental over `ℂ` in `L_Γ` (equivalently, `xCoord` is nonconstant),
then `d_ext xCoord ≠ 0` and `ω_E_pullback ≠ 0` in `Ω_Γ`. -/
theorem omegaE_pullback_ne_zero_of_nonconst
    (hx_trans : Transcendental ℂ Γ.xCoord) :
    Γ.omegaE_pullback ≠ 0 := by
  have hdx : Γ.d_ext Γ.xCoord ≠ 0 :=
    kaehler_D_ne_zero_of_isAlgebraic_over_transcendental hx_trans
      (Γ.isAlgebraic_over_any_transcendental hx_trans)
  intro h0
  have h := Γ.two_y_smul_omegaE_pullback
  rw [h0, smul_zero] at h
  exact hdx h.symm

/-- Contrapositive: if `ω_E_pullback = 0` in `Ω_Γ`, then `xCoord` is algebraic over `ℂ` and hence
constant on `Γ` (`∃ c : ℂ, xCoord = algebraMap ℂ L_Γ c`). -/
theorem xCoord_const_of_omegaE_pullback_eq_zero
    (h0 : Γ.omegaE_pullback = 0) :
    IsIntegral ℂ Γ.xCoord ∧ ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c := by
  have hnot_trans : ¬ Transcendental ℂ Γ.xCoord := fun ht =>
    Γ.omegaE_pullback_ne_zero_of_nonconst ht h0
  have halg : IsAlgebraic ℂ Γ.xCoord := by
    unfold Transcendental at hnot_trans
    push Not at hnot_trans
    exact hnot_trans
  have hint : IsIntegral ℂ Γ.xCoord := isAlgebraic_iff_isIntegral.mp halg
  exact ⟨hint, eq_algebraMap_of_isIntegral_algClosed hint⟩

end ConcreteCurveModel

end ConcreteCurveModel

/-! ### Section 4: Concrete Conormal RREF & Descending Chain (`concrete_conormal_rref_dichotomy`) -/

section ConormalRREF

/-- One step of the derivation-vanishing ideal chain in `EllipticAffineRing ℂ A B m`:
`I ↦ I + ⟨D_a f | f ∈ I, a ∈ Fin (m + 1)⟩`. -/
def derivStep {A B : ℂ} {m : ℕ} (I : Ideal (EllipticAffineRing ℂ A B m)) :
    Ideal (EllipticAffineRing ℂ A B m) :=
  I ⊔ Ideal.span { g | ∃ (a : Fin (m + 1)) (f : EllipticAffineRing ℂ A B m),
    f ∈ I ∧ g = frameD a f }

/-- The ascending derivation-vanishing chain `I_0 ⊆ I_1 ⊆ I_2 ⊆ ...` in
`EllipticAffineRing ℂ A B m`. -/
def derivChain {A B : ℂ} {m : ℕ} (I₀ : Ideal (EllipticAffineRing ℂ A B m)) :
    ℕ → Ideal (EllipticAffineRing ℂ A B m)
  | 0 => I₀
  | r + 1 => derivStep (derivChain I₀ r)

lemma derivChain_step_le {A B : ℂ} {m : ℕ} (I₀ : Ideal (EllipticAffineRing ℂ A B m)) (r : ℕ) :
    derivChain I₀ r ≤ derivChain I₀ (r + 1) :=
  le_sup_left

lemma derivChain_mono {A B : ℂ} {m : ℕ} (I₀ : Ideal (EllipticAffineRing ℂ A B m)) :
    Monotone (derivChain I₀) :=
  monotone_nat_of_le_succ (derivChain_step_le I₀)

/-- General descending-column RREF existence for any `K`-subspace `W ⊆ (Fin d → K)` over a field `K`:
there exist `k : ℕ`, `M : Matrix (Fin k) (Fin d) K`, and `piv : Fin k → Fin d` with
`piv` injective, `M r (piv r) = 1`, `M r (piv s) = 0` (`r ≠ s`), `M r j = 0` (`piv r < j`),
and `Submodule.span K (Set.range M) = W`. -/
lemma exists_descRREF_aux {K : Type*} [Field K] :
    ∀ (d : ℕ) (W : Submodule K (Fin d → K)),
      ∃ (k : ℕ) (M : Matrix (Fin k) (Fin d) K) (piv : Fin k → Fin d),
        Function.Injective piv ∧
        (∀ r : Fin k, M r (piv r) = 1) ∧
        (∀ r s : Fin k, r ≠ s → M r (piv s) = 0) ∧
        (∀ r : Fin k, ∀ j : Fin d, piv r < j → M r j = 0) ∧
        Submodule.span K (Set.range M) = W := by
  intro d
  induction d with
  | zero =>
    intro W
    refine ⟨0, Matrix.of fun r _ => Fin.elim0 r, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, _⟩
      exact Fin.elim0 r
    · intro v _
      have hv : v = 0 := funext fun j => Fin.elim0 j
      rw [hv]
      exact Submodule.zero_mem _
  | succ d ih =>
    intro W
    let emb : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) :=
      { toFun := fun v => Fin.snoc v 0
        map_add' := fun u v => by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        map_smul' := fun c v => by
          ext j
          refine Fin.lastCases ?_ (fun i => ?_) j <;> simp }
    let W' : Submodule K (Fin d → K) := W.comap emb
    obtain ⟨k', M', piv', hpiv'_inj, hpiv'_one, hpiv'_zero, hpiv'_left, hspan'⟩ := ih W'
    by_cases hlast : ∃ v ∈ W, v (Fin.last d) ≠ 0
    · rcases hlast with ⟨v, hvW, hv_last⟩
      let v1 : Fin (d + 1) → K := (v (Fin.last d))⁻¹ • v
      have hv1W : v1 ∈ W := W.smul_mem _ hvW
      have hv1_last : v1 (Fin.last d) = 1 := by
        simp [v1, inv_mul_cancel₀ hv_last]
      let v0 : Fin (d + 1) → K :=
        v1 - ∑ r : Fin k', v1 (Fin.castSucc (piv' r)) • emb (M' r)
      have hM'W : ∀ r : Fin k', emb (M' r) ∈ W := by
        intro r
        have hr : M' r ∈ W' := by
          rw [← hspan']
          exact Submodule.subset_span ⟨r, rfl⟩
        exact hr
      have hv0W : v0 ∈ W :=
        W.sub_mem hv1W (W.sum_mem fun r _ => W.smul_mem _ (hM'W r))
      have hv0_last : v0 (Fin.last d) = 1 := by
        simp only [v0, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, emb,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, mul_zero, Finset.sum_const_zero,
          sub_zero, hv1_last]
      have hv0_piv : ∀ s : Fin k', v0 (Fin.castSucc (piv' s)) = 0 := by
        intro s
        simp only [v0, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, emb,
          LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
        rw [Finset.sum_eq_single s]
        · rw [hpiv'_one s, mul_one, sub_self]
        · intro r _ hrs
          rw [hpiv'_zero r s hrs, mul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      let M : Matrix (Fin (k' + 1)) (Fin (d + 1)) K :=
        Matrix.of (Fin.cons v0 (fun r => emb (M' r)))
      let piv : Fin (k' + 1) → Fin (d + 1) :=
        Fin.cons (Fin.last d) (fun r => Fin.castSucc (piv' r))
      have hM0 : M 0 = v0 := funext fun _ => rfl
      have hMsucc : ∀ r' : Fin k', M r'.succ = emb (M' r') := fun _ => funext fun _ => rfl
      refine ⟨k' + 1, M, piv, ?_, ?_, ?_, ?_, ?_⟩
      · intro r s
        refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
        · intro _; rfl
        · intro hrs
          simp only [piv, Fin.cons_zero, Fin.cons_succ] at hrs
          exact absurd hrs.symm (Fin.castSucc_ne_last _)
        · intro hrs
          simp only [piv, Fin.cons_zero, Fin.cons_succ] at hrs
          exact absurd hrs (Fin.castSucc_ne_last _)
        · intro hrs
          simp only [piv, Fin.cons_succ] at hrs
          exact congrArg Fin.succ (hpiv'_inj (Fin.castSucc_injective d hrs))
      · intro r
        refine Fin.cases ?_ (fun r' => ?_) r
        · simpa [M, piv] using hv0_last
        · simp [M, piv, emb, hpiv'_one r']
      · intro r s
        refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
        · intro hrs; exact absurd rfl hrs
        · intro _; simpa [M, piv] using hv0_piv s'
        · intro _; simp [M, piv, emb]
        · intro hrs
          have hne : r' ≠ s' := fun h => hrs (congrArg Fin.succ h)
          simp [M, piv, emb, hpiv'_zero r' s' hne]
      · intro r j
        refine Fin.cases ?_ (fun r' => ?_) r
        · intro hj
          simp only [piv, Fin.cons_zero] at hj
          exact absurd hj (not_lt.mpr (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _; simp [M, emb]
          · intro hj
            simp only [piv, Fin.cons_succ, Fin.castSucc_lt_castSucc_iff] at hj
            simp [M, emb, hpiv'_left r' j' hj]
      · apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          refine Fin.cases ?_ (fun r' => ?_) r
          · rw [hM0]; exact hv0W
          · rw [hMsucc r']; exact hM'W r'
        · intro w hwW
          let w_rem : Fin (d + 1) → K := w - w (Fin.last d) • v0
          have hw_rem_W : w_rem ∈ W := W.sub_mem hwW (W.smul_mem _ hv0W)
          have hw_rem_last : w_rem (Fin.last d) = 0 := by
            simp [w_rem, hv0_last]
          let w_init : Fin d → K := Fin.init w_rem
          have hw_emb : emb w_init = w_rem := by
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [emb, hw_rem_last]
            · simp [emb, w_init, Fin.init_def]
          have hw_init_W' : w_init ∈ W' := by
            change emb w_init ∈ W
            rw [hw_emb]
            exact hw_rem_W
          have hw_init_span : w_init ∈ Submodule.span K (Set.range M') := by
            rw [hspan']; exact hw_init_W'
          have hw_rem_span : w_rem ∈ Submodule.span K (Set.range M) := by
            rw [← hw_emb]
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_init_span
            · rintro _ ⟨r', rfl⟩
              exact Submodule.subset_span ⟨r'.succ, hMsucc r'⟩
            · simp
            · intro a b _ _ ha hb
              rw [map_add]; exact Submodule.add_mem _ ha hb
            · intro c a _ ha
              rw [map_smul]; exact Submodule.smul_mem _ c ha
          have hv0_span : v0 ∈ Submodule.span K (Set.range M) :=
            Submodule.subset_span ⟨0, hM0⟩
          have hw_eq : w = w_rem + w (Fin.last d) • v0 := by
            simp [w_rem]
          rw [hw_eq]
          exact Submodule.add_mem _ hw_rem_span (Submodule.smul_mem _ _ hv0_span)
    · push Not at hlast
      let M : Matrix (Fin k') (Fin (d + 1)) K := Matrix.of fun r => emb (M' r)
      let piv : Fin k' → Fin (d + 1) := fun r => Fin.castSucc (piv' r)
      have hMr : ∀ r : Fin k', M r = emb (M' r) := fun _ => funext fun _ => rfl
      refine ⟨k', M, piv,
        (Fin.castSucc_injective d).comp hpiv'_inj,
        fun r => by simp [M, piv, emb, hpiv'_one r],
        fun r s hrs => by simp [M, piv, emb, hpiv'_zero r s hrs],
        fun r j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; simp [M, emb]
        · intro hj
          simp only [piv, Fin.castSucc_lt_castSucc_iff] at hj
          simp [M, emb, hpiv'_left r j' hj]
      · apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          rw [hMr r]
          have hr : M' r ∈ W' := by rw [← hspan']; exact Submodule.subset_span ⟨r, rfl⟩
          exact hr
        · intro w hwW
          have hw_last : w (Fin.last d) = 0 := hlast w hwW
          let w_init : Fin d → K := Fin.init w
          have hw_emb : emb w_init = w := by
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [emb, hw_last]
            · simp [emb, w_init, Fin.init_def]
          have hw_init_span : w_init ∈ Submodule.span K (Set.range M') := by
            rw [hspan']
            change emb w_init ∈ W
            rw [hw_emb]
            exact hwW
          rw [← hw_emb]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_init_span
          · rintro _ ⟨r, rfl⟩
            exact Submodule.subset_span ⟨r, hMr r⟩
          · simp
          · intro a b _ _ ha hb
            rw [map_add]; exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Every `K`-subspace `W ⊆ (Fin (m + 1) → K)` has a basis forming the rows of a descending-column
RREF matrix (`NormalBasis.IsDescRREF M piv`), with `1 ≤ k` whenever `W ≠ ⊥`. -/
theorem exists_descRREF_of_submodule {K : Type*} [Field K] {m : ℕ}
    (W : Submodule K (Fin (m + 1) → K)) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) K) (piv : Fin k → Fin (m + 1)),
      IsDescRREF M piv ∧
      Submodule.span K (Set.range M) = W ∧
      (W ≠ ⊥ → 1 ≤ k) := by
  obtain ⟨k, M, piv, hinj, hone, hzero, hleft, hspan⟩ := exists_descRREF_aux (m + 1) W
  refine ⟨k, M, piv, ⟨hinj, hone, hzero, hleft⟩, hspan, ?_⟩
  intro hW
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  apply hW
  rw [← hspan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, _⟩
    exact Fin.elim0 r
  · exact bot_le

/-! #### Fundamental Differential Identity on `EllipticAffineRing ℂ A B m` -/

section FundamentalDiffIdentity

variable {A B : ℂ} {m : ℕ}

lemma deltaCoeff_monomial (d : Fin m →₀ ℕ) (a : WeierstrassCoordRing ℂ A B) :
    deltaCoeff (MvPolynomial.monomial d a : EllipticAffineRing ℂ A B m) =
      MvPolynomial.monomial d (WeierstrassCoordRing.delta a) := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_deltaCoeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · simp

/-- `deltaCoeff` is a `ℂ`-derivation on `EllipticAffineRing ℂ A B m` (Leibniz rule). -/
lemma deltaCoeff_mul (P Q : EllipticAffineRing ℂ A B m) :
    deltaCoeff (P * Q) = deltaCoeff P * Q + P * deltaCoeff Q := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [add_mul, deltaCoeff_add, h₁, h₂, deltaCoeff_add, add_mul, add_mul]
    abel
  | monomial d₁ a₁ =>
    induction Q using MvPolynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ =>
      rw [mul_add, deltaCoeff_add, h₁, h₂, deltaCoeff_add, mul_add, mul_add]
      abel
    | monomial d₂ a₂ =>
      rw [MvPolynomial.monomial_mul_monomial, deltaCoeff_monomial, WeierstrassCoordRing.delta_mul,
        map_add, deltaCoeff_monomial, deltaCoeff_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]

lemma deltaCoeff_C (u : WeierstrassCoordRing ℂ A B) :
    deltaCoeff (MvPolynomial.C u : EllipticAffineRing ℂ A B m) =
      MvPolynomial.C (WeierstrassCoordRing.delta u) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_deltaCoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · simp

lemma deltaCoeff_X (i : Fin m) :
    deltaCoeff (MvPolynomial.X i : EllipticAffineRing ℂ A B m) = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_deltaCoeff, MvPolynomial.coeff_X]
  change (if Finsupp.single i 1 = d then (1 : WeierstrassCoordRing ℂ A B) else 0).delta = 0
  split_ifs <;> simp

namespace ConcreteCurveModel

variable (Γ : ConcreteCurveModel A B m)

/-- Helper: exterior derivative of `p(x) ∈ WeierstrassCoordRing ℂ A B` in `Ω_Γ`. -/
lemma kaehler_D_weierstrass_poly (r : Polynomial ℂ) :
    Γ.d_ext (Γ.weierstrassToFuncField ⟨r, 0⟩) =
      Γ.weierstrassToFuncField (WeierstrassCoordRing.delta ⟨r, 0⟩) • Γ.omegaE_pullback := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : (⟨p + q, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p, 0⟩ + ⟨q, 0⟩ := by
      apply WeierstrassCoordRing.ext <;> simp
    rw [h1, map_add, map_add, WeierstrassCoordRing.delta_add, map_add, add_smul, hp, hq]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k =
        ⟨Polynomial.X ^ k, 0⟩ := by
      intro k
      induction k with
      | zero => apply WeierstrassCoordRing.ext <;> simp
      | succ k ih =>
        rw [pow_succ, ih]
        apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
    have hmon : (⟨Polynomial.monomial n c, 0⟩ : WeierstrassCoordRing ℂ A B) =
        WeierstrassCoordRing.ofBase A B c * (WeierstrassCoordRing.xGen A B) ^ n := by
      rw [hpow n]
      apply WeierstrassCoordRing.ext
      · change Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n + _
        simp [Polynomial.C_mul_X_pow_eq_monomial]
      · change (0 : Polynomial ℂ) = Polynomial.C c * 0 + 0 * Polynomial.X ^ n
        simp
    have hdelta_pow : ∀ k : ℕ,
        WeierstrassCoordRing.delta ((WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k) =
          (k : WeierstrassCoordRing ℂ A B) * (WeierstrassCoordRing.xGen A B) ^ (k - 1) *
            WeierstrassCoordRing.delta (WeierstrassCoordRing.xGen A B) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, WeierstrassCoordRing.delta_mul, ih]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_sub_cancel, Nat.cast_succ]
          rw [pow_succ (WeierstrassCoordRing.xGen A B) k']
          ring
    rw [hmon, WeierstrassCoordRing.delta_ofBase_mul, hdelta_pow n, WeierstrassCoordRing.delta_xGen]
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    have hofc : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B c) =
        algebraMap ℂ Γ.FuncField c := Γ.weierstrassToFuncField.commutes c
    rw [hofc, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow]
    change algebraMap ℂ Γ.FuncField c •
        (n • (Γ.xCoord ^ (n - 1) • Γ.d_ext Γ.xCoord)) =
      (algebraMap ℂ Γ.FuncField c *
        ((n : Γ.FuncField) * Γ.xCoord ^ (n - 1) * (2 * Γ.yCoord))) • Γ.omegaE_pullback
    rw [← Γ.two_y_smul_omegaE_pullback, smul_smul,
      ← Nat.cast_smul_eq_nsmul Γ.FuncField n, smul_smul, smul_smul]
    congr 1
    ring

/-- Helper: exterior derivative of `u ∈ WeierstrassCoordRing ℂ A B` in `Ω_Γ`. -/
lemma kaehler_D_weierstrass (u : WeierstrassCoordRing ℂ A B) :
    Γ.d_ext (Γ.weierstrassToFuncField u) =
      Γ.weierstrassToFuncField (WeierstrassCoordRing.delta u) • Γ.omegaE_pullback := by
  have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
  rw [hu, WeierstrassCoordRing.delta_add, WeierstrassCoordRing.delta_mul,
    WeierstrassCoordRing.delta_yGen]
  simp only [map_add, map_mul, map_pow, map_ofNat, Derivation.leibniz, add_smul]
  rw [Γ.kaehler_D_weierstrass_poly u.p, Γ.kaehler_D_weierstrass_poly u.q]
  have hofA : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B A) =
      algebraMap ℂ Γ.FuncField A := Γ.weierstrassToFuncField.commutes A
  have hx : Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B) = Γ.xCoord := rfl
  have hy : Γ.weierstrassToFuncField (WeierstrassCoordRing.yGen A B) = Γ.yCoord := rfl
  rw [hofA, hx, hy, ← Γ.cubicDeriv_smul_omegaE_pullback, smul_smul, smul_smul,
    mul_comm Γ.yCoord]
  abel

/-- **Fundamental Differential Identity on `Γ`**:
For every polynomial `f ∈ EllipticAffineRing ℂ A B m`, its exterior derivative in `Ω_Γ` decomposes
in the dual frame `(ω_E_pullback, dX_1, ..., dX_m)` as
`d_ext (toFuncField f) = (toFuncField (deltaCoeff f)) • ω_E_pullback + ∑ i, (toFuncField (pderiv i f)) • d_ext (XCoord i)`. -/
theorem kaehler_D_toFuncField (f : EllipticAffineRing ℂ A B m) :
    Γ.d_ext (Γ.toFuncField f) =
      Γ.toFuncField (deltaCoeff f) • Γ.omegaE_pullback +
        ∑ i : Fin m, Γ.toFuncField (MvPolynomial.pderiv i f) • Γ.d_ext (Γ.XCoord i) := by
  induction f using MvPolynomial.induction_on with
  | C u =>
    have hp0 : ∀ i : Fin m, MvPolynomial.pderiv i (MvPolynomial.C u) = 0 := fun i =>
      MvPolynomial.pderiv_C (i := i) (a := u)
    simp only [hp0, map_zero, zero_smul, Finset.sum_const_zero, add_zero, deltaCoeff_C,
      Γ.toFuncField_C]
    exact Γ.kaehler_D_weierstrass u
  | add P Q hP hQ =>
    simp only [map_add, deltaCoeff_add, add_smul, Finset.sum_add_distrib, hP, hQ]
    abel
  | mul_X P j hP =>
    rw [map_mul, Derivation.leibniz, hP, deltaCoeff_mul, deltaCoeff_X, mul_zero, add_zero]
    simp only [map_mul, Derivation.leibniz, MvPolynomial.pderiv_X, smul_add, Finset.smul_sum,
      smul_smul, Pi.single_apply, smul_eq_mul, map_add, add_smul, Finset.sum_add_distrib]
    have hsingle :
        ∑ i : Fin m,
            (Γ.toFuncField P * Γ.toFuncField (if j = i then (1 : EllipticAffineRing ℂ A B m) else 0)) •
              Γ.d_ext (Γ.XCoord i) =
          Γ.toFuncField P • Γ.d_ext (Γ.XCoord j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsingle]
    change Γ.toFuncField P • Γ.d_ext (Γ.XCoord j) +
        ((Γ.XCoord j * Γ.toFuncField (deltaCoeff P)) • Γ.omegaE_pullback +
          ∑ i : Fin m, (Γ.XCoord j * Γ.toFuncField (MvPolynomial.pderiv i P)) • Γ.d_ext (Γ.XCoord i)) =
      (Γ.toFuncField (deltaCoeff P) * Γ.XCoord j) • Γ.omegaE_pullback +
        (Γ.toFuncField P • Γ.d_ext (Γ.XCoord j) +
          ∑ i : Fin m, (Γ.XCoord j * Γ.toFuncField (MvPolynomial.pderiv i P)) • Γ.d_ext (Γ.XCoord i))
    rw [mul_comm (Γ.XCoord j) (Γ.toFuncField (deltaCoeff P))]
    abel

/-- Concrete Jacobian matrix of a family `g : Fin n → EllipticAffineRing ℂ A B m` over `L_Γ`
with respect to the dual coordinate frame `(ω_E, dX_1, ..., dX_m)`:
column `0` is `deltaCoeff (g r)` and column `i.succ` is `pderiv i (g r)`. -/
def concreteJacobian {n : ℕ} (g : Fin n → EllipticAffineRing ℂ A B m) :
    Matrix (Fin n) (Fin (m + 1)) Γ.FuncField :=
  Matrix.of fun r =>
    Fin.cons (Γ.toFuncField (deltaCoeff (g r)))
      (fun i => Γ.toFuncField (MvPolynomial.pderiv i (g r)))

/-- Pairing `concreteJacobian g` with the invariant frame vectors `frameVec a` reproduces the
invariant frame derivations `frameD a (g r)`. -/
lemma evalFrame_concreteJacobian {n : ℕ} (g : Fin n → EllipticAffineRing ℂ A B m)
    (r : Fin n) (a : Fin (m + 1)) :
    evalFrame (Γ.concreteJacobian g) r a = Γ.toFuncField (frameD a (g r)) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · rw [evalFrame_zero, Fin.sum_univ_succ]
    simp [concreteJacobian, frameD, frameD0, map_add, map_sum]
  · rw [evalFrame_of_ne_zero _ _ (Fin.succ_ne_zero i)]
    simp [concreteJacobian, frameD, frameDPos]

/-- **Concrete Conormal RREF Dichotomy (`concrete_conormal_rref_dichotomy`)**:
Given any family of generators `g : Fin n → EllipticAffineRing ℂ A B m` vanishing on `Γ`
(`∀ r, g r ∈ Γ.p`, e.g., generators of a prime ideal `q ≤ Γ.p` at a persistent step of the
derivation-vanishing chain `derivChain I₀`):
1. The row space `W = span (range (concreteJacobian g))` admits a descending-column RREF matrix
   `M : Matrix (Fin k) (Fin (m + 1)) L_Γ` with pivot map `piv : Fin k → Fin (m + 1)`
   (`NormalBasis.IsDescRREF M piv`) and the same row space `span (range M) = W`.
2. Every row `row : Fin k` of `M` satisfies the conormal differential relation in `Ω_Γ`:
   `M row 0 • ω_E_pullback + ∑ i : Fin m, M row i.succ • d_ext (XCoord i) = 0`.
3. **Case 1** (`0 ∈ univ.image piv` with pivot-`0` row `M row = Pi.single 0 1`):
   `xCoord` is algebraic over `ℂ` in `L_Γ`, and hence constant on `Γ`
   (`∃ c : ℂ, xCoord = algebraMap ℂ L_Γ c`).
4. **Case 2** (`0 ∉ univ.image piv` and every row `row` satisfies
   `M row = Pi.single (piv row) 1 - Pi.single 0 1`):
   For every row `row : Fin k`, writing `piv row = i.succ`, we have
   `d_ext (XCoord i) = ω_E_pullback` in `Ω_Γ` (giving an explicit `f ∈ L_Γ` with
   `d_ext f = ω_E_pullback` whenever `1 ≤ k`). -/
theorem concrete_conormal_rref_dichotomy {n : ℕ}
    (g : Fin n → EllipticAffineRing ℂ A B m)
    (hg : ∀ r : Fin n, g r ∈ Γ.p) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField) (piv : Fin k → Fin (m + 1)),
      IsDescRREF M piv ∧
      Submodule.span Γ.FuncField (Set.range M) =
        Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ∧
      (∀ row : Fin k,
        M row 0 • Γ.omegaE_pullback +
          ∑ i : Fin m, M row i.succ • Γ.d_ext (Γ.XCoord i) = 0) ∧
      (((0 : Fin (m + 1)) ∈ Finset.univ.image piv ∧
          ∃ row : Fin k, piv row = 0 ∧ M row = Pi.single 0 1) →
        IsIntegral ℂ Γ.xCoord ∧ ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c) ∧
      ((1 ≤ k ∧ (0 : Fin (m + 1)) ∉ Finset.univ.image piv ∧
          ∀ row : Fin k, M row = Pi.single (piv row) 1 - Pi.single 0 1) →
        (∀ row : Fin k, ∃ i : Fin m, piv row = i.succ ∧
          Γ.d_ext (Γ.XCoord i) = Γ.omegaE_pullback) ∧
        ∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback) := by
  let W : Submodule Γ.FuncField (Fin (m + 1) → Γ.FuncField) :=
    Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g))
  obtain ⟨k, M, piv, hRREF, hspan, _⟩ := exists_descRREF_of_submodule W
  let evalDiff : (Fin (m + 1) → Γ.FuncField) →ₗ[Γ.FuncField] Γ.DiffModule :=
    { toFun := fun v => v 0 • Γ.omegaE_pullback +
        ∑ i : Fin m, v i.succ • Γ.d_ext (Γ.XCoord i)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum,
          RingHom.id_apply] }
  have hker : W ≤ LinearMap.ker evalDiff := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hgr0 : Γ.toFuncField (g r) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p (g r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hg r), map_zero]
    have hd0 := Γ.kaehler_D_toFuncField (g r)
    rw [hgr0, map_zero] at hd0
    simpa [evalDiff, concreteJacobian] using hd0.symm
  have hrow_rel : ∀ row : Fin k,
      M row 0 • Γ.omegaE_pullback +
        ∑ i : Fin m, M row i.succ • Γ.d_ext (Γ.XCoord i) = 0 := by
    intro row
    have hmem : M row ∈ W := by
      rw [← hspan]
      exact Submodule.subset_span ⟨row, rfl⟩
    exact LinearMap.mem_ker.mp (hker hmem)
  refine ⟨k, M, piv, hRREF, hspan, hrow_rel, ?_, ?_⟩
  · -- Case 1: `0` is a pivot with row `e_0`.
    rintro ⟨_, row, _, hrow_eq⟩
    have hrel := hrow_rel row
    rw [hrow_eq] at hrel
    have hsum0 : ∑ i : Fin m,
        ((Pi.single (M := fun _ => Γ.FuncField) (0 : Fin (m + 1)) (1 : Γ.FuncField)) i.succ) •
          Γ.d_ext (Γ.XCoord i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), zero_smul]
    rw [Pi.single_eq_same, one_smul, hsum0, add_zero] at hrel
    exact Γ.xCoord_const_of_omegaE_pullback_eq_zero hrel
  · -- Case 2: `0` is not a pivot and every row is `e_{piv row} - e_0`.
    rintro ⟨hk, h0not, hrows⟩
    have hall : ∀ row : Fin k, ∃ i : Fin m, piv row = i.succ ∧
        Γ.d_ext (Γ.XCoord i) = Γ.omegaE_pullback := by
      intro row
      have hpiv_ne : piv row ≠ 0 := fun h0 =>
        h0not (h0 ▸ Finset.mem_image_of_mem piv (Finset.mem_univ row))
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hpiv_ne
      refine ⟨i, hi.symm, ?_⟩
      have hrel := hrow_rel row
      rw [hrows row, ← hi] at hrel
      simp only [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i)),
        Pi.single_eq_same, zero_sub, neg_smul, one_smul] at hrel
      have hsum : ∑ j : Fin m,
          ((Pi.single (M := fun _ => Γ.FuncField) i.succ (1 : Γ.FuncField) j.succ) -
            (Pi.single (M := fun _ => Γ.FuncField) (0 : Fin (m + 1)) (1 : Γ.FuncField) j.succ)) •
            Γ.d_ext (Γ.XCoord j) = Γ.d_ext (Γ.XCoord i) := by
        rw [Finset.sum_eq_single i]
        · simp [Fin.succ_ne_zero]
        · intro j _ hji
          have h1 : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
          simp [Pi.single_eq_of_ne h1]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hrel
      exact (eq_of_neg_add_eq_zero hrel).symm
    refine ⟨hall, ?_⟩
    obtain ⟨i, _, hi⟩ := hall ⟨0, hk⟩
    exact ⟨Γ.XCoord i, hi⟩

/-- Combined with `NormalBasis.normalBasis_dichotomy`: under `SeparatedWeights` and the transverse
bound on `M` (for a nonzero Jacobian row space `k ≥ 1`), either `xCoord` is constant on `Γ` or
`ω_E_pullback` is exact in `Ω_Γ`. -/
theorem concrete_conormal_separated_dichotomy {n : ℕ}
    {w v : Fin (m + 1) → ℝ} {C_star : ℝ}
    (hsep : SeparatedWeights w v C_star)
    (g : Fin n → EllipticAffineRing ℂ A B m)
    (hg : ∀ r : Fin n, g r ∈ Γ.p)
    (hW_ne : Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥)
    (htrans : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
      (piv : Fin k → Fin (m + 1)),
      IsDescRREF M piv →
      Submodule.span Γ.FuncField (Set.range M) =
        Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
      ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M B_set →
        ∏ a ∈ Finset.univ.image piv, w a ≤ C_star * ∏ b ∈ B_set, v b) :
    (∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c) ∨
      (∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback) := by
  obtain ⟨k, M, piv, hRREF, hspan, _, hcase1, hcase2⟩ :=
    Γ.concrete_conormal_rref_dichotomy g hg
  have hk : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    apply hW_ne
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, _⟩
      exact Fin.elim0 r
    · exact bot_le
  rcases normalBasis_dichotomy hsep hRREF (htrans k M piv hRREF hspan) with hc1 | hc2
  · left
    exact (hcase1 hc1).2
  · right
    exact (hcase2 ⟨hk, hc2.1, hc2.2⟩).2

/-! ### Section 5: Concrete Single-Fiber Inequality (`concrete_single_fiber_bound`) -/

/-- If `π_E` is constant on `Γ` (`xCoord = c_x`), then `yCoord` is also constant on `Γ` and
at least one affine coordinate `X_l` is transcendental (nonconstant) on `Γ` (otherwise `C_Γ = ℂ`,
contradicting transcendence degree `1`). -/
theorem exists_nonconst_coord_of_piE_const
    (hx_const : ∃ c_x : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c_x) :
    (∃ c_y : ℂ, Γ.yCoord = algebraMap ℂ Γ.FuncField c_y) ∧
    ∃ l : Fin m, Transcendental ℂ (Γ.XCoord l) ∧
      ∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p := by
  rcases hx_const with ⟨c_x, hcx⟩
  have hy_int : IsIntegral ℂ Γ.yCoord := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (c_x ^ 3 + A * c_x + B), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Γ.weierstrass_rel, hcx]
      simp only [map_add, map_mul, map_pow, sub_self]
  obtain ⟨c_y, hcy⟩ := eq_algebraMap_of_isIntegral_algClosed hy_int
  refine ⟨⟨c_y, hcy⟩, ?_⟩
  have hex_nonconst : ∃ l : Fin m, ¬ ∃ c : ℂ, Γ.XCoord l = algebraMap ℂ Γ.FuncField c := by
    by_contra hall
    push Not at hall
    choose cX hcX using hall
    have hrange : ∀ f : EllipticAffineRing ℂ A B m,
        ∃ c : ℂ, Γ.toFuncField f = algebraMap ℂ Γ.FuncField c := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C u =>
        have hpoly : ∀ r : Polynomial ℂ,
            ∃ c : ℂ, Γ.weierstrassToFuncField ⟨r, 0⟩ = algebraMap ℂ Γ.FuncField c := by
          intro r
          induction r using Polynomial.induction_on' with
          | add p q hp hq =>
            rcases hp with ⟨cp, hcp⟩
            rcases hq with ⟨cq, hcq⟩
            refine ⟨cp + cq, ?_⟩
            have h1 : (⟨p + q, 0⟩ : WeierstrassCoordRing ℂ A B) = ⟨p, 0⟩ + ⟨q, 0⟩ := by
              apply WeierstrassCoordRing.ext <;> simp
            rw [h1, map_add, hcp, hcq, map_add]
          | monomial n c =>
            refine ⟨c * c_x ^ n, ?_⟩
            have hpow : ∀ k : ℕ,
                (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k =
                  ⟨Polynomial.X ^ k, 0⟩ := by
              intro k
              induction k with
              | zero => apply WeierstrassCoordRing.ext <;> simp
              | succ k ih =>
                rw [pow_succ, ih]
                apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
            have hmon : (⟨Polynomial.monomial n c, 0⟩ : WeierstrassCoordRing ℂ A B) =
                WeierstrassCoordRing.ofBase A B c * (WeierstrassCoordRing.xGen A B) ^ n := by
              rw [hpow n]
              apply WeierstrassCoordRing.ext
              · change Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n + _
                simp [Polynomial.C_mul_X_pow_eq_monomial]
              · change (0 : Polynomial ℂ) = Polynomial.C c * 0 + 0 * Polynomial.X ^ n
                simp
            have hofc : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B c) =
                algebraMap ℂ Γ.FuncField c := Γ.weierstrassToFuncField.commutes c
            rw [hmon, map_mul, map_pow, hofc]
            change algebraMap ℂ Γ.FuncField c * Γ.xCoord ^ n = _
            rw [hcx, map_mul, map_pow]
        have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
        rcases hpoly u.p with ⟨cp, hcp⟩
        rcases hpoly u.q with ⟨cq, hcq⟩
        refine ⟨cp + cq * c_y, ?_⟩
        rw [Γ.toFuncField_C, hu, map_add, map_mul, hcp, hcq]
        change algebraMap ℂ Γ.FuncField cp + algebraMap ℂ Γ.FuncField cq * Γ.yCoord = _
        rw [hcy, map_add, map_mul]
      | add P Q hP hQ =>
        rcases hP with ⟨cP, hcP⟩
        rcases hQ with ⟨cQ, hcQ⟩
        exact ⟨cP + cQ, by rw [map_add, hcP, hcQ, map_add]⟩
      | mul_X P i hP =>
        rcases hP with ⟨cP, hcP⟩
        refine ⟨cP * cX i, ?_⟩
        rw [map_mul, hcP]
        change algebraMap ℂ Γ.FuncField cP * Γ.XCoord i = _
        rw [hcX i, map_mul]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective Γ.t
    rcases hrange f with ⟨c, hc⟩
    have ht_eq : Γ.t = algebraMap ℂ Γ.CoordRing c := by
      apply IsFractionRing.injective Γ.CoordRing Γ.FuncField
      rw [← IsScalarTower.algebraMap_apply ℂ Γ.CoordRing Γ.FuncField, ← hc]
      change algebraMap Γ.CoordRing Γ.FuncField Γ.t =
        algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p f)
      rw [hf]
    exact (transcendental_iff_not_const_complex Γ.t).mp Γ.ht_trans c ht_eq
  rcases hex_nonconst with ⟨l, hl⟩
  refine ⟨l, (transcendental_iff_not_const_complex (Γ.XCoord l)).mpr (fun c hc => hl ⟨c, hc⟩), ?_⟩
  intro c hmem
  apply hl
  refine ⟨c, ?_⟩
  have h0 : Γ.toFuncField (MvPolynomial.X l -
      MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) = 0 := by
    change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, Γ.toFuncField_C] at h0
  have hC : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B c) =
      algebraMap ℂ Γ.FuncField c := Γ.weierstrassToFuncField.commutes c
  rw [hC, sub_eq_zero] at h0
  exact h0

/-- Any affine linear function `X_l - c` lies in the polar section space `S_W(w l)` whenever
`0 ≤ w₀` and `0 ≤ w l`. -/
lemma inPolarSectionSpace_X_sub_const {w₀ : ℝ} (_hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (l : Fin m) (hwl : 0 ≤ w l) (c : ℂ) :
    InPolarSectionSpace w₀ w (w l)
      (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
        EllipticAffineRing ℂ A B m) := by
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    have hne : Finsupp.single l (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hcoeff :
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
            EllipticAffineRing ℂ A B m).coeff 0 =
          -(WeierstrassCoordRing.ofBase A B c) := by
      simp [MvPolynomial.coeff_X, hne]
    rw [hcoeff]
    have hpw : WeierstrassCoordRing.polarWeight (-(WeierstrassCoordRing.ofBase A B c)) = 0 := by
      unfold WeierstrassCoordRing.polarWeight
      simp [WeierstrassCoordRing.ofBase]
    simp [hpw, hwl]
  · by_cases hdl : d = Finsupp.single l 1
    · subst hdl
      have hne0 : (0 : Fin m →₀ ℕ) ≠ Finsupp.single l 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hcoeff :
          (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
              EllipticAffineRing ℂ A B m).coeff (Finsupp.single l 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]
      rw [hcoeff]
      have hpw : WeierstrassCoordRing.polarWeight (1 : WeierstrassCoordRing ℂ A B) = 0 := by
        unfold WeierstrassCoordRing.polarWeight
        simp
      have hsum : ∑ i : Fin m, w i * ((Finsupp.single l (1 : ℕ)) i : ℝ) = w l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro i _ hil; simp [Finsupp.single_eq_of_ne hil]
        · intro h; exact absurd (Finset.mem_univ l) h
      simp [hpw, hsum]
    · exfalso
      apply hd
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, Ne.symm hd0, Ne.symm hdl]

/-- **Concrete Single-Fiber Zero–Pole Bound (`concrete_single_fiber_bound`)**:
When `π_E` is constant on `Γ` (`∃ c_x : ℂ, xCoord = algebraMap ℂ L_Γ c_x`), given any
single-fiber zero–pole comparison on nonconstant affine coordinates `X_l` (with polar weight
`w l` and jet-direction weight `w l / θ`), there exists `l : Fin m` such that `X_l` is
transcendental on `Γ` and `(w l / θ) * H_sum ≤ w l * d_W`. -/
theorem concrete_single_fiber_bound
    {w₀ θ d_W H_sum : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hx_const : ∃ c_x : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c_x)
    (hzero_pole_coord : ∀ (l : Fin m),
      (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
      (∀ c : ℂ, InPolarSectionSpace w₀ w (w l)
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
          EllipticAffineRing ℂ A B m)) →
      (w l / θ) * H_sum ≤ w l * d_W) :
    ∃ l : Fin m, Transcendental ℂ (Γ.XCoord l) ∧ (w l / θ) * H_sum ≤ w l * d_W := by
  obtain ⟨_, l, hl_trans, hl_notmem⟩ := Γ.exists_nonconst_coord_of_piE_const hx_const
  refine ⟨l, hl_trans, hzero_pole_coord l hl_notmem (fun c =>
    inPolarSectionSpace_X_sub_const (A := A) (B := B) hw₀ l (hw l).le c)⟩

end ConcreteCurveModel

end FundamentalDiffIdentity

end ConormalRREF

end EllipticLog.ConcreteCurveNormalization
