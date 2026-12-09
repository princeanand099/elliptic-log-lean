import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteCurveZeroPole
import EllipticLog.ConcreteTheorem46Bridge
import EllipticLog.WeightedBezout
import EllipticLog.PeriodInterpolationBridge
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Concrete Curve Prime Chain, Projective Zero–Pole Bound, and Unconditional Proposition 4.5

This module completes the unconditional concrete **Proposition 4.5** for any concrete irreducible
affine curve `Γ : ConcreteCurveNormalization.ConcreteCurveModel A B m` (`4 * A ^ 3 + 27 * B ^ 2 ≠ 0`):

1. **Concrete Descending Prime Chain (`concrete_prime_chain_persistence`)**:
   - Proves that `EllipticAffineRing ℂ A B m` is a Noetherian integral domain of Krull dimension
     `≤ m + 1`, and that `Γ.p` is a non-maximal prime ideal of height `≤ m`.
   - Given a nonzero `F_N ∈ polarSectionSubmodule A B w₀ hw₀.le w N` whose frame derivatives
     `frameIter γ F_N` (for `∑ a, γ a ≤ m + 2`, or `jetCost vFull γ ≤ τ * N`) all lie in `Γ.p`,
     constructs the ascending ideal chain `I_0 ⊆ I_1 ⊆ ... ⊆ I_{m+2} ⊆ Γ.p` (`I_0 = ⟨F_N⟩`,
     `I_{r+1} = derivStep I_r`) and minimal primes `Z_0 ⊆ Z_1 ⊆ ... ⊆ Z_{m+2} ⊆ Γ.p`
     (`Z_r ∈ I_r.minimalPrimes`) with `1 ≤ (Z_r).height ≤ m`.
   - Proves that whenever two consecutive primes `Z_r ⊆ Z_{r+1}` have equal height / Krull
     dimension, `Z_r = Z_{r+1}`, so `derivStep I_r ≤ Z_r`, a finite generating set `g` of `Z_r`
     satisfies `concrete_conormal_rref_dichotomy`, and (when `I_r` is radical) `Z_r` is invariant
     under every frame derivation `frameD a`.

2. **Concrete Zero–Pole Bound on `ProjPlace Γ` (`concrete_curve_zero_pole_ineq`)**:
   - Defines the disjoint projective places `ProjPlace Γ` (finite places `HeightOneSpectrum (O_fin Γ)`
     together with infinite places `{v : HeightOneSpectrum (O_inf Γ) // X ∈ v.asIdeal}`), embedding
     into `CurvePlace Γ`.
   - Proves the function-field product formula `∑ᶠ p : ProjPlace Γ, placeOrder Γ p f = 0`
     (equivalently `∑ᶠ p, zeroOrd Γ p f = ∑ᶠ p, poleOrd Γ p f`) via `Ideal.relNorm` on `O_fin Γ`
     and `O_inf Γ` and the involution `invRatFuncHom`.
   - Defines the concrete weighted polar degree `curveWeightedDegree Γ w₀ w` from the pole orders
     of `x, y, X_1, ..., X_m` on `ProjPlace Γ`, and proves that any `f ∈ S_W(M_pole)` with `f ∉ Γ.p`
     vanishing to total order `≥ M_zero` satisfies `M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w`.

3. **Unconditional Concrete Proposition 4.5 (`unconditional_concrete_curve_inequality`)**:
   - Combines Parts 1 and 2 with `ConcreteCurveZeroPole.concrete_omegaE_unconditionally_not_exact`
     and `ConcreteTheorem46Bridge.concrete_curve_inequality` to prove
     `(1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w` for any `Γ : ConcreteCurveModel A B m`.
-/

noncomputable section

namespace EllipticLog.ConcreteCurveChain

open Polynomial IsDedekindDomain
open scoped BigOperators Classical
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBezout
open EllipticLog.CurveInequalityCore
open EllipticLog.EllipticCurveInequality
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteTheorem46Bridge
open EllipticLog.PeriodInterpolationBridge

/-! ### Part 1: Ring Structure, Krull Dimension, and Concrete Prime Chain Persistence -/

section PrimeChainPersistence

/-- Multiplicativity of `weierstrassNorm` on `WeierstrassCoordRing K A B`. -/
lemma weierstrassNorm_mul {K : Type*} [CommRing K] {A B : K}
    (u v : WeierstrassCoordRing K A B) :
    weierstrassNorm (u * v) = weierstrassNorm u * weierstrassNorm v := by
  unfold weierstrassNorm
  simp only [WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q]
  ring

/-- `WeierstrassCoordRing K A B` over a field `K` is an integral domain. -/
instance instIsDomainWeierstrassCoordRing {K : Type*} [Field K] (A B : K) :
    IsDomain (WeierstrassCoordRing K A B) := by
  have : Nontrivial (WeierstrassCoordRing K A B) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg WeierstrassCoordRing.p h)⟩⟩
  have : NoZeroDivisors (WeierstrassCoordRing K A B) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra h
    push Not at h
    have hna : weierstrassNorm a ≠ 0 := weierstrassNorm_ne_zero h.1
    have hnb : weierstrassNorm b ≠ 0 := weierstrassNorm_ne_zero h.2
    have hmul : weierstrassNorm (a * b) = 0 := by rw [hab]; simp [weierstrassNorm]
    rw [weierstrassNorm_mul] at hmul
    exact mul_ne_zero hna hnb hmul
  exact NoZeroDivisors.to_isDomain (WeierstrassCoordRing K A B)

/-- `EllipticAffineRing ℂ A B m` is an integral domain. -/
instance instIsDomainEllipticAffineRing (A B : ℂ) (m : ℕ) :
    IsDomain (EllipticAffineRing ℂ A B m) :=
  inferInstanceAs (IsDomain (MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)))

/-- `WeierstrassCoordRing ℂ A B` is a Noetherian ring. -/
instance instIsNoetherianWeierstrassCoordRing (A B : ℂ) :
    IsNoetherianRing (WeierstrassCoordRing ℂ A B) := by
  have : Algebra.FiniteType ℂ (WeierstrassCoordRing ℂ A B) :=
    weierstrassCoordRing_finiteType ℂ A B
  exact Algebra.FiniteType.isNoetherianRing ℂ (WeierstrassCoordRing ℂ A B)

/-- `EllipticAffineRing ℂ A B m` is a Noetherian ring. -/
instance instIsNoetherianEllipticAffineRing (A B : ℂ) (m : ℕ) :
    IsNoetherianRing (EllipticAffineRing ℂ A B m) := by
  have : Algebra.FiniteType ℂ (EllipticAffineRing ℂ A B m) :=
    ellipticAffineRing_finiteType ℂ A B m
  exact Algebra.FiniteType.isNoetherianRing ℂ (EllipticAffineRing ℂ A B m)

/-- Surjective `ℂ`-algebra homomorphism `ℂ[X₀, X₁] → WeierstrassCoordRing ℂ A B` sending
`X₀ ↦ xGen A B` and `X₁ ↦ yGen A B`. -/
def mvPoly2ToWeierstrass (A B : ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] WeierstrassCoordRing ℂ A B :=
  MvPolynomial.aeval ![WeierstrassCoordRing.xGen A B, WeierstrassCoordRing.yGen A B]

lemma mvPoly2ToWeierstrass_surjective (A B : ℂ) :
    Function.Surjective (mvPoly2ToWeierstrass A B) := by
  intro u
  have hx : mvPoly2ToWeierstrass A B (MvPolynomial.X 0) = WeierstrassCoordRing.xGen A B := by
    simp [mvPoly2ToWeierstrass]
  have hy : mvPoly2ToWeierstrass A B (MvPolynomial.X 1) = WeierstrassCoordRing.yGen A B := by
    simp [mvPoly2ToWeierstrass]
  have hpoly : ∀ r : Polynomial ℂ,
      ∃ P : MvPolynomial (Fin 2) ℂ, mvPoly2ToWeierstrass A B P = ⟨r, 0⟩ := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      rcases hp with ⟨P, hP⟩
      rcases hq with ⟨Q, hQ⟩
      refine ⟨P + Q, ?_⟩
      rw [map_add, hP, hQ]
      apply WeierstrassCoordRing.ext <;> simp
    | monomial n c =>
      refine ⟨MvPolynomial.C c * MvPolynomial.X 0 ^ n, ?_⟩
      rw [map_mul, map_pow, hx]
      have hC : mvPoly2ToWeierstrass A B (MvPolynomial.C c) = WeierstrassCoordRing.ofBase A B c := by
        simp [mvPoly2ToWeierstrass]
        rfl
      have hpow : ∀ k : ℕ,
          (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k =
            ⟨Polynomial.X ^ k, 0⟩ := by
        intro k
        induction k with
        | zero => apply WeierstrassCoordRing.ext <;> simp
        | succ k ih =>
          rw [pow_succ, ih]
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
      rw [hC, hpow n]
      apply WeierstrassCoordRing.ext
      · change Polynomial.C c * Polynomial.X ^ n + _ = Polynomial.monomial n c
        simp [Polynomial.C_mul_X_pow_eq_monomial]
      · change Polynomial.C c * 0 + 0 * Polynomial.X ^ n = 0
        simp
  rcases hpoly u.p with ⟨P, hP⟩
  rcases hpoly u.q with ⟨Q, hQ⟩
  refine ⟨P + Q * MvPolynomial.X 1, ?_⟩
  rw [map_add, map_mul, hP, hQ, hy]
  apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]

/-- The Krull dimension of `WeierstrassCoordRing ℂ A B` is at most `1`. -/
theorem ringKrullDim_weierstrassCoordRing_le_one (A B : ℂ) :
    ringKrullDim (WeierstrassCoordRing ℂ A B) ≤ 1 := by
  let f : MvPolynomial (Fin 2) ℂ →+* WeierstrassCoordRing ℂ A B :=
    (mvPoly2ToWeierstrass A B).toRingHom
  have hsurj : Function.Surjective f := mvPoly2ToWeierstrass_surjective A B
  let wRel : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C A * MvPolynomial.X 0 + MvPolynomial.C B)
  have hwRel_ker : wRel ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    change mvPoly2ToWeierstrass A B wRel = 0
    simp only [wRel, mvPoly2ToWeierstrass, map_sub, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hC : ∀ c : ℂ, algebraMap ℂ (WeierstrassCoordRing ℂ A B) c = WeierstrassCoordRing.ofBase A B c :=
      fun _ => rfl
    rw [hC, hC, WeierstrassCoordRing.yGen_sq, sub_self]
  have hwRel_ne : wRel ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![0, (1 : ℂ)]) h0
    have h2 := congrArg (MvPolynomial.eval ![0, (2 : ℂ)]) h0
    simp only [wRel, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero] at h1 h2
    have h1' : (1 : ℂ) - B = 0 := by simpa using h1
    have h2' : (4 : ℂ) - B = 0 := by norm_num at h2; simpa using h2
    have h3 : (3 : ℂ) = 0 := by linear_combination h2' - h1'
    norm_num at h3
  have hwRel_nzd : wRel ∈ nonZeroDivisors (MvPolynomial (Fin 2) ℂ) :=
    mem_nonZeroDivisors_of_ne_zero hwRel_ne
  have hle_quot : ringKrullDim (WeierstrassCoordRing ℂ A B) + 1 ≤
      ringKrullDim (MvPolynomial (Fin 2) ℂ) := by
    have h1 : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {wRel}) + 1 ≤
        ringKrullDim (MvPolynomial (Fin 2) ℂ) :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor hwRel_nzd
    have hfactor : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ RingHom.ker f) ≤
        ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {wRel}) :=
      ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
        ((Ideal.span_singleton_le_iff_mem (RingHom.ker f)).mpr hwRel_ker))
    have heq : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ RingHom.ker f) =
        ringKrullDim (WeierstrassCoordRing ℂ A B) :=
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [← heq]
    exact (add_le_add hfactor le_rfl).trans h1
  have hmv2 : ringKrullDim (MvPolynomial (Fin 2) ℂ) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  rw [hmv2] at hle_quot
  cases hW : ringKrullDim (WeierstrassCoordRing ℂ A B) with
  | bot => exact bot_le
  | coe a =>
    rw [hW] at hle_quot
    change (a : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) at hle_quot
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle_quot
    change (a : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    cases a with
    | top => simp at hle_quot
    | coe n =>
      norm_cast at hle_quot ⊢
      omega

/-- The Krull dimension of `EllipticAffineRing ℂ A B m` is at most `m + 1`. -/
theorem ringKrullDim_ellipticAffineRing_le (A B : ℂ) (m : ℕ) :
    ringKrullDim (EllipticAffineRing ℂ A B m) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
  change ringKrullDim (MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) ≤ _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  have h1 := ringKrullDim_weierstrassCoordRing_le_one A B
  have hcard : (Nat.card (Fin m) : WithBot ℕ∞) = (m : WithBot ℕ∞) := by simp
  rw [hcard]
  calc ringKrullDim (WeierstrassCoordRing ℂ A B) + (m : WithBot ℕ∞)
      ≤ (1 : WithBot ℕ∞) + (m : WithBot ℕ∞) := add_le_add h1 le_rfl
    _ = ((m + 1 : ℕ) : WithBot ℕ∞) := by push_cast; ring

instance instFiniteRingKrullDimEllipticAffineRing (A B : ℂ) (m : ℕ) :
    FiniteRingKrullDim (EllipticAffineRing ℂ A B m) :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨(ringKrullDim_eq_bot_iff_subsingleton.not).mpr (not_subsingleton _),
     ne_top_of_le_ne_top
       (show (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞) from
         WithBot.coe_eq_coe.not.mpr (ENat.natCast_ne_top (m + 1)))
       (ringKrullDim_ellipticAffineRing_le A B m)⟩

/-- For any `Γ : ConcreteCurveModel A B m`, the curve prime `Γ.p` is NOT maximal
(since `Γ.CoordRing` is integral over `Polynomial ℂ`, which is not a field). -/
theorem curvePrime_not_isMaximal {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m) :
    ¬ Γ.p.IsMaximal := by
  intro hmax
  let _ : Field Γ.CoordRing := Ideal.Quotient.field Γ.p
  let _ : Algebra (Polynomial ℂ) Γ.CoordRing := Γ.instAlgebraPolyCoord
  have _ : Algebra.IsIntegral (Polynomial ℂ) Γ.CoordRing := ⟨Γ.ht_int⟩
  have hfield : IsField (Polynomial ℂ) :=
    (Algebra.IsIntegral.isField_iff_isField Γ.polyToCoord_injective).mpr (Field.toIsField Γ.CoordRing)
  obtain ⟨Q, hQ⟩ := hfield.mul_inv_cancel Polynomial.X_ne_zero
  have hdeg := congrArg Polynomial.natDegree hQ
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact zero_ne_one hQ
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ_ne, Polynomial.natDegree_X,
    Polynomial.natDegree_one] at hdeg
  omega

/-- The height of `Γ.p` in `EllipticAffineRing ℂ A B m` is at most `m`. -/
theorem curvePrime_height_le {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m) :
    Γ.p.height ≤ (m : ℕ∞) := by
  obtain ⟨M, hM_max, hp_le_M⟩ := Ideal.exists_le_maximal Γ.p Γ.hp_prime.ne_top
  have hp_lt_M : Γ.p < M := lt_of_le_of_ne hp_le_M (fun h => curvePrime_not_isMaximal Γ (h ▸ hM_max))
  have : M.IsPrime := hM_max.isPrime
  have hstep : Γ.p.height + 1 ≤ M.height := Ideal.height_add_one_le_of_lt_of_isPrime hp_lt_M
  have hM_le : (M.height : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
    (Ideal.height_le_ringKrullDim_of_isPrime (I := M)).trans (ringKrullDim_ellipticAffineRing_le A B m)
  have hM_le' : M.height ≤ ((m + 1 : ℕ) : ℕ∞) := by
    exact WithBot.coe_le_coe.mp hM_le
  have hsum : Γ.p.height + 1 ≤ ((m + 1 : ℕ) : ℕ∞) := hstep.trans hM_le'
  cases h : Γ.p.height with
  | top => rw [h] at hsum; simp at hsum
  | coe n =>
    rw [h] at hsum
    norm_cast at hsum ⊢
    omega

/-! #### Frame Derivation Leibniz Rule and Ideal Chain Inclusion -/

lemma frameD_add {A B : ℂ} {m : ℕ} (a : Fin (m + 1)) (P Q : EllipticAffineRing ℂ A B m) :
    frameD a (P + Q) = frameD a P + frameD a Q := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [frameD, frameD0, deltaCoeff_add, map_add, Finset.sum_add_distrib]
    abel
  · simp [frameD, frameDPos, map_add]

lemma frameD_mul {A B : ℂ} {m : ℕ} (a : Fin (m + 1)) (P Q : EllipticAffineRing ℂ A B m) :
    frameD a (P * Q) = frameD a P * Q + P * frameD a Q := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [frameD_zero, frameD0, deltaCoeff_mul, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    have hcomm : ∑ i : Fin m, Q * MvPolynomial.pderiv i P =
        ∑ i : Fin m, MvPolynomial.pderiv i P * Q :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]
    abel
  · simp only [frameD_succ, Derivation.leibniz, smul_eq_mul]
    ring

lemma pderivIter_pderiv {A B : ℂ} {m : ℕ} (i : Fin m) (α : Fin m → ℕ)
    (P : EllipticAffineRing ℂ A B m) :
    MvPolynomial.pderiv i (pderivIter α P) = pderivIter (Function.update α i (α i + 1)) P := by
  have hcomm_iter : ∀ (j : Fin m) (k : ℕ) (Q : EllipticAffineRing ℂ A B m),
      MvPolynomial.pderiv i ((MvPolynomial.pderiv j)^[k] Q) =
        (MvPolynomial.pderiv j)^[k] (MvPolynomial.pderiv i Q) := by
    intro j k
    induction k with
    | zero => intro Q; rfl
    | succ k ih =>
      intro Q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        pderiv_pderiv_comm, ih]
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      ∀ (Q : EllipticAffineRing ℂ A B m),
        (i ∈ l → MvPolynomial.pderiv i
            (l.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) Q) =
          l.foldr (fun j acc => (MvPolynomial.pderiv j)^[Function.update α i (α i + 1) j] acc) Q) ∧
        (i ∉ l → l.foldr (fun j acc => (MvPolynomial.pderiv j)^[α j] acc) Q =
          l.foldr (fun j acc => (MvPolynomial.pderiv j)^[Function.update α i (α i + 1) j] acc) Q) := by
    intro l hl
    induction l with
    | nil =>
      intro Q
      exact ⟨fun h => absurd h List.not_mem_nil, fun _ => rfl⟩
    | cons hd tl ih =>
      rw [List.nodup_cons] at hl
      intro Q
      constructor
      · intro hmem
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [Function.update_self, Function.iterate_succ_apply',
            (ih hl.2 Q).2 hl.1]
        · have hne : hd ≠ i := fun h => hl.1 (h ▸ htl)
          rw [Function.update_of_ne hne, hcomm_iter, (ih hl.2 Q).1 htl]
      · intro hnot
        simp only [List.foldr_cons]
        have hne : hd ≠ i := fun h => hnot (List.mem_cons.mpr (Or.inl h.symm))
        have hnot_tl : i ∉ tl := fun h => hnot (List.mem_cons.mpr (Or.inr h))
        rw [Function.update_of_ne hne, (ih hl.2 Q).2 hnot_tl]
  exact (hfold (List.finRange m) (List.nodup_finRange m) P).1 (List.mem_finRange i)

lemma frameD_frameIter {A B : ℂ} {m : ℕ} (a : Fin (m + 1)) (γ : Fin (m + 1) → ℕ)
    (P : EllipticAffineRing ℂ A B m) :
    frameD a (frameIter γ P) = frameIter (Function.update γ a (γ a + 1)) P := by
  refine Fin.cases ?_ (fun i => ?_) a
  · unfold frameIter
    rw [frameD_zero, Function.update_self, Function.iterate_succ_apply']
    have hfun : (fun j : Fin m => Function.update γ 0 (γ 0 + 1) j.succ) = (fun j => γ j.succ) := by
      ext j; exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
    rw [hfun]
  · unfold frameIter
    rw [frameD_succ]
    have hcomm0 : ∀ (k : ℕ) (Q : EllipticAffineRing ℂ A B m),
        MvPolynomial.pderiv i (frameD0^[k] Q) = frameD0^[k] (MvPolynomial.pderiv i Q) := by
      intro k
      induction k with
      | zero => intro Q; rfl
      | succ k ih =>
        intro Q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← frameD0_pderiv_comm, ih]
    rw [hcomm0, pderivIter_pderiv, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    congr 1
    have hfun : (fun j : Fin m => Function.update γ i.succ (γ i.succ + 1) j.succ) =
        Function.update (fun j : Fin m => γ j.succ) i (γ i.succ + 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
        simp [hj, hne]
    rw [hfun]

/-- Every element of `derivChain (Ideal.span {F}) r` lies in the ideal generated by
`{frameIter γ F | ∑ a, γ a ≤ r}`. -/
theorem derivChain_le_span_frameIter {A B : ℂ} {m : ℕ}
    (F : EllipticAffineRing ℂ A B m) (r : ℕ) :
    derivChain (Ideal.span {F}) r ≤
      Ideal.span {g | ∃ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) ≤ r ∧ g = frameIter γ F} := by
  induction r with
  | zero =>
    change Ideal.span {F} ≤ _
    rw [Ideal.span_le]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    apply Ideal.subset_span
    refine ⟨0, by simp, ?_⟩
    unfold frameIter pderivIter
    simp only [Pi.zero_apply, Function.iterate_zero, id_eq]
    have hfold : ∀ l : List (Fin m), l.foldr (fun _ acc => acc) g = g := by
      intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
    exact (hfold (List.finRange m)).symm
  | succ r ih =>
    let S : ℕ → Set (EllipticAffineRing ℂ A B m) := fun k =>
      {g | ∃ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) ≤ k ∧ g = frameIter γ F}
    have hmono : Ideal.span (S r) ≤ Ideal.span (S (r + 1)) := by
      apply Ideal.span_mono
      rintro g ⟨γ, hγ, rfl⟩
      exact ⟨γ, by omega, rfl⟩
    change derivStep (derivChain (Ideal.span {F}) r) ≤ Ideal.span (S (r + 1))
    unfold derivStep
    refine sup_le (ih.trans hmono) ?_
    rw [Ideal.span_le]
    rintro g ⟨a, f, hf, rfl⟩
    have hf_span : f ∈ Ideal.span (S r) := ih hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf_span
    · rintro x ⟨γ, hγ, rfl⟩
      rw [frameD_frameIter]
      apply Ideal.subset_span
      refine ⟨Function.update γ a (γ a + 1), ?_, rfl⟩
      have hsum : ∑ b : Fin (m + 1), Function.update γ a (γ a + 1) b =
          (∑ b : Fin (m + 1), γ b) + 1 := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
        have := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a)
        omega
      omega
    · have h0 : frameD a (0 : EllipticAffineRing ℂ A B m) = 0 := by
        refine Fin.cases ?_ (fun i => ?_) a <;> simp [frameD, frameD0, frameDPos, deltaCoeff]
      rw [h0]
      exact Ideal.zero_mem _
    · intro x y _ _ hx hy
      rw [frameD_add]
      exact Ideal.add_mem _ hx hy
    · intro c x hx_mem hx
      rw [smul_eq_mul, frameD_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmono hx_mem)) (Ideal.mul_mem_left _ _ hx)

/-- If `I` is a radical ideal of `EllipticAffineRing ℂ A B m`, `P ∈ I.minimalPrimes`, and
`derivStep I ≤ P`, then `P` is invariant under every frame derivation `frameD a`. -/
theorem prime_frameD_invariant_of_radical_minimalPrime {A B : ℂ} {m : ℕ}
    {I P : Ideal (EllipticAffineRing ℂ A B m)}
    (hI_rad : I.radical = I) (hP : P ∈ I.minimalPrimes) (hstep : derivStep I ≤ P) :
    ∀ f ∈ P, ∀ a : Fin (m + 1), frameD a f ∈ P := by
  have hP_prime : P.IsPrime := hP.1.1
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (EllipticAffineRing ℂ A B m) I
  let others : Finset (Ideal (EllipticAffineRing ℂ A B m)) := hfin.toFinset.erase P
  have hex_not_mem : ∀ Q ∈ others, ∃ s : EllipticAffineRing ℂ A B m, s ∈ Q ∧ s ∉ P := by
    intro Q hQ
    have hQ_mem : Q ∈ I.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hQ)
    have hQ_ne : Q ≠ P := Finset.ne_of_mem_erase hQ
    have hnot_le : ¬ Q ≤ P := fun hle =>
      hQ_ne (le_antisymm hle (hP.2 hQ_mem.1 hle))
    exact IsConcreteLE.not_le_iff_exists.mp hnot_le
  choose s hs_mem hs_not_mem using fun Q : {Q // Q ∈ others} => hex_not_mem Q.1 Q.2
  let t : EllipticAffineRing ℂ A B m := ∏ Q : {Q // Q ∈ others}, s Q
  have ht_not_mem : t ∉ P := by
    intro ht
    have hex := (hP_prime.prod_mem_iff.mp ht)
    rcases hex with ⟨Q, _, hQ⟩
    exact hs_not_mem Q hQ
  intro f hf a
  have htf_mem : t * f ∈ I := by
    rw [← hI_rad, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases hQP : Q = P
    · subst hQP
      exact Ideal.mul_mem_left _ _ hf
    · have hQ_in : Q ∈ others := Finset.mem_erase.mpr ⟨hQP, hfin.mem_toFinset.mpr hQ⟩
      have ht_in : t ∈ Q := by
        let qSub : {Q // Q ∈ others} := ⟨Q, hQ_in⟩
        have hdvd : s qSub ∣ t := Finset.dvd_prod_of_mem s (Finset.mem_univ qSub)
        rcases hdvd with ⟨u, hu⟩
        rw [hu]
        exact Ideal.mul_mem_right u Q (hs_mem qSub)
      exact Ideal.mul_mem_right f Q ht_in
  have hD_mem : frameD a (t * f) ∈ P := by
    apply hstep
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, t * f, htf_mem, rfl⟩)
  rw [frameD_mul] at hD_mem
  have h1 : frameD a t * f ∈ P := Ideal.mul_mem_left _ _ hf
  have h2 : t * frameD a f ∈ P := by
    have := Ideal.sub_mem P hD_mem h1
    simpa [add_sub_cancel_left] using this
  exact (hP_prime.mem_or_mem h2).resolve_left ht_not_mem

/-- **Concrete Descending Prime Chain (`concrete_prime_chain_persistence`):**
Given `Γ : ConcreteCurveModel A B m` and a nonzero `F_N ∈ polarSectionSubmodule A B w₀ hw₀.le w N`
whose frame derivatives `frameIter γ F_N.1` of total order `≤ m + 2` all lie in `Γ.p`:
1. Constructs minimal primes `Z : Fin (m + 3) → Ideal (EllipticAffineRing ℂ A B m)` of
   `I_r = derivChain (Ideal.span {F_N.1}) r` with `Z_0 ⊆ Z_1 ⊆ ... ⊆ Z_{m+2} ⊆ Γ.p`
   (equivalently, descending on `Spec`: `Z r.succ ≤ Z r.castSucc` in `OrderDual`).
2. Bounds every height `1 ≤ (Z r).height.toNat ≤ m` (and complementary dimension
   `dim (Z r) := (m + 1) - (Z r).height.toNat` in `[1, m]`).
3. Proves that whenever two consecutive primes have equal height / dimension,
   `Z r.castSucc = Z r.succ`, `derivStep I_r ≤ Z r.castSucc`, and `Z r.castSucc` has a finite
   generating set `g : Fin n → EllipticAffineRing ℂ A B m` inside `Γ.p` to which
   `Γ.concrete_conormal_rref_dichotomy` applies. -/
theorem concrete_prime_chain_persistence
    {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)
    {w₀ N : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ}
    (F_N : polarSectionSubmodule A B w₀ hw₀.le w N) (hF_ne : F_N ≠ 0)
    (hvan : ∀ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) ≤ m + 2 → frameIter γ F_N.1 ∈ Γ.p) :
    ∃ Z : Fin (m + 3) → Ideal (EllipticAffineRing ℂ A B m),
      (∀ r : Fin (m + 3), Z r ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes) ∧
      (∀ r : Fin (m + 2), Z r.castSucc ≤ Z r.succ) ∧
      (∀ r : Fin (m + 3), Z r ≤ Γ.p) ∧
      (∀ r : Fin (m + 3), 1 ≤ (Z r).height.toNat ∧ (Z r).height.toNat ≤ m) ∧
      (∀ r : Fin (m + 2), (Z r.castSucc).height.toNat = (Z r.succ).height.toNat →
        Z r.castSucc = Z r.succ ∧
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z r.castSucc ∧
        ∃ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A B m),
          Ideal.span (Set.range g) = Z r.castSucc ∧
          (∀ j : Fin n, g j ∈ Γ.p)) := by
  let I : ℕ → Ideal (EllipticAffineRing ℂ A B m) := derivChain (Ideal.span {F_N.1})
  have hI_le_p : ∀ k ≤ m + 2, I k ≤ Γ.p := by
    intro k hk
    refine (derivChain_le_span_frameIter F_N.1 k).trans ?_
    rw [Ideal.span_le]
    rintro g ⟨γ, hγ, rfl⟩
    exact hvan γ (hγ.trans hk)
  have hback : ∀ d : ℕ, d ≤ m + 2 →
      ∃ f : Fin (d + 1) → Ideal (EllipticAffineRing ℂ A B m),
        (∀ j : Fin (d + 1), f j ∈ (I (m + 2 - d + j.val)).minimalPrimes) ∧
        (∀ j : Fin d, f j.castSucc ≤ f j.succ) ∧
        (∀ j : Fin (d + 1), f j ≤ Γ.p) := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le (I := I (m + 2)) (J := Γ.p)
        (hI_le_p (m + 2) le_rfl)
      refine ⟨fun _ => P, ?_, fun j => Fin.elim0 j, fun _ => hP_le⟩
      intro j
      fin_cases j
      simpa using hP_min
    | succ d ih =>
      intro hd
      obtain ⟨f, hf_min, hf_mono, hf_le⟩ := ih (by omega)
      have hf0_prime : (f 0).IsPrime := (hf_min 0).1.1
      have hI_step : I (m + 2 - (d + 1)) ≤ f 0 := by
        have hidx : m + 2 - (d + 1) + 1 = m + 2 - d := by omega
        have h1 : I (m + 2 - (d + 1)) ≤ I (m + 2 - d) := by
          rw [← hidx]; exact derivChain_step_le _ _
        have h2 : I (m + 2 - d) ≤ f 0 := by
          have := (hf_min 0).1.2
          simpa using this
        exact h1.trans h2
      obtain ⟨P₀, hP₀_min, hP₀_le⟩ :=
        @Ideal.exists_minimalPrimes_le _ _ (I (m + 2 - (d + 1))) (f 0) hf0_prime hI_step
      refine ⟨Fin.cons P₀ f, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simpa using hP₀_min
        · have hidx : m + 2 - (d + 1) + j'.succ.val = m + 2 - d + j'.val := by
            simp only [Fin.val_succ]; omega
          rw [Fin.cons_succ, hidx]
          exact hf_min j'
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simpa using hP₀_le
        · simpa using hf_mono j'
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · exact hP₀_le.trans (hf_le 0)
        · exact hf_le j'
  obtain ⟨Z, hZ_min, hZ_mono, hZ_le⟩ := hback (m + 2) le_rfl
  have hZ_min' : ∀ r : Fin (m + 3), Z r ∈ (I r.val).minimalPrimes := by
    intro r
    have h := hZ_min r
    simpa [Nat.sub_self, zero_add] using h
  have hF_ne_val : F_N.1 ≠ 0 := fun h => hF_ne (Subtype.ext h)
  have hZ_height_le : ∀ r : Fin (m + 3), (Z r).height ≤ (m : ℕ∞) := by
    intro r
    have : (Z r).IsPrime := (hZ_min' r).1.1
    exact (Ideal.height_mono (hZ_le r)).trans (curvePrime_height_le Γ)
  have hZ_height_ne_top : ∀ r : Fin (m + 3), (Z r).height ≠ ⊤ := fun r =>
    ne_top_of_le_ne_top (by simp) (hZ_height_le r)
  have hZ_height_pos : ∀ r : Fin (m + 3), 1 ≤ (Z r).height := by
    intro r
    have : (Z r).IsPrime := (hZ_min' r).1.1
    have hF_in : F_N.1 ∈ Z r := by
      have h0 : I 0 ≤ I r.val := derivChain_mono _ (Nat.zero_le _)
      exact (hZ_min' r).1.2 (h0 (Ideal.subset_span (Set.mem_singleton _)))
    have hbot_lt : (⊥ : Ideal (EllipticAffineRing ℂ A B m)) < Z r :=
      bot_lt_iff_ne_bot.mpr fun hbot => hF_ne_val (Ideal.mem_bot.mp (hbot ▸ hF_in))
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    simpa using h
  refine ⟨Z, hZ_min', hZ_mono, hZ_le, ?_, ?_⟩
  · intro r
    have h1 := hZ_height_pos r
    have h2 := hZ_height_le r
    have hne := hZ_height_ne_top r
    cases h : (Z r).height with
    | top => exact absurd h hne
    | coe n =>
      rw [h] at h1 h2
      simp only [ENat.toNat_natCast]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro r heq_toNat
    have : (Z r.castSucc).IsPrime := (hZ_min' r.castSucc).1.1
    have : (Z r.succ).IsPrime := (hZ_min' r.succ).1.1
    have heq_height : (Z r.castSucc).height = (Z r.succ).height := by
      have h1 := hZ_height_ne_top r.castSucc
      have h2 := hZ_height_ne_top r.succ
      rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, heq_toNat]
    have hZ_eq : Z r.castSucc = Z r.succ := by
      by_contra hne
      have hlt : Z r.castSucc < Z r.succ := lt_of_le_of_ne (hZ_mono r) hne
      have : (Z r.succ).FiniteHeight := ⟨Or.inr (hZ_height_ne_top r.succ)⟩
      have hlt_h : (Z r.castSucc).height < (Z r.succ).height :=
        Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
      rw [heq_height] at hlt_h
      exact lt_irrefl _ hlt_h
    have hstep : derivStep (I r.val) ≤ Z r.castSucc := by
      rw [hZ_eq]
      exact (hZ_min' r.succ).1.2
    have hfg : (Z r.castSucc).FG := IsNoetherian.noetherian (Z r.castSucc)
    obtain ⟨S, hS⟩ := hfg
    let e := S.equivFin
    let g : Fin S.card → EllipticAffineRing ℂ A B m := fun j => (e.symm j).1
    have hrange : Set.range g = (S : Set (EllipticAffineRing ℂ A B m)) := by
      ext x
      simp only [Set.mem_range, g]
      constructor
      · rintro ⟨j, rfl⟩; exact (e.symm j).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    refine ⟨hZ_eq, hstep, S.card, g, by rw [hrange, hS], fun j => ?_⟩
    apply hZ_le r.castSucc
    rw [← hS]
    exact Ideal.subset_span (e.symm j).2

end PrimeChainPersistence


/-! ### Part 2: Projective Places, Function-Field Product Formula, and Concrete Zero–Pole Bound -/

section ConcreteZeroPoleBound

/-! #### Exact Valuation–Order Correspondence for `placeEmbed` -/

section PlaceOrderGeneral

variable (L : Type*) {O : Type*} [Field L] [Algebra ℂ L]
variable [CommRing O] [IsDedekindDomain O]
variable [Algebra ℂ O] [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O]
variable [Algebra.IsIntegral (Polynomial ℂ) O]
variable [Algebra O L] [IsScalarTower ℂ O L] [IsFractionRing O L]

attribute [local instance] FractionRing.liftAlgebra

/-- Integer order of `f : L` at a height-one prime `v : HeightOneSpectrum O` via `placeEmbed L v`. -/
def placeOrderO (v : HeightOneSpectrum O) (f : L) : ℤ :=
  WithTop.untopD 0 (placeEmbed L v f).orderTop

/-- Exact valuation-to-`orderTop` identity for `placeEmbed L v`:
if `v.valuation L f = WithZero.exp (-k)`, then `(placeEmbed L v f).orderTop = (k : WithTop ℤ)`. -/
lemma placeEmbed_orderTop_eq_of_valuation (v : HeightOneSpectrum O) {f : L} {k : ℤ}
    (hv : v.valuation L f = WithZero.exp (-k)) :
    (placeEmbed L v f).orderTop = (k : WithTop ℤ) := by
  let uL : L := f * uniformizer L v ^ (-k)
  have hvu : v.valuation L uL = 1 := by
    rw [map_mul, map_zpow₀, hv, valuation_uniformizer, ← WithZero.exp_zsmul]
    have hz : (-k) • (-1 : ℤ) = k := by simp
    rw [hz, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  let u : (v.valuation L).valuationSubring := ⟨uL, le_of_eq hvu⟩
  have hu_res_ne : residueFun L v u ≠ 0 := by
    intro h0
    have hlt : v.valuation L u.1 < 1 := (residueMapVal_eq_zero_iff L v u).mp h0
    change v.valuation L uL < 1 at hlt
    rw [hvu] at hlt
    exact lt_irrefl _ hlt
  have hu_ord : (placeEmbed L v u.1).orderTop = (0 : WithTop ℤ) := by
    rw [placeEmbed_of_valSubring]
    apply le_antisymm
    · apply HahnSeries.orderTop_le_of_coeff_ne_zero
      change ((valSubringToPowerSeries L v u : PowerSeries ℂ) : LaurentSeries ℂ).coeff (0 : ℕ) ≠ 0
      rw [LaurentSeries.coeff_coe_powerSeries, coeff_valSubringToPowerSeries]
      exact hu_res_ne
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro n hn
      have hn_neg : n < 0 := WithTop.coe_lt_coe.mp hn
      change ((valSubringToPowerSeries L v u : PowerSeries ℂ) : LaurentSeries ℂ).coeff n = 0
      simp [PowerSeries.coeff_coe, hn_neg]
  have hpi_ord : (HahnSeries.single (1 : ℤ) (1 : ℂ)).orderTop = (1 : WithTop ℤ) :=
    HahnSeries.orderTop_single one_ne_zero
  have hpi_ne : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ≠ 0 := by
    intro h0
    have h := congrArg (fun s => HahnSeries.coeff s 1) h0
    simp at h
  have hpi_zpow_ord : (placeEmbed L v (uniformizer L v ^ k)).orderTop = (k : WithTop ℤ) := by
    rw [map_zpow₀, placeEmbed_uniformizer]
    cases k with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, SmoothCurveModel.orderTop_pow_eq, hpi_ord]
      show (m : ℕ) • ((1 : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ)
      norm_cast
      simp
    | negSucc m =>
      rw [zpow_negSucc]
      have hpow_ne : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero _ hpi_ne
      have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hpow_ne)
      have hpow_ord : ((HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (m + 1)).orderTop =
          (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [SmoothCurveModel.orderTop_pow_eq, hpi_ord]
        show (m + 1 : ℕ) • ((1 : ℤ) : WithTop ℤ) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ)
        norm_cast
        simp
      rw [SmoothCurveModel.orderTop_mul_eq, hpow_ord, SmoothCurveModel.orderTop_one] at h1
      cases hinv : (((HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (m + 1))⁻¹).orderTop with
      | top =>
        rw [hinv] at h1
        exact absurd h1 WithTop.top_ne_coe
      | coe r =>
        rw [hinv, ← WithTop.coe_add] at h1
        have hr : ((m + 1 : ℕ) : ℤ) + r = 0 := WithTop.coe_injective h1
        congr 1
        omega
  have hf_eq : f = u.1 * uniformizer L v ^ k := by
    change f = (f * uniformizer L v ^ (-k)) * uniformizer L v ^ k
    rw [mul_assoc, ← zpow_add₀ (uniformizer_ne_zero L v), neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [hf_eq]
  rw [map_mul, SmoothCurveModel.orderTop_mul_eq, hu_ord, hpi_zpow_ord, zero_add]

lemma placeOrderO_eq_of_valuation (v : HeightOneSpectrum O) {f : L} {k : ℤ}
    (hv : v.valuation L f = WithZero.exp (-k)) :
    placeOrderO L v f = k := by
  unfold placeOrderO
  rw [placeEmbed_orderTop_eq_of_valuation L v hv]
  rfl

/-- For any nonzero `x : O`, the local order of `algebraMap O L x` at `v` equals the
multiplicity of `v.asIdeal` in `normalizedFactors (Ideal.span {x})`. -/
lemma placeOrderO_algebraMap_eq_count (v : HeightOneSpectrum O) {x : O} (hx : x ≠ 0) :
    placeOrderO L v (algebraMap O L x) =
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count v.asIdeal : ℤ) := by
  apply placeOrderO_eq_of_valuation L v
  rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg hx]
  have hsr : (Ideal.span {x} : Ideal O) ≠ 0 := Submodule.span_singleton_eq_bot.mp.mt hx
  rw [Ideal.count_associates_factors_eq hsr v.isPrime v.ne_bot]

lemma placeOrderO_mul (v : HeightOneSpectrum O) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    placeOrderO L v (f * g) = placeOrderO L v f + placeOrderO L v g := by
  have hvf : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  have hvg : v.valuation L g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  obtain ⟨kf, hkf⟩ := WithZero.ne_zero_iff_exists.mp hvf
  obtain ⟨kg, hkg⟩ := WithZero.ne_zero_iff_exists.mp hvg
  set nf : ℤ := -(WithZero.log (WithZero.coe kf))
  set ng : ℤ := -(WithZero.log (WithZero.coe kg))
  have h1 : v.valuation L f = WithZero.exp (-nf) := by
    rw [← hkf, neg_neg, WithZero.exp_log (WithZero.coe_ne_zero (a := kf))]
  have h2 : v.valuation L g = WithZero.exp (-ng) := by
    rw [← hkg, neg_neg, WithZero.exp_log (WithZero.coe_ne_zero (a := kg))]
  have h12 : v.valuation L (f * g) = WithZero.exp (-(nf + ng)) := by
    rw [map_mul, h1, h2, ← WithZero.exp_add]
    congr 1; ring
  rw [placeOrderO_eq_of_valuation L v h1, placeOrderO_eq_of_valuation L v h2,
    placeOrderO_eq_of_valuation L v h12]

lemma placeOrderO_div (v : HeightOneSpectrum O) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    placeOrderO L v (f / g) = placeOrderO L v f - placeOrderO L v g := by
  have hfg : f / g * g = f := div_mul_cancel₀ f hg
  have hmul := placeOrderO_mul L v (div_ne_zero hf hg) hg
  rw [hfg] at hmul
  omega

/-- Every height-one prime `v : HeightOneSpectrum O` has inertia degree `1` over `Polynomial ℂ`,
and its relative norm `Ideal.relNorm (Polynomial ℂ) v.asIdeal` equals its contraction
`v.asIdeal.comap (algebraMap (Polynomial ℂ) O) = Ideal.span {X - C a}` for some `a : ℂ`. -/
lemma relNorm_heightOneSpectrum_eq_linear
    [Module.Finite (Polynomial ℂ) O] [Module.IsTorsionFree (Polynomial ℂ) O]
    [Algebra.IsSeparable (FractionRing (Polynomial ℂ)) (FractionRing O)]
    (v : HeightOneSpectrum O) :
    ∃ a : ℂ, Ideal.relNorm (Polynomial ℂ) v.asIdeal = Ideal.span {Polynomial.X - Polynomial.C a} ∧
      (a = 0 ↔ algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal) := by
  let p : Ideal (Polynomial ℂ) := v.asIdeal.comap (algebraMap (Polynomial ℂ) O)
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  have hp_ne_bot : p ≠ ⊥ := comap_asIdeal_ne_bot v
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne_bot
  have hv_max : v.asIdeal.IsMaximal := v.isMaximal
  have hlo : v.asIdeal.LiesOver p := ⟨rfl⟩
  obtain ⟨g, hg_eq⟩ := IsPrincipalIdealRing.principal p
  have hg_ne : g ≠ 0 := by
    intro h0; apply hp_ne_bot; rw [hg_eq, h0, Ideal.span_singleton_eq_bot]
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    apply hp_max.ne_top
    rw [hg_eq]
    exact Ideal.span_singleton_eq_top.mpr hu
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    apply hg_not_unit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    have hc_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]
    exact isUnit_C.mpr (Ne.isUnit hc_ne)
  obtain ⟨a, ha_root⟩ := IsAlgClosed.exists_root g
    (by intro h; have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h); omega)
  have hdvd : Polynomial.X - Polynomial.C a ∣ g := Polynomial.dvd_iff_isRoot.mpr ha_root
  have hlin_max : (Ideal.span {Polynomial.X - Polynomial.C a} : Ideal (Polynomial ℂ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)
  have hp_le_lin : p ≤ Ideal.span {Polynomial.X - Polynomial.C a} := by
    rw [hg_eq, Ideal.span_singleton_le_span_singleton]
    exact hdvd
  have hp_eq : p = Ideal.span {Polynomial.X - Polynomial.C a} :=
    hp_max.eq_of_le hlin_max.ne_top hp_le_lin
  have h_inertia : v.asIdeal.inertiaDeg (Polynomial ℂ) = 1 := by
    let _ : Field (Polynomial ℂ ⧸ p) := Ideal.Quotient.field p
    let _ : Field (O ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isMaximal (p := p) (q := v.asIdeal)]
    have hsurj_C : Function.Surjective (algebraMap ℂ (O ⧸ v.asIdeal)) :=
      algebraMap_quotient_surjective v
    have hsurj_q : Function.Surjective (algebraMap (Polynomial ℂ ⧸ p) (O ⧸ v.asIdeal)) := by
      intro z
      obtain ⟨c, rfl⟩ := hsurj_C z
      refine ⟨algebraMap ℂ (Polynomial ℂ ⧸ p) c, ?_⟩
      rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ ⧸ p) (O ⧸ v.asIdeal)]
    have hbij : Function.Bijective (algebraMap (Polynomial ℂ ⧸ p) (O ⧸ v.asIdeal)) :=
      ⟨RingHom.injective _, hsurj_q⟩
    let e : (Polynomial ℂ ⧸ p) ≃ₗ[Polynomial ℂ ⧸ p] (O ⧸ v.asIdeal) :=
      LinearEquiv.ofBijective (Algebra.linearMap (Polynomial ℂ ⧸ p) (O ⧸ v.asIdeal)) hbij
    change Module.finrank (Polynomial ℂ ⧸ p) (O ⧸ v.asIdeal) = 1
    rw [← LinearEquiv.finrank_eq e, Module.finrank_self]
  have hrel : Ideal.relNorm (Polynomial ℂ) v.asIdeal = p ^ (v.asIdeal.inertiaDeg (Polynomial ℂ)) :=
    Ideal.relNorm_eq_pow_of_isMaximal (R := Polynomial ℂ) (S := O) (P := v.asIdeal) (p := p)
  rw [h_inertia, pow_one, hp_eq] at hrel
  refine ⟨a, hrel, ?_⟩
  constructor
  · intro ha0
    subst ha0
    have hX : Polynomial.X ∈ p := by
      rw [hp_eq, map_zero, sub_zero]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact hX
  · intro hX
    have hX_p : Polynomial.X ∈ p := hX
    rw [hp_eq, Ideal.mem_span_singleton] at hX_p
    have hroot : Polynomial.IsRoot Polynomial.X a := Polynomial.dvd_iff_isRoot.mp hX_p
    simpa [Polynomial.IsRoot] using hroot

/-- **Integral Norm Degree & Root-Multiplicity Formula**:
For any nonzero `x : O`:
1. `∑ᶠ v : HeightOneSpectrum O, placeOrderO L v (algebraMap O L x) = (Algebra.intNorm (Polynomial ℂ) O x).natDegree`,
2. `∑ᶠ v : {v : HeightOneSpectrum O // algebraMap (Polynomial ℂ) O X ∈ v.asIdeal}, placeOrderO L v.1 (algebraMap O L x) = (Algebra.intNorm (Polynomial ℂ) O x).rootMultiplicity 0`. -/
theorem finsum_placeOrderO_algebraMap
    [Module.Finite (Polynomial ℂ) O] [Module.IsTorsionFree (Polynomial ℂ) O]
    [Algebra.IsSeparable (FractionRing (Polynomial ℂ)) (FractionRing O)]
    {x : O} (hx : x ≠ 0) :
    (Function.support (fun v : HeightOneSpectrum O => placeOrderO L v (algebraMap O L x))).Finite ∧
    (∑ᶠ v : HeightOneSpectrum O, placeOrderO L v (algebraMap O L x)) =
      ((Algebra.intNorm (Polynomial ℂ) O x).natDegree : ℤ) ∧
    (∑ᶠ v : {v : HeightOneSpectrum O // algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal},
      placeOrderO L v.1 (algebraMap O L x)) =
      ((Algebra.intNorm (Polynomial ℂ) O x).rootMultiplicity 0 : ℤ) := by
  have hI_ne : (Ideal.span {x} : Ideal O) ≠ 0 := Submodule.span_singleton_eq_bot.mp.mt hx
  set F : Multiset (Ideal O) := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  have hF_prod : F.prod = Ideal.span {x} :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI_ne)
  have hF_prime : ∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    exact ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩
  have hrel_F : ∀ P : Ideal O, P ∈ F →
      ∃ a : ℂ, Ideal.relNorm (Polynomial ℂ) P = Ideal.span {Polynomial.X - Polynomial.C a} ∧
        (a = 0 ↔ algebraMap (Polynomial ℂ) O Polynomial.X ∈ P) := by
    intro P hP
    let v : HeightOneSpectrum O := ⟨P, (hF_prime P hP).1, (hF_prime P hP).2⟩
    exact relNorm_heightOneSpectrum_eq_linear (O := O) v
  have hex_lin : ∃ r : Multiset ℂ,
      r.card = F.card ∧
      r.count 0 = (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).card ∧
      Ideal.relNorm (Polynomial ℂ) F.prod =
        Ideal.span {(r.map fun a => Polynomial.X - Polynomial.C a).prod} := by
    suffices h : ∀ G : Multiset (Ideal O),
        (∀ P ∈ G, ∃ a : ℂ, Ideal.relNorm (Polynomial ℂ) P = Ideal.span {Polynomial.X - Polynomial.C a} ∧
          (a = 0 ↔ algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)) →
        ∃ r : Multiset ℂ,
          r.card = G.card ∧
          r.count 0 = (G.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).card ∧
          Ideal.relNorm (Polynomial ℂ) G.prod =
            Ideal.span {(r.map fun a => Polynomial.X - Polynomial.C a).prod} from h F hrel_F
    intro G
    induction G using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨0, by simp, by simp, ?_⟩
      simp [Ideal.one_eq_top]
    | cons P s ih =>
      intro hG
      obtain ⟨a, ha_rel, ha_zero⟩ := hG P (Multiset.mem_cons_self P s)
      obtain ⟨r, hr_card, hr_zero, hr_prod⟩ := ih (fun Q hQ => hG Q (Multiset.mem_cons_of_mem hQ))
      refine ⟨a ::ₘ r, ?_, ?_, ?_⟩
      · simp [hr_card]
      · rw [Multiset.count_cons, Multiset.filter_cons]
        by_cases hX : algebraMap (Polynomial ℂ) O Polynomial.X ∈ P
        · have ha0 : a = 0 := ha_zero.mpr hX
          simp [hX, ha0, hr_zero]
        · have ha0 : (0 : ℂ) ≠ a := fun h => hX (ha_zero.mp h.symm)
          simp [hX, ha0, hr_zero]
      · rw [Multiset.prod_cons, map_mul, ha_rel, hr_prod, Ideal.span_singleton_mul_span_singleton,
          Multiset.map_cons, Multiset.prod_cons]
  obtain ⟨r, hr_card, hr_zero, hr_prod⟩ := hex_lin
  rw [hF_prod, Ideal.relNorm_singleton] at hr_prod
  set q : Polynomial ℂ := (r.map fun a => Polynomial.X - Polynomial.C a).prod
  have hq_ne : q ≠ 0 := by
    intro h0
    rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨a, _, ha⟩
    exact Polynomial.X_sub_C_ne_zero a ha
  have hint_ne : Algebra.intNorm (Polynomial ℂ) O x ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hr_prod
    exact hq_ne (Ideal.span_singleton_eq_bot.mp hr_prod.symm)
  have hassoc : Associated (Algebra.intNorm (Polynomial ℂ) O x) q :=
    Ideal.span_singleton_eq_span_singleton.mp hr_prod
  obtain ⟨u, hu⟩ := hassoc
  have hu_deg : (u : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_ne : (u : Polynomial ℂ) ≠ 0 := u.isUnit.ne_zero
  have hu_root0 : (u : Polynomial ℂ).rootMultiplicity 0 = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hroot
    exfalso
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hc : (u : Polynomial ℂ).coeff 0 = 0 := by
      rw [h0, Polynomial.IsRoot.def, Polynomial.eval_C] at hroot
      exact hroot
    apply hu_ne
    rw [h0, hc, map_zero]
  have hq_deg : q.natDegree = r.card := by
    suffices h : ∀ t : Multiset ℂ, ((t.map fun b => Polynomial.X - Polynomial.C b).prod).natDegree = t.card from h r
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hs_ne : (s.map fun b => Polynomial.X - Polynomial.C b).prod ≠ 0 := by
        intro h0
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨b, _, hb⟩
        exact Polynomial.X_sub_C_ne_zero b hb
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hs_ne,
        Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
      omega
  have hq_root0 : q.rootMultiplicity 0 = r.count 0 := by
    suffices h : ∀ t : Multiset ℂ, ((t.map fun b => Polynomial.X - Polynomial.C b).prod).rootMultiplicity 0 = t.count 0 from h r
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      have hs_ne : (s.map fun b => Polynomial.X - Polynomial.C b).prod ≠ 0 := by
        intro h0
        rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨b, _, hb⟩
        exact Polynomial.X_sub_C_ne_zero b hb
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hs_ne),
        ih, Multiset.count_cons, Polynomial.rootMultiplicity_X_sub_C]
      by_cases ha0 : a = 0
      · subst ha0; simp; omega
      · have hne : (0 : ℂ) ≠ a := Ne.symm ha0
        simp [hne]
  have hint_deg : (Algebra.intNorm (Polynomial ℂ) O x).natDegree = F.card := by
    rw [← hr_card, ← hq_deg, ← hu, Polynomial.natDegree_mul hint_ne hu_ne, hu_deg, add_zero]
  have hint_root0 : (Algebra.intNorm (Polynomial ℂ) O x).rootMultiplicity 0 =
      (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).card := by
    rw [← hr_zero, ← hq_root0, ← hu,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hint_ne hu_ne), hu_root0, add_zero]
  let S_fin : Finset (HeightOneSpectrum O) :=
    F.toFinset.attach.image fun P =>
      ⟨P.1, (hF_prime P.1 (Multiset.mem_toFinset.mp P.2)).1,
            (hF_prime P.1 (Multiset.mem_toFinset.mp P.2)).2⟩
  have hsupp_sub : Function.support (fun v : HeightOneSpectrum O => placeOrderO L v (algebraMap O L x)) ⊆
      (S_fin : Set (HeightOneSpectrum O)) := by
    intro v hv
    rw [Function.mem_support, placeOrderO_algebraMap_eq_count L v hx] at hv
    have hcnt : F.count v.asIdeal ≠ 0 := by exact_mod_cast hv
    have hmem : v.asIdeal ∈ F := Multiset.count_ne_zero.mp hcnt
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, ?_⟩
    cases v; rfl
  have hsupp_fin : (Function.support (fun v : HeightOneSpectrum O =>
      placeOrderO L v (algebraMap O L x))).Finite := S_fin.finite_toSet.subset hsupp_sub
  have hsum_all : (∑ᶠ v : HeightOneSpectrum O, placeOrderO L v (algebraMap O L x)) = (F.card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub]
    have hcast : ∑ v ∈ S_fin, placeOrderO L v (algebraMap O L x) =
        ((∑ v ∈ S_fin, F.count v.asIdeal : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ => placeOrderO_algebraMap_eq_count L v hx
    rw [hcast]
    congr 1
    have himg : ∑ v ∈ S_fin, F.count v.asIdeal = ∑ P ∈ F.toFinset, F.count P := by
      dsimp only [S_fin]
      rw [Finset.sum_image]
      · exact Finset.sum_attach F.toFinset (fun P => F.count P)
      · intro a _ b _ hab
        exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)
    rw [himg, Multiset.toFinset_sum_count_eq]
  let S_inf : Finset {v : HeightOneSpectrum O // algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal} :=
    S_fin.subtype (fun v => algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal)
  have hsupp_inf : Function.support
      (fun v : {v : HeightOneSpectrum O // algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal} =>
        placeOrderO L v.1 (algebraMap O L x)) ⊆ (S_inf : Set _) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_subtype]
    exact hsupp_sub hv
  have hsum_inf :
      (∑ᶠ v : {v : HeightOneSpectrum O // algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal},
        placeOrderO L v.1 (algebraMap O L x)) =
      ((F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_inf]
    have hcast : ∑ v ∈ S_inf, placeOrderO L v.1 (algebraMap O L x) =
        ((∑ v ∈ S_inf, F.count v.1.asIdeal : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ => placeOrderO_algebraMap_eq_count L v.1 hx
    rw [hcast]
    congr 1
    have h1 : ∑ v ∈ S_inf, F.count v.1.asIdeal =
        ∑ v ∈ S_fin.filter (fun v => algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal),
          F.count v.asIdeal := by
      dsimp only [S_inf]
      refine Finset.sum_bij (fun v _ => v.1)
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_subtype.mp hv), v.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hv).1, rfl⟩)
        (fun _ _ => rfl)
    rw [h1]
    have h2 : ∑ v ∈ S_fin.filter (fun v => algebraMap (Polynomial ℂ) O Polynomial.X ∈ v.asIdeal),
          F.count v.asIdeal =
        ∑ P ∈ F.toFinset.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P),
          F.count P := by
      dsimp only [S_fin]
      rw [Finset.filter_image, Finset.sum_image]
      · rw [← Finset.sum_attach (F.toFinset.filter _)]
        refine Finset.sum_bij
          (fun a ha => ⟨a.1, Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun b _ => ⟨⟨b.1, (Finset.mem_filter.mp b.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp b.2).2⟩, rfl⟩)
          (fun _ _ => rfl)
      · intro a _ b _ hab
        exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)
    rw [h2]
    have h3 : (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).toFinset =
        F.toFinset.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P) := by
      ext P; simp
    rw [← h3]
    have h4 : ∑ P ∈ (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).toFinset,
          F.count P =
        ∑ P ∈ (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).toFinset,
          (F.filter (fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P)).count P := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hX : algebraMap (Polynomial ℂ) O Polynomial.X ∈ P :=
        (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hP)).2
      rw [Multiset.count_filter_of_pos (p := fun P => algebraMap (Polynomial ℂ) O Polynomial.X ∈ P) hX]
    rw [h4, Multiset.toFinset_sum_count_eq]
  exact ⟨hsupp_fin, hsum_all.trans (congrArg Nat.cast hint_deg.symm),
    hsum_inf.trans (congrArg Nat.cast hint_root0.symm)⟩

end PlaceOrderGeneral

/-! #### Disjoint Projective Places `ProjPlace Γ` and Product Formula -/

section ProjPlaceProductFormula

variable {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)

/-- Predicate identifying the places of `O_inf Γ` lying over `t = ∞` (i.e., `t⁻¹ = 0`). -/
def IsInfinitePlace (v : HeightOneSpectrum (O_inf Γ)) : Prop :=
  algebraMap (Polynomial ℂ) (O_inf Γ) Polynomial.X ∈ v.asIdeal

/-- The disjoint smooth projective places of `Γ`: all finite places `HeightOneSpectrum (O_fin Γ)`
plus the infinite places `{v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v}`. -/
def ProjPlace : Type :=
  HeightOneSpectrum (O_fin Γ) ⊕ {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v}

/-- Canonical injection `ProjPlace Γ → CurvePlace Γ`. -/
def projToCurvePlace : ProjPlace Γ → CurvePlace Γ
  | Sum.inl v => Sum.inl v
  | Sum.inr v => Sum.inr v.1

/-- Local Laurent-series embedding at a projective place `p : ProjPlace Γ`. -/
def projEmbed (p : ProjPlace Γ) : Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ :=
  curveEmbed Γ (projToCurvePlace Γ p)

/-- Integer vanishing/pole order of `f : Γ.FuncField` at `p : ProjPlace Γ`. -/
def placeOrder (p : ProjPlace Γ) (f : Γ.FuncField) : ℤ :=
  WithTop.untopD 0 (projEmbed Γ p f).orderTop

/-- Nonnegative zero order `max 0 (ord_p f)` of `f` at `p : ProjPlace Γ`. -/
def zeroOrd (p : ProjPlace Γ) (f : Γ.FuncField) : ℕ :=
  (placeOrder Γ p f).toNat

/-- Nonnegative pole order `max 0 (-ord_p f)` of `f` at `p : ProjPlace Γ`. -/
def poleOrd (p : ProjPlace Γ) (f : Γ.FuncField) : ℕ :=
  (-placeOrder Γ p f).toNat

lemma zeroOrd_sub_poleOrd (p : ProjPlace Γ) (f : Γ.FuncField) :
    (zeroOrd Γ p f : ℤ) - (poleOrd Γ p f : ℤ) = placeOrder Γ p f := by
  unfold zeroOrd poleOrd
  omega

lemma projEmbed_ne_zero (p : ProjPlace Γ) {f : Γ.FuncField} (hf : f ≠ 0) :
    projEmbed Γ p f ≠ 0 :=
  (map_ne_zero_iff (projEmbed Γ p) (RingHom.injective _)).mpr hf

lemma projEmbed_orderTop_eq_placeOrder (p : ProjPlace Γ) {f : Γ.FuncField} (hf : f ≠ 0) :
    (projEmbed Γ p f).orderTop = (placeOrder Γ p f : WithTop ℤ) := by
  unfold placeOrder
  have hne : (projEmbed Γ p f).orderTop ≠ ⊤ :=
    HahnSeries.orderTop_ne_top.mpr (projEmbed_ne_zero Γ p hf)
  cases h : (projEmbed Γ p f).orderTop with
  | top => exact absurd h hne
  | coe k => rfl

lemma poleOrd_eq_zero_of_orderTop_nonneg (p : ProjPlace Γ) {f : Γ.FuncField}
    (h : (0 : WithTop ℤ) ≤ (projEmbed Γ p f).orderTop) :
    poleOrd Γ p f = 0 := by
  by_cases hf : f = 0
  · simp [poleOrd, placeOrder, hf]
  · rw [projEmbed_orderTop_eq_placeOrder Γ p hf] at h
    have h0 : (0 : ℤ) ≤ placeOrder Γ p f := WithTop.coe_le_coe.mp h
    unfold poleOrd
    omega

lemma neg_poleOrd_le_orderTop (p : ProjPlace Γ) (f : Γ.FuncField) :
    ((-(poleOrd Γ p f : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ p f).orderTop := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [projEmbed_orderTop_eq_placeOrder Γ p hf, WithTop.coe_le_coe]
    unfold poleOrd
    omega

lemma poleOrd_le_of_neg_le_orderTop (p : ProjPlace Γ) {f : Γ.FuncField} {n : ℕ}
    (h : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ p f).orderTop) :
    poleOrd Γ p f ≤ n := by
  by_cases hf : f = 0
  · simp [poleOrd, placeOrder, hf]
  · rw [projEmbed_orderTop_eq_placeOrder Γ p hf, WithTop.coe_le_coe] at h
    unfold poleOrd
    omega

/-- `O_fin Γ` is a finite `Polynomial ℂ`-module. -/
lemma moduleFinite_OFin : Module.Finite (Polynomial ℂ) (O_fin Γ) := by
  let _ := Γ.instAlgebraPolyFuncField
  let _ := Γ.instAlgebraRatFuncFuncField
  have _ := ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ
  have _ := Γ.concreteCurve_functionField
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : Algebra.IsSeparable (RatFunc ℂ) Γ.FuncField :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) Γ.FuncField
  change Module.Finite (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  exact IsIntegralClosure.finite (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField (integralClosure (Polynomial ℂ) Γ.FuncField)

/-- `O_inf Γ` is a finite `Polynomial ℂ`-module. -/
lemma moduleFinite_OInf : Module.Finite (Polynomial ℂ) (O_inf Γ) := by
  let _ := instAlgebraPolyFuncFieldInv Γ
  let _ := instAlgebraRatFuncFuncFieldInv Γ
  have _ := isScalarTower_poly_ratFunc_func_inv Γ
  have _ := finite_ratFunc_func_inv Γ
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : Algebra.IsSeparable (RatFunc ℂ) Γ.FuncField :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) Γ.FuncField
  change Module.Finite (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  exact IsIntegralClosure.finite (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField (integralClosure (Polynomial ℂ) Γ.FuncField)

/-- `Module.IsTorsionFree (Polynomial ℂ) (O_fin Γ)`. -/
lemma isTorsionFree_OFin : Module.IsTorsionFree (Polynomial ℂ) (O_fin Γ) := by
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) (O_fin Γ)) := by
    intro p q hpq
    apply Γ.polyToFuncField_injective
    exact congrArg (algebraMap (O_fin Γ) Γ.FuncField) hpq
  have : FaithfulSMul (Polynomial ℂ) (O_fin Γ) :=
    ⟨fun {p q} h => hinj (by simpa [Algebra.smul_def] using h 1)⟩
  exact inferInstance

/-- `Module.IsTorsionFree (Polynomial ℂ) (O_inf Γ)`. -/
lemma isTorsionFree_OInf : Module.IsTorsionFree (Polynomial ℂ) (O_inf Γ) := by
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) (O_inf Γ)) := by
    intro p q hpq
    have h := congrArg (algebraMap (O_inf Γ) Γ.FuncField) hpq
    change Γ.ratFuncToFuncField (Polynomial.aeval (RatFunc.X⁻¹) p) =
      Γ.ratFuncToFuncField (Polynomial.aeval (RatFunc.X⁻¹) q) at h
    exact aeval_X_inv_injective (RingHom.injective Γ.ratFuncToFuncField h)
  have : FaithfulSMul (Polynomial ℂ) (O_inf Γ) :=
    ⟨fun {p q} h => hinj (by simpa [Algebra.smul_def] using h 1)⟩
  exact inferInstance

/-- Helper: if `e : K ≃+* K` is an involution intertwining two `K`-algebra structures on a
finite-dimensional field `L`, then `Algebra.norm` transforms by `e`. -/
lemma norm_eq_map_norm_of_invol {K L : Type*} [Field K] [Field L]
    (e : K ≃+* K) (he : ∀ r, e (e r) = r)
    (alg₁ alg₂ : Algebra K L)
    (hfin : @Module.Finite K L _ _ alg₁.toModule)
    (hmap : ∀ r : K, @algebraMap K L _ _ alg₂ r = @algebraMap K L _ _ alg₁ (e r))
    (f : L) :
    @Algebra.norm K L _ _ alg₂ f = e (@Algebra.norm K L _ _ alg₁ f) := by
  -- Extract basis `v : Fin n → L` and matrix `M` over `alg₁`.
  have h1 : ∃ (n : ℕ) (v : Fin n → L) (M : Matrix (Fin n) (Fin n) K),
      (∀ c : Fin n → K, (∑ i, @algebraMap K L _ _ alg₁ (c i) * v i = 0) → ∀ i, c i = 0) ∧
      (∀ x : L, ∃ c : Fin n → K, x = ∑ i, @algebraMap K L _ _ alg₁ (c i) * v i) ∧
      (∀ j : Fin n, f * v j = ∑ i, @algebraMap K L _ _ alg₁ (M i j) * v i) ∧
      @Algebra.norm K L _ _ alg₁ f = M.det := by
    let _ : Algebra K L := alg₁
    have _ : Module.Finite K L := hfin
    let b := Module.finBasis K L
    let n := Module.finrank K L
    refine ⟨n, b, Algebra.leftMulMatrix b f, ?_, ?_, ?_, Algebra.norm_eq_matrix_det b f⟩
    · intro c hc i
      have hc' : ∑ j : Fin n, c j • b j = 0 := by
        simpa only [Algebra.smul_def] using hc
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hc' i
    · intro x
      refine ⟨fun i => b.repr x i, ?_⟩
      simpa only [Algebra.smul_def] using (b.sum_repr x).symm
    · intro j
      have hrepr := (b.sum_repr (f * b j)).symm
      simpa only [Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul] using hrepr
  rcases h1 with ⟨n, v, M, hli₁, hspan₁, hmul₁, hdet₁⟩
  -- Now work purely under `alg₂`!
  let _ : Algebra K L := alg₂
  have hli₂ : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j : Fin n, @algebraMap K L _ _ alg₁ (e (c j)) * v j = 0 := by
      simpa only [Algebra.smul_def, hmap] using hc
    have h0 := hli₁ (fun j => e (c j)) hc' i
    simpa [he] using congrArg e h0
  have htop₂ : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    obtain ⟨c, rfl⟩ := hspan₁ x
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsm : @algebraMap K L _ _ alg₁ (c i) * v i = (e (c i)) • v i := by
      rw [Algebra.smul_def, hmap, he]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Fin n) K L := Module.Basis.mk hli₂ htop₂
  have hb₂ : ∀ i, b₂ i = v i := fun i => by simp [b₂]
  have hmat₂ : Algebra.leftMulMatrix b₂ f = M.map e := by
    ext i j
    have hmul₂ : f * b₂ j = ∑ k : Fin n, (e (M k j)) • b₂ k := by
      rw [hb₂ j, hmul₁ j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hb₂ k, Algebra.smul_def, hmap, he]
    have hcoord := congrArg (fun x => b₂.repr x i) hmul₂
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    rw [Algebra.leftMulMatrix_eq_repr_mul, hcoord]
    rfl
  rw [Algebra.norm_eq_matrix_det b₂ f, hmat₂, hdet₁]
  exact (RingHom.map_det e.toRingHom M).symm

/-- Relating the two `RatFunc ℂ`-norms on `Γ.FuncField` (over `ℂ(t)` vs `ℂ(t⁻¹)`):
`norm_{ℂ(t⁻¹)} f = invRatFuncHom (norm_{ℂ(t)} f)`. -/
lemma norm_inv_eq_invRatFuncHom_norm (f : Γ.FuncField) :
    @Algebra.norm (RatFunc ℂ) Γ.FuncField _ _ (instAlgebraRatFuncFuncFieldInv Γ) f =
      invRatFuncHom (@Algebra.norm (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField f) :=
  norm_eq_map_norm_of_invol invRatFuncEquiv.toRingEquiv invRatFuncHom_involutive
    Γ.instAlgebraRatFuncFuncField (instAlgebraRatFuncFuncFieldInv Γ)
    Γ.concreteCurve_functionField (fun _ => rfl) f

/-- Helper: `X^d * aeval (X⁻¹) p = p.reverse` in `RatFunc ℂ` for `p : Polynomial ℂ` of degree `d`. -/
lemma X_pow_mul_invRatFuncHom_eq_reverse (p : Polynomial ℂ) :
    (RatFunc.X : RatFunc ℂ) ^ p.natDegree * invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p.reverse := by
  rw [invRatFuncHom_algebraMap]
  have hX_ne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  set d := p.natDegree with hd_def
  have hp_sum : Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) p =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (Polynomial.C (p.coeff i) * Polynomial.X ^ i) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum]
  rw [hp_sum, Finset.mul_sum]
  have hrev : p.reverse = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i) := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ d
    · rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
      rw [Finset.sum_eq_single (d - k)]
      · have hsub : d - (d - k) = k := by omega
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · rfl
        · omega
      · intro i hi hne
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hne' : k ≠ d - i := by omega
        simp [hne']
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_reverse]
      have hrev_gt : Polynomial.revAt p.natDegree k = k := by
        change Polynomial.revAtFun p.natDegree k = k
        unfold Polynomial.revAtFun
        rw [ite_eq_right_iff]
        intro hle; omega
      rw [hrev_gt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : k ≠ d - i := by omega
      simp [hne']
  rw [hrev, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, RatFunc.algebraMap_X]
  have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (p.coeff i)) =
      algebraMap ℂ (RatFunc ℂ) (p.coeff i) := by rw [RatFunc.algebraMap_eq_C]; rfl
  rw [hC]
  have hpow : (RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
      (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
    have hd : d = (d - i) + i := by omega
    conv_lhs => rw [hd, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hX_ne, one_pow, mul_one]
  calc (RatFunc.X : RatFunc ℂ) ^ d * (algebraMap ℂ (RatFunc ℂ) (p.coeff i) * (RatFunc.X⁻¹) ^ i)
      = algebraMap ℂ (RatFunc ℂ) (p.coeff i) * ((RatFunc.X : RatFunc ℂ) ^ d * (RatFunc.X⁻¹) ^ i) := by ring
    _ = algebraMap ℂ (RatFunc ℂ) (p.coeff i) * (RatFunc.X : RatFunc ℂ) ^ (d - i) := by rw [hpow]

lemma reverse_rootMultiplicity_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    p.reverse.rootMultiplicity 0 = 0 := by
  rw [Polynomial.rootMultiplicity_eq_zero_iff]
  intro hroot
  exfalso
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse] at hroot
  exact Polynomial.leadingCoeff_ne_zero.mpr hp hroot

/-- **Concrete Function-Field Product Formula (`projPlace_sum_order_eq_zero`)**:
For every nonzero function `f : Γ.FuncField`, the support of `placeOrder Γ · f` on `ProjPlace Γ`
is finite and `∑ᶠ p : ProjPlace Γ, placeOrder Γ p f = 0`, equivalently
`∑ᶠ p : ProjPlace Γ, zeroOrd Γ p f = ∑ᶠ p : ProjPlace Γ, poleOrd Γ p f`. -/
theorem projPlace_sum_order_eq_zero {f : Γ.FuncField} (hf : f ≠ 0) :
    (Function.support (fun p : ProjPlace Γ => placeOrder Γ p f)).Finite ∧
    (∑ᶠ p : ProjPlace Γ, placeOrder Γ p f) = 0 ∧
    (∑ᶠ p : ProjPlace Γ, zeroOrd Γ p f) = (∑ᶠ p : ProjPlace Γ, poleOrd Γ p f) := by
  have : Module.Finite (Polynomial ℂ) (O_fin Γ) := moduleFinite_OFin Γ
  have : Module.Finite (Polynomial ℂ) (O_inf Γ) := moduleFinite_OInf Γ
  have : Module.IsTorsionFree (Polynomial ℂ) (O_fin Γ) := isTorsionFree_OFin Γ
  have : Module.IsTorsionFree (Polynomial ℂ) (O_inf Γ) := isTorsionFree_OInf Γ
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := O_fin Γ) f
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha_ne : a ≠ 0 := by
    intro h0; apply hf; rw [← hab, h0, map_zero, zero_div]
  have haL : algebraMap (O_fin Γ) Γ.FuncField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (O_fin Γ) Γ.FuncField)).mpr ha_ne
  have hbL : algebraMap (O_fin Γ) Γ.FuncField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (O_fin Γ) Γ.FuncField)).mpr hb_ne
  obtain ⟨a', b', hb'_mem, hab'⟩ := IsFractionRing.div_surjective (A := O_inf Γ) f
  have hb'_ne : b' ≠ 0 := nonZeroDivisors.ne_zero hb'_mem
  have ha'_ne : a' ≠ 0 := by
    intro h0; apply hf; rw [← hab', h0, map_zero, zero_div]
  have ha'L : algebraMap (O_inf Γ) Γ.FuncField a' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (O_inf Γ) Γ.FuncField)).mpr ha'_ne
  have hb'L : algebraMap (O_inf Γ) Γ.FuncField b' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (O_inf Γ) Γ.FuncField)).mpr hb'_ne
  let _ : Algebra (FractionRing (Polynomial ℂ)) (FractionRing (O_fin Γ)) :=
    FractionRing.liftAlgebra (Polynomial ℂ) (FractionRing (O_fin Γ))
  let _ : Algebra (FractionRing (Polynomial ℂ)) (FractionRing (O_inf Γ)) :=
    FractionRing.liftAlgebra (Polynomial ℂ) (FractionRing (O_inf Γ))
  have : CharZero (FractionRing (Polynomial ℂ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ)))
  have hfin_frac_fin : Module.Finite (FractionRing (Polynomial ℂ)) (FractionRing (O_fin Γ)) := by
    have hfinO : Module.Finite (Polynomial ℂ) (O_fin Γ) := moduleFinite_OFin Γ
    exact Module.Finite.of_isLocalizedModule (nonZeroDivisors (Polynomial ℂ))
      (IsScalarTower.toAlgHom (Polynomial ℂ) (O_fin Γ) (FractionRing (O_fin Γ))).toLinearMap
  have hfin_frac_inf : Module.Finite (FractionRing (Polynomial ℂ)) (FractionRing (O_inf Γ)) := by
    have hfinO : Module.Finite (Polynomial ℂ) (O_inf Γ) := moduleFinite_OInf Γ
    exact Module.Finite.of_isLocalizedModule (nonZeroDivisors (Polynomial ℂ))
      (IsScalarTower.toAlgHom (Polynomial ℂ) (O_inf Γ) (FractionRing (O_inf Γ))).toLinearMap
  have : Algebra.IsIntegral (FractionRing (Polynomial ℂ)) (FractionRing (O_fin Γ)) :=
    Algebra.IsIntegral.of_finite (FractionRing (Polynomial ℂ)) (FractionRing (O_fin Γ))
  have : Algebra.IsIntegral (FractionRing (Polynomial ℂ)) (FractionRing (O_inf Γ)) :=
    Algebra.IsIntegral.of_finite (FractionRing (Polynomial ℂ)) (FractionRing (O_inf Γ))
  have : Algebra.IsSeparable (FractionRing (Polynomial ℂ)) (FractionRing (O_fin Γ)) :=
    Algebra.IsSeparable.of_integral _ _
  have : Algebra.IsSeparable (FractionRing (Polynomial ℂ)) (FractionRing (O_inf Γ)) :=
    Algebra.IsSeparable.of_integral _ _
  obtain ⟨hsupp_a, hsum_a, _⟩ := finsum_placeOrderO_algebraMap (L := Γ.FuncField) (O := O_fin Γ) ha_ne
  obtain ⟨hsupp_b, hsum_b, _⟩ := finsum_placeOrderO_algebraMap (L := Γ.FuncField) (O := O_fin Γ) hb_ne
  obtain ⟨hsupp_a', _, hsum_a'_inf⟩ := finsum_placeOrderO_algebraMap (L := Γ.FuncField) (O := O_inf Γ) ha'_ne
  obtain ⟨hsupp_b', _, hsum_b'_inf⟩ := finsum_placeOrderO_algebraMap (L := Γ.FuncField) (O := O_inf Γ) hb'_ne
  have hord_fin : ∀ v : HeightOneSpectrum (O_fin Γ),
      placeOrder Γ (Sum.inl v) f =
        placeOrderO Γ.FuncField v (algebraMap (O_fin Γ) Γ.FuncField a) -
        placeOrderO Γ.FuncField v (algebraMap (O_fin Γ) Γ.FuncField b) := fun v => by
    change placeOrderO Γ.FuncField v f = _
    rw [← hab, placeOrderO_div Γ.FuncField v haL hbL]
  have hsupp_fin : (Function.support (fun v : HeightOneSpectrum (O_fin Γ) =>
      placeOrder Γ (Sum.inl v) f)).Finite := by
    refine (hsupp_a.union hsupp_b).subset fun v hv => ?_
    rw [Function.mem_support, hord_fin v] at hv
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    rw [hnot.1, hnot.2, sub_self] at hv
    exact hv rfl
  have hsum_fin : (∑ᶠ v : HeightOneSpectrum (O_fin Γ), placeOrder Γ (Sum.inl v) f) =
      ((Algebra.intNorm (Polynomial ℂ) (O_fin Γ) a).natDegree : ℤ) -
      ((Algebra.intNorm (Polynomial ℂ) (O_fin Γ) b).natDegree : ℤ) := by
    simp_rw [hord_fin]
    rw [finsum_sub_distrib hsupp_a hsupp_b, hsum_a, hsum_b]
  have hord_inf : ∀ w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v},
      placeOrder Γ (Sum.inr w) f =
        placeOrderO Γ.FuncField w.1 (algebraMap (O_inf Γ) Γ.FuncField a') -
        placeOrderO Γ.FuncField w.1 (algebraMap (O_inf Γ) Γ.FuncField b') := fun w => by
    change placeOrderO Γ.FuncField w.1 f = _
    rw [← hab', placeOrderO_div Γ.FuncField w.1 ha'L hb'L]
  have hsupp_a'_sub : (Function.support (fun w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v} =>
      placeOrderO Γ.FuncField w.1 (algebraMap (O_inf Γ) Γ.FuncField a'))).Finite :=
    hsupp_a'.preimage Subtype.val_injective.injOn
  have hsupp_b'_sub : (Function.support (fun w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v} =>
      placeOrderO Γ.FuncField w.1 (algebraMap (O_inf Γ) Γ.FuncField b'))).Finite :=
    hsupp_b'.preimage Subtype.val_injective.injOn
  have hsupp_inf : (Function.support (fun w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v} =>
      placeOrder Γ (Sum.inr w) f)).Finite := by
    refine (hsupp_a'_sub.union hsupp_b'_sub).subset fun w hw => ?_
    rw [Function.mem_support, hord_inf w] at hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    rw [hnot.1, hnot.2, sub_self] at hw
    exact hw rfl
  have hsum_inf :
      (∑ᶠ w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v},
        placeOrder Γ (Sum.inr w) f) =
      ((Algebra.intNorm (Polynomial ℂ) (O_inf Γ) a').rootMultiplicity 0 : ℤ) -
      ((Algebra.intNorm (Polynomial ℂ) (O_inf Γ) b').rootMultiplicity 0 : ℤ) := by
    simp_rw [hord_inf]
    rw [finsum_sub_distrib hsupp_a'_sub hsupp_b'_sub]
    exact congrArg₂ (· - ·) hsum_a'_inf hsum_b'_inf
  set p := Algebra.intNorm (Polynomial ℂ) (O_fin Γ) a
  set q := Algebra.intNorm (Polynomial ℂ) (O_fin Γ) b
  set p' := Algebra.intNorm (Polynomial ℂ) (O_inf Γ) a'
  set q' := Algebra.intNorm (Polynomial ℂ) (O_inf Γ) b'
  have hp_ne : p ≠ 0 := fun h0 => ha_ne (Algebra.intNorm_eq_zero.mp h0)
  have hq_ne : q ≠ 0 := fun h0 => hb_ne (Algebra.intNorm_eq_zero.mp h0)
  have hp'_ne : p' ≠ 0 := fun h0 => ha'_ne (Algebra.intNorm_eq_zero.mp h0)
  have hq'_ne : q' ≠ 0 := fun h0 => hb'_ne (Algebra.intNorm_eq_zero.mp h0)
  have hnorm_fin :
      @Algebra.norm (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField f =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    let _ := Γ.instAlgebraPolyFuncField
    let _ := Γ.instAlgebraRatFuncFuncField
    have _ := ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ
    have _ : FiniteDimensional (RatFunc ℂ) Γ.FuncField := Γ.concreteCurve_functionField
    have _ : IsScalarTower (Polynomial ℂ) (O_fin Γ) Γ.FuncField :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h1 : Algebra.norm (RatFunc ℂ) (algebraMap (O_fin Γ) Γ.FuncField a) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p :=
      (Algebra.algebraMap_intNorm (A := Polynomial ℂ) (B := O_fin Γ) (K := RatFunc ℂ) (L := Γ.FuncField) a).symm
    have h2 : Algebra.norm (RatFunc ℂ) (algebraMap (O_fin Γ) Γ.FuncField b) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
      (Algebra.algebraMap_intNorm (A := Polynomial ℂ) (B := O_fin Γ) (K := RatFunc ℂ) (L := Γ.FuncField) b).symm
    have hmul : f * algebraMap (O_fin Γ) Γ.FuncField b = algebraMap (O_fin Γ) Γ.FuncField a := by
      rw [← hab, div_mul_cancel₀ _ hbL]
    have hnm := congrArg (Algebra.norm (RatFunc ℂ)) hmul
    rw [map_mul, h1, h2] at hnm
    have hq_rf0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hq_ne
    exact eq_div_of_mul_eq hq_rf0 hnm
  have hnorm_inf :
      @Algebra.norm (RatFunc ℂ) Γ.FuncField _ _ (instAlgebraRatFuncFuncFieldInv Γ) f =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p' / algebraMap (Polynomial ℂ) (RatFunc ℂ) q' := by
    let _ := instAlgebraPolyFuncFieldInv Γ
    let _ := instAlgebraRatFuncFuncFieldInv Γ
    have _ := isScalarTower_poly_ratFunc_func_inv Γ
    have _ : FiniteDimensional (RatFunc ℂ) Γ.FuncField := finite_ratFunc_func_inv Γ
    have _ : IsScalarTower (Polynomial ℂ) (O_inf Γ) Γ.FuncField :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h1 : Algebra.norm (RatFunc ℂ) (algebraMap (O_inf Γ) Γ.FuncField a') =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p' :=
      (Algebra.algebraMap_intNorm (A := Polynomial ℂ) (B := O_inf Γ) (K := RatFunc ℂ) (L := Γ.FuncField) a').symm
    have h2 : Algebra.norm (RatFunc ℂ) (algebraMap (O_inf Γ) Γ.FuncField b') =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q' :=
      (Algebra.algebraMap_intNorm (A := Polynomial ℂ) (B := O_inf Γ) (K := RatFunc ℂ) (L := Γ.FuncField) b').symm
    have hmul : f * algebraMap (O_inf Γ) Γ.FuncField b' = algebraMap (O_inf Γ) Γ.FuncField a' := by
      rw [← hab', div_mul_cancel₀ _ hb'L]
    have hnm := congrArg (Algebra.norm (RatFunc ℂ)) hmul
    rw [map_mul, h1, h2] at hnm
    have hq'_rf0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) q' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hq'_ne
    exact eq_div_of_mul_eq hq'_rf0 hnm
  have hnorm_eq :
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p' / algebraMap (Polynomial ℂ) (RatFunc ℂ) q' =
        invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) /
          invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) := by
    rw [← hnorm_inf, norm_inv_eq_invRatFuncHom_norm, hnorm_fin, map_div₀]
  have hq'_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) q' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hq'_ne
  have hq_rf : invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective invRatFuncHom)).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hq_ne)
  rw [div_eq_div_iff hq'_rf hq_rf] at hnorm_eq
  have hpoly_eq :
      Polynomial.X ^ p.natDegree * q.reverse * p' = Polynomial.X ^ q.natDegree * p.reverse * q' := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← X_pow_mul_invRatFuncHom_eq_reverse q, ← X_pow_mul_invRatFuncHom_eq_reverse p]
    linear_combination (RatFunc.X : RatFunc ℂ) ^ p.natDegree * (RatFunc.X : RatFunc ℂ) ^ q.natDegree * hnorm_eq
  have hrev_p_ne : p.reverse ≠ 0 := by
    intro h0
    have := Polynomial.coeff_zero_reverse (f := p)
    rw [h0, Polynomial.coeff_zero] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne this.symm
  have hrev_q_ne : q.reverse ≠ 0 := by
    intro h0
    have := Polynomial.coeff_zero_reverse (f := q)
    rw [h0, Polynomial.coeff_zero] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne this.symm
  have hlhs_ne : Polynomial.X ^ p.natDegree * q.reverse * p' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrev_q_ne) hp'_ne
  have hrhs_ne : Polynomial.X ^ q.natDegree * p.reverse * q' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrev_p_ne) hq'_ne
  have hmult := congrArg (fun r => r.rootMultiplicity 0) hpoly_eq
  rw [Polynomial.rootMultiplicity_mul hlhs_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrev_q_ne),
    Polynomial.rootMultiplicity_mul hrhs_ne,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrev_p_ne),
    reverse_rootMultiplicity_zero hq_ne, reverse_rootMultiplicity_zero hp_ne,
    add_zero, add_zero] at hmult
  have hXpow : ∀ n : ℕ, (Polynomial.X ^ n : Polynomial ℂ).rootMultiplicity 0 = n := fun n => by
    have h1 : (Polynomial.X : Polynomial ℂ) ^ n = (Polynomial.X - Polynomial.C 0) ^ n := by simp
    rw [h1, Polynomial.rootMultiplicity_X_sub_C_pow]
  rw [hXpow, hXpow] at hmult
  have hsupp_all : (Function.support (fun p : ProjPlace Γ => placeOrder Γ p f)).Finite := by
    have hsub : Function.support (fun p : ProjPlace Γ => placeOrder Γ p f) ⊆
        (Sum.inl '' Function.support (fun v => placeOrder Γ (Sum.inl v) f)) ∪
        (Sum.inr '' Function.support (fun w => placeOrder Γ (Sum.inr w) f)) := by
      intro p hp
      cases p with
      | inl v => exact Or.inl ⟨v, hp, rfl⟩
      | inr w => exact Or.inr ⟨w, hp, rfl⟩
    exact ((hsupp_fin.image Sum.inl).union (hsupp_inf.image Sum.inr)).subset hsub
  have hsum_zero : (∑ᶠ p : ProjPlace Γ, placeOrder Γ p f) = 0 := by
    have hsplit : (∑ᶠ p : ProjPlace Γ, placeOrder Γ p f) =
        (∑ᶠ v : HeightOneSpectrum (O_fin Γ), placeOrder Γ (Sum.inl v) f) +
        (∑ᶠ w : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v}, placeOrder Γ (Sum.inr w) f) := by
      change (∑ᶠ p : HeightOneSpectrum (O_fin Γ) ⊕ {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v},
          placeOrder Γ p f) = _
      rw [finsum_eq_sum_of_support_subset (s := hsupp_fin.toFinset.disjSum hsupp_inf.toFinset),
        finsum_eq_sum_of_support_subset (s := hsupp_fin.toFinset),
        finsum_eq_sum_of_support_subset (s := hsupp_inf.toFinset)]
      · exact Finset.sum_disjSum _ _ _
      · intro w hw; exact Finset.mem_coe.mpr (hsupp_inf.mem_toFinset.mpr hw)
      · intro v hv; exact Finset.mem_coe.mpr (hsupp_fin.mem_toFinset.mpr hv)
      · intro p hp
        cases p with
        | inl v => exact Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr (hsupp_fin.mem_toFinset.mpr hp))
        | inr w => exact Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr (hsupp_inf.mem_toFinset.mpr hp))
    rw [hsplit, hsum_fin, hsum_inf]
    omega
  have hsupp_zero : (Function.support (fun p : ProjPlace Γ => (zeroOrd Γ p f : ℤ))).Finite :=
    hsupp_all.subset fun p hp => by
      rw [Function.mem_support] at hp ⊢
      intro h0; apply hp; simp [zeroOrd, h0]
  have hsupp_pole : (Function.support (fun p : ProjPlace Γ => (poleOrd Γ p f : ℤ))).Finite :=
    hsupp_all.subset fun p hp => by
      rw [Function.mem_support] at hp ⊢
      intro h0; apply hp; simp [poleOrd, h0]
  have hzp_int : (∑ᶠ p : ProjPlace Γ, (zeroOrd Γ p f : ℤ)) =
      (∑ᶠ p : ProjPlace Γ, (poleOrd Γ p f : ℤ)) := by
    have hdiff : (∑ᶠ p : ProjPlace Γ, (zeroOrd Γ p f : ℤ)) -
        (∑ᶠ p : ProjPlace Γ, (poleOrd Γ p f : ℤ)) = 0 := by
      rw [← finsum_sub_distrib hsupp_zero hsupp_pole]
      simp_rw [zeroOrd_sub_poleOrd]
      exact hsum_zero
    omega
  have hzp_nat : (∑ᶠ p : ProjPlace Γ, zeroOrd Γ p f) = (∑ᶠ p : ProjPlace Γ, poleOrd Γ p f) := by
    have h1 : ((∑ᶠ p : ProjPlace Γ, zeroOrd Γ p f : ℕ) : ℤ) =
        ∑ᶠ p : ProjPlace Γ, (zeroOrd Γ p f : ℤ) := by
      rw [finsum_eq_sum_of_support_subset (s := hsupp_all.toFinset),
        finsum_eq_sum_of_support_subset (s := hsupp_all.toFinset)]
      · push_cast; rfl
      · intro p hp; exact hsupp_all.mem_toFinset.mpr (by
          rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [zeroOrd, h0])
      · intro p hp; exact hsupp_all.mem_toFinset.mpr (by
          rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [zeroOrd, h0])
    have h2 : ((∑ᶠ p : ProjPlace Γ, poleOrd Γ p f : ℕ) : ℤ) =
        ∑ᶠ p : ProjPlace Γ, (poleOrd Γ p f : ℤ) := by
      rw [finsum_eq_sum_of_support_subset (s := hsupp_all.toFinset),
        finsum_eq_sum_of_support_subset (s := hsupp_all.toFinset)]
      · push_cast; rfl
      · intro p hp; exact hsupp_all.mem_toFinset.mpr (by
          rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [poleOrd, h0])
      · intro p hp; exact hsupp_all.mem_toFinset.mpr (by
          rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [poleOrd, h0])
    exact_mod_cast h1.trans (hzp_int.trans h2.symm)
  exact ⟨hsupp_all, hsum_zero, hzp_nat⟩

/-! #### Concrete Weighted Polar Degree `curveWeightedDegree` and Zero–Pole Bound -/

/-- Local weighted polar order at a projective place `p : ProjPlace Γ`:
`max ((poleOrd p x / 2) / w₀, max_{i : Fin m} (poleOrd p X_i / w_i))`. -/
def localPolarWeight (w₀ : ℝ) (w : Fin m → ℝ) (p : ProjPlace Γ) : ℝ :=
  max (((poleOrd Γ p Γ.xCoord : ℝ) / 2) / w₀)
    (Finset.univ.fold max 0 fun i : Fin m => (poleOrd Γ p (Γ.XCoord i) : ℝ) / w i)

lemma localPolarWeight_nonneg {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ}
    (p : ProjPlace Γ) :
    0 ≤ localPolarWeight Γ w₀ w p := by
  unfold localPolarWeight
  refine le_trans ?_ (le_max_left _ _)
  positivity

lemma div_two_div_w0_le_localPolarWeight (w₀ : ℝ) (w : Fin m → ℝ) (p : ProjPlace Γ) :
    ((poleOrd Γ p Γ.xCoord : ℝ) / 2) / w₀ ≤ localPolarWeight Γ w₀ w p :=
  le_max_left _ _

lemma XCoord_div_w_le_localPolarWeight (w₀ : ℝ) (w : Fin m → ℝ) (p : ProjPlace Γ) (i : Fin m) :
    (poleOrd Γ p (Γ.XCoord i) : ℝ) / w i ≤ localPolarWeight Γ w₀ w p := by
  unfold localPolarWeight
  refine le_trans ?_ (le_max_right _ _)
  have hle : ∀ (s : Finset (Fin m)), i ∈ s →
      (poleOrd Γ p (Γ.XCoord i) : ℝ) / w i ≤ s.fold max 0 (fun j => (poleOrd Γ p (Γ.XCoord j) : ℝ) / w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h (Finset.notMem_empty _)
    | insert a s ha ih =>
      intro hi
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact (ih his).trans (le_max_right _ _)
  exact hle Finset.univ (Finset.mem_univ i)

lemma localPolarWeight_support_finite {w₀ : ℝ} (_hw₀ : 0 < w₀) {w : Fin m → ℝ} (_hw : ∀ i, 0 < w i) :
    (Function.support (localPolarWeight Γ w₀ w)).Finite := by
  have hx_fin : (Function.support (fun p : ProjPlace Γ => poleOrd Γ p Γ.xCoord)).Finite := by
    by_cases hx0 : Γ.xCoord = 0
    · simp [poleOrd, placeOrder, hx0]
    · exact (projPlace_sum_order_eq_zero Γ hx0).1.subset fun p hp => by
        rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [poleOrd, h0]
  have hX_fin : ∀ i : Fin m, (Function.support (fun p : ProjPlace Γ => poleOrd Γ p (Γ.XCoord i))).Finite := by
    intro i
    by_cases hXi : Γ.XCoord i = 0
    · simp [poleOrd, placeOrder, hXi]
    · exact (projPlace_sum_order_eq_zero Γ hXi).1.subset fun p hp => by
        rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [poleOrd, h0]
  have hunion : (Function.support (fun p : ProjPlace Γ => poleOrd Γ p Γ.xCoord) ∪
      ⋃ i : Fin m, Function.support (fun p : ProjPlace Γ => poleOrd Γ p (Γ.XCoord i))).Finite :=
    hx_fin.union (Set.finite_iUnion hX_fin)
  refine hunion.subset fun p hp => ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hnot
  apply hp
  unfold localPolarWeight
  rw [hnot.1, Nat.cast_zero, zero_div, zero_div]
  have hfold0 : (Finset.univ.fold max (0 : ℝ) fun i : Fin m => (poleOrd Γ p (Γ.XCoord i) : ℝ) / w i) = 0 := by
    have : ∀ s : Finset (Fin m), (s.fold max (0 : ℝ) fun i : Fin m => (poleOrd Γ p (Γ.XCoord i) : ℝ) / w i) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha, hnot.2 a, Nat.cast_zero, zero_div, ih, max_self]
    exact this Finset.univ
  rw [hfold0, max_self]

/-- **Concrete Weighted Polar Degree `curveWeightedDegree Γ w₀ w`** of `Γ`:
`d_W(Γ) = ∑_{p : ProjPlace Γ} max ((poleOrd p x / 2) / w₀, max_i (poleOrd p X_i / w_i))`. -/
def curveWeightedDegree (w₀ : ℝ) (w : Fin m → ℝ) : ℝ :=
  ∑ᶠ p : ProjPlace Γ, localPolarWeight Γ w₀ w p

lemma curveWeightedDegree_nonneg {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} :
    0 ≤ curveWeightedDegree Γ w₀ w :=
  finsum_nonneg fun p => localPolarWeight_nonneg Γ hw₀ p

/-- Helper: `Finset.sum` lower bound on `LaurentSeries.orderTop`. -/
lemma le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ) (M : WithTop ℤ)
    (hf : ∀ i ∈ s, M ≤ (f i).orderTop) :
    M ≤ (∑ i ∈ s, f i).orderTop := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (HahnSeries.min_orderTop_le_orderTop_add)

/-- Helper: `orderTop` of `algebraMap ℂ (LaurentSeries ℂ) c` is `≥ 0`. -/
lemma orderTop_algebraMap_C_nonneg (c : ℂ) :
    (0 : WithTop ℤ) ≤ (algebraMap ℂ (LaurentSeries ℂ) c).orderTop := by
  by_cases hc : c = 0
  · simp [hc]
  · have h : algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.single 0 c := by
      change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.single 0 c
      rw [HahnSeries.ofPowerSeries_C]; rfl
    rw [h, HahnSeries.orderTop_single hc]; exact le_rfl

/-- Local pole-order bound for a Weierstrass coordinate ring element `u ∈ WeierstrassCoordRing ℂ A B`:
`poleOrd p (weierstrassToFuncField u) ≤ (polarWeight u : ℝ) * (poleOrd p x / 2)`. -/
lemma poleOrd_weierstrassToFuncField_le (p : ProjPlace Γ) (u : WeierstrassCoordRing ℂ A B) :
    (poleOrd Γ p (Γ.weierstrassToFuncField u) : ℝ) ≤
      (WeierstrassCoordRing.polarWeight u : ℝ) * ((poleOrd Γ p Γ.xCoord : ℝ) / 2) := by
  set xL : LaurentSeries ℂ := projEmbed Γ p Γ.xCoord
  set yL : LaurentSeries ℂ := projEmbed Γ p Γ.yCoord
  have hE : yL ^ 2 = xL ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * xL +
      algebraMap ℂ (LaurentSeries ℂ) B := by
    have h := congrArg (projEmbed Γ p) Γ.weierstrass_rel
    simpa only [xL, yL, map_add, map_mul, map_pow, AlgHom.commutes] using h
  have hpow_x : ∀ k : ℕ,
      (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ k = ⟨Polynomial.X ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => apply WeierstrassCoordRing.ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
  have hpoly_ord : ∀ r : Polynomial ℂ,
      ((-((r.natDegree * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ p (Γ.weierstrassToFuncField ⟨r, 0⟩)).orderTop := by
    intro r
    have hr_decomp : (⟨r, 0⟩ : WeierstrassCoordRing ℂ A B) =
        ∑ i ∈ Finset.range (r.natDegree + 1),
          WeierstrassCoordRing.ofBase A B (r.coeff i) * (WeierstrassCoordRing.xGen A B) ^ i := by
      apply WeierstrassCoordRing.ext
      · have hp_sum : ∀ (s : Finset ℕ) (f : ℕ → WeierstrassCoordRing ℂ A B),
            (∑ i ∈ s, f i).p = ∑ i ∈ s, (f i).p := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_p, ih]
        rw [hp_sum]
        change r = ∑ i ∈ Finset.range (r.natDegree + 1),
          (WeierstrassCoordRing.ofBase A B (r.coeff i) * (WeierstrassCoordRing.xGen A B) ^ i).p
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpow_x i]
        change Polynomial.C (r.coeff i) * Polynomial.X ^ i =
          Polynomial.C (r.coeff i) * Polynomial.X ^ i + weierstrassCubic A B * (0 : Polynomial ℂ) * (0 : Polynomial ℂ)
        ring
      · have hq_sum : ∀ (s : Finset ℕ) (f : ℕ → WeierstrassCoordRing ℂ A B),
            (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_q, ih]
        rw [hq_sum]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hpow_x i]
        change Polynomial.C (r.coeff i) * (0 : Polynomial ℂ) + (0 : Polynomial ℂ) * Polynomial.X ^ i = 0
        ring
    rw [hr_decomp, map_sum, map_sum]
    refine le_orderTop_sum _ _ _ fun i hi => ?_
    have hi_le : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_pow, map_mul, map_pow]
    have hof : projEmbed Γ p (Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B (r.coeff i))) =
        algebraMap ℂ (LaurentSeries ℂ) (r.coeff i) := by
      have h1 : Γ.weierstrassToFuncField (WeierstrassCoordRing.ofBase A B (r.coeff i)) =
          algebraMap ℂ Γ.FuncField (r.coeff i) := Γ.weierstrassToFuncField.commutes (r.coeff i)
      rw [h1, AlgHom.commutes]
    rw [hof, SmoothCurveModel.orderTop_mul_eq, SmoothCurveModel.orderTop_pow_eq]
    have hc0 : (0 : WithTop ℤ) ≤ (algebraMap ℂ (LaurentSeries ℂ) (r.coeff i)).orderTop :=
      orderTop_algebraMap_C_nonneg (r.coeff i)
    have hx_le : ((-(poleOrd Γ p Γ.xCoord : ℤ) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ p (Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B))).orderTop :=
      neg_poleOrd_le_orderTop Γ p Γ.xCoord
    have hpow_le : ((-((i * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        i • (projEmbed Γ p (Γ.weierstrassToFuncField (WeierstrassCoordRing.xGen A B))).orderTop := by
      have hns : ((-((i * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
          i • ((-(poleOrd Γ p Γ.xCoord : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul]
        congr 1; simp
      rw [hns]
      exact nsmul_le_nsmul_right hx_le i
    have hmono : ((-((r.natDegree * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        ((-((i * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_le_coe]
      have : i * poleOrd Γ p Γ.xCoord ≤ r.natDegree * poleOrd Γ p Γ.xCoord :=
        Nat.mul_le_mul_right _ hi_le
      omega
    calc ((-((r.natDegree * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ)
        ≤ (0 : WithTop ℤ) + ((-((i * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
          rw [zero_add]; exact hmono
      _ ≤ _ := add_le_add hc0 hpow_le
  have hu_eq : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A B := by
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
  rcases le_or_gt (0 : WithTop ℤ) xL.orderTop with hx_fin | hx_inf
  · have hy_fin : (0 : WithTop ℤ) ≤ yL.orderTop := SmoothCurveModel.orderTop_y_nonneg_of_x_nonneg hE hx_fin
    have hpx0 : poleOrd Γ p Γ.xCoord = 0 := poleOrd_eq_zero_of_orderTop_nonneg Γ p hx_fin
    have hord_u : (0 : WithTop ℤ) ≤ (projEmbed Γ p (Γ.weierstrassToFuncField u)).orderTop := by
      rw [hu_eq, map_add, map_mul, map_add, map_mul]
      refine le_trans (le_min ?_ ?_) (HahnSeries.min_orderTop_le_orderTop_add)
      · have h1 := hpoly_ord u.p
        rw [hpx0, mul_zero, Nat.cast_zero, neg_zero] at h1
        exact h1
      · rw [SmoothCurveModel.orderTop_mul_eq]
        have h1 := hpoly_ord u.q
        rw [hpx0, mul_zero, Nat.cast_zero, neg_zero] at h1
        exact le_trans (by simp) (add_le_add h1 hy_fin)
    rw [poleOrd_eq_zero_of_orderTop_nonneg Γ p hord_u, hpx0]
    simp
  · have hinf := SmoothCurveModel.omegaE_no_infinite_poles hE hx_inf
    have hx_ne : Γ.xCoord ≠ 0 := by
      intro hx0
      have : xL = 0 := by simp [xL, hx0]
      rw [this, HahnSeries.orderTop_zero] at hx_inf
      exact not_lt_of_ge le_top hx_inf
    have hy_ne : Γ.yCoord ≠ 0 := by
      intro hy0
      have h2y := hinf.1
      have : yL = 0 := by simp [yL, hy0]
      rw [this, HahnSeries.orderTop_zero] at h2y
      rw [projEmbed_orderTop_eq_placeOrder Γ p hx_ne] at h2y
      have h2top : (2 : ℕ) • (⊤ : WithTop ℤ) = ⊤ := by rw [two_nsmul]; rfl
      rw [h2top, ← WithTop.coe_nsmul] at h2y
      exact WithTop.top_ne_coe h2y
    have h2y3x : 2 * placeOrder Γ p Γ.yCoord = 3 * placeOrder Γ p Γ.xCoord := by
      have h2y := hinf.1
      change (2 : ℕ) • (projEmbed Γ p Γ.yCoord).orderTop =
        (3 : ℕ) • (projEmbed Γ p Γ.xCoord).orderTop at h2y
      rw [projEmbed_orderTop_eq_placeOrder Γ p hy_ne, projEmbed_orderTop_eq_placeOrder Γ p hx_ne,
        ← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at h2y
      have h := WithTop.coe_injective h2y
      simpa using h
    have hx_neg : placeOrder Γ p Γ.xCoord < 0 := by
      change (projEmbed Γ p Γ.xCoord).orderTop < (0 : WithTop ℤ) at hx_inf
      rw [projEmbed_orderTop_eq_placeOrder Γ p hx_ne] at hx_inf
      exact WithTop.coe_lt_coe.mp hx_inf
    have hy_neg : placeOrder Γ p Γ.yCoord < 0 := by omega
    have h2py3px : 2 * poleOrd Γ p Γ.yCoord = 3 * poleOrd Γ p Γ.xCoord := by
      unfold poleOrd; omega
    set e : ℕ := poleOrd Γ p Γ.xCoord / 2
    have hpx_eq : poleOrd Γ p Γ.xCoord = 2 * e := by omega
    have hpy_eq : poleOrd Γ p Γ.yCoord = 3 * e := by omega
    have hord_u : ((-((WeierstrassCoordRing.polarWeight u * e : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ p (Γ.weierstrassToFuncField u)).orderTop := by
      conv_rhs => rw [hu_eq]
      rw [map_add, map_mul, map_add, map_mul]
      refine le_trans (le_min ?_ ?_) (HahnSeries.min_orderTop_le_orderTop_add)
      · refine le_trans ?_ (hpoly_ord u.p)
        rw [WithTop.coe_le_coe, hpx_eq]
        have hp_le : 2 * u.p.natDegree ≤ WeierstrassCoordRing.polarWeight u := le_max_left _ _
        have : u.p.natDegree * (2 * e) ≤ WeierstrassCoordRing.polarWeight u * e := by
          calc u.p.natDegree * (2 * e) = (2 * u.p.natDegree) * e := by ring
            _ ≤ WeierstrassCoordRing.polarWeight u * e := Nat.mul_le_mul_right e hp_le
        omega
      · by_cases hq0 : u.q = 0
        · have h0 : (⟨u.q, 0⟩ : WeierstrassCoordRing ℂ A B) = 0 := by
            apply WeierstrassCoordRing.ext <;> simp [hq0]
          rw [h0, map_zero, map_zero, zero_mul, HahnSeries.orderTop_zero]
          exact le_top
        · rw [SmoothCurveModel.orderTop_mul_eq]
          have hq1 := hpoly_ord u.q
          have hy1 : ((-(poleOrd Γ p Γ.yCoord : ℤ) : ℤ) : WithTop ℤ) ≤
              (projEmbed Γ p (Γ.weierstrassToFuncField (WeierstrassCoordRing.yGen A B))).orderTop :=
            neg_poleOrd_le_orderTop Γ p Γ.yCoord
          have hq_le : 2 * u.q.natDegree + 3 ≤ WeierstrassCoordRing.polarWeight u := by
            have := le_max_right (2 * u.p.natDegree)
              (if u.q = 0 then 0 else 2 * u.q.natDegree + 3)
            simp [WeierstrassCoordRing.polarWeight, hq0]
          have hsum_le : ((-((WeierstrassCoordRing.polarWeight u * e : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
              ((-((u.q.natDegree * poleOrd Γ p Γ.xCoord : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
                ((-(poleOrd Γ p Γ.yCoord : ℤ) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, WithTop.coe_le_coe, hpx_eq, hpy_eq]
            have : u.q.natDegree * (2 * e) + 3 * e ≤ WeierstrassCoordRing.polarWeight u * e := by
              calc u.q.natDegree * (2 * e) + 3 * e = (2 * u.q.natDegree + 3) * e := by ring
                _ ≤ WeierstrassCoordRing.polarWeight u * e := Nat.mul_le_mul_right e hq_le
            omega
          exact hsum_le.trans (add_le_add hq1 hy1)
    have hle_nat : poleOrd Γ p (Γ.weierstrassToFuncField u) ≤ WeierstrassCoordRing.polarWeight u * e :=
      poleOrd_le_of_neg_le_orderTop Γ p hord_u
    have hle_real : (poleOrd Γ p (Γ.weierstrassToFuncField u) : ℝ) ≤
        (WeierstrassCoordRing.polarWeight u : ℝ) * (e : ℝ) := by
      exact_mod_cast hle_nat
    have he_real : (e : ℝ) = (poleOrd Γ p Γ.xCoord : ℝ) / 2 := by
      rw [hpx_eq]; push_cast; ring
    rwa [he_real] at hle_real

/-- Local pole-order bound for any polar section `f ∈ S_W(M_pole)` at any place `p : ProjPlace Γ`:
`(poleOrd Γ p (Γ.toFuncField f) : ℝ) ≤ M_pole * localPolarWeight Γ w₀ w p`. -/
lemma poleOrd_toFuncField_le_of_inPolarSectionSpace
    {w₀ M_pole : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hM : 0 ≤ M_pole)
    {f : EllipticAffineRing ℂ A B m} (hf : InPolarSectionSpace w₀ w M_pole f)
    (p : ProjPlace Γ) :
    (poleOrd Γ p (Γ.toFuncField f) : ℝ) ≤ M_pole * localPolarWeight Γ w₀ w p := by
  by_cases hf0 : Γ.toFuncField f = 0
  · rw [hf0]; simp [poleOrd, placeOrder]
    exact mul_nonneg hM (localPolarWeight_nonneg Γ hw₀ p)
  -- Expand `f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)`.
  have hexp : projEmbed Γ p (Γ.toFuncField f) =
      ∑ d ∈ f.support,
        projEmbed Γ p (Γ.weierstrassToFuncField (f.coeff d)) *
          ∏ i : Fin m, (projEmbed Γ p (Γ.XCoord i)) ^ (d i) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, Γ.toFuncField_C]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow]; rfl
  -- Bound the pole order of each monomial `d ∈ f.support`.
  let N_max : ℕ := f.support.sup fun d =>
    poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) +
      ∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i)
  have hord_f : ((-(N_max : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ p (Γ.toFuncField f)).orderTop := by
    rw [hexp]
    refine le_orderTop_sum _ _ _ fun d hd => ?_
    rw [SmoothCurveModel.orderTop_mul_eq]
    have hcoeff_ord : ((-(poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) : ℤ) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ p (Γ.weierstrassToFuncField (f.coeff d))).orderTop :=
      neg_poleOrd_le_orderTop Γ p _
    have hprod_ord : ∀ s : Finset (Fin m),
        ((-((∑ i ∈ s, d i * poleOrd Γ p (Γ.XCoord i) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          (∏ i ∈ s, (projEmbed Γ p (Γ.XCoord i)) ^ (d i)).orderTop := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, SmoothCurveModel.orderTop_mul_eq,
          SmoothCurveModel.orderTop_pow_eq]
        have ha_ord : ((-((d a * poleOrd Γ p (Γ.XCoord a) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
            (d a) • (projEmbed Γ p (Γ.XCoord a)).orderTop := by
          have hns : ((-((d a * poleOrd Γ p (Γ.XCoord a) : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
              (d a) • ((-(poleOrd Γ p (Γ.XCoord a) : ℤ) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_nsmul]; congr 1; simp
          rw [hns]
          exact nsmul_le_nsmul_right (neg_poleOrd_le_orderTop Γ p _) (d a)
        have hsplit :
            ((-(((d a * poleOrd Γ p (Γ.XCoord a) + ∑ i ∈ s, d i * poleOrd Γ p (Γ.XCoord i) : ℕ) : ℤ)) : ℤ) : WithTop ℤ) =
              ((-((d a * poleOrd Γ p (Γ.XCoord a) : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
                ((-((∑ i ∈ s, d i * poleOrd Γ p (Γ.XCoord i) : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; congr 1; push_cast; ring
        rw [hsplit]
        exact add_le_add ha_ord ih
    have hd_le : poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) +
        ∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i) ≤ N_max :=
      Finset.le_sup (f := fun d => poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) +
        ∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i)) hd
    have hsplit : ((-(N_max : ℤ) : ℤ) : WithTop ℤ) ≤
        ((-(poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) : ℤ) : ℤ) : WithTop ℤ) +
          ((-((∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i) : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    exact hsplit.trans (add_le_add hcoeff_ord (hprod_ord Finset.univ))
  have hle_Nmax : (poleOrd Γ p (Γ.toFuncField f) : ℝ) ≤ (N_max : ℝ) := by
    exact_mod_cast poleOrd_le_of_neg_le_orderTop Γ p hord_f
  refine hle_Nmax.trans ?_
  have hNmax_le : ∀ d ∈ f.support,
      ((poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) +
        ∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i) : ℕ) : ℝ) ≤
        M_pole * localPolarWeight Γ w₀ w p := by
    intro d hd
    have hcd : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hwt := hf d hcd
    have h1 := poleOrd_weierstrassToFuncField_le Γ p (f.coeff d)
    have h1' : (poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) : ℝ) ≤
        (w₀ * (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ)) * localPolarWeight Γ w₀ w p := by
      have hlp := div_two_div_w0_le_localPolarWeight Γ w₀ w p
      have hmul : (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) *
          (((poleOrd Γ p Γ.xCoord : ℝ) / 2) / w₀) ≤
          (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) * localPolarWeight Γ w₀ w p :=
        mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg _)
      have hscaled := mul_le_mul_of_nonneg_left hmul hw₀.le
      have heq : w₀ * ((WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) *
          (((poleOrd Γ p Γ.xCoord : ℝ) / 2) / w₀)) =
          (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) * ((poleOrd Γ p Γ.xCoord : ℝ) / 2) := by
        field_simp [hw₀.ne']
      rw [heq] at hscaled
      exact h1.trans (by linarith)
    have h2 : ∑ i : Fin m, (d i : ℝ) * (poleOrd Γ p (Γ.XCoord i) : ℝ) ≤
        (∑ i : Fin m, w i * (d i : ℝ)) * localPolarWeight Γ w₀ w p := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hlp := XCoord_div_w_le_localPolarWeight Γ w₀ w p i
      have hmul : (w i * (d i : ℝ)) * ((poleOrd Γ p (Γ.XCoord i) : ℝ) / w i) ≤
          (w i * (d i : ℝ)) * localPolarWeight Γ w₀ w p :=
        mul_le_mul_of_nonneg_left hlp (mul_nonneg (hw i).le (Nat.cast_nonneg _))
      have heq : (w i * (d i : ℝ)) * ((poleOrd Γ p (Γ.XCoord i) : ℝ) / w i) =
          (d i : ℝ) * (poleOrd Γ p (Γ.XCoord i) : ℝ) := by
        field_simp [(hw i).ne']
      rwa [heq] at hmul
    push_cast
    calc (poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) : ℝ) +
            ∑ i : Fin m, (d i : ℝ) * (poleOrd Γ p (Γ.XCoord i) : ℝ)
        ≤ (w₀ * (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ)) * localPolarWeight Γ w₀ w p +
            (∑ i : Fin m, w i * (d i : ℝ)) * localPolarWeight Γ w₀ w p := add_le_add h1' h2
      _ = (w₀ * (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) +
            ∑ i : Fin m, w i * (d i : ℝ)) * localPolarWeight Γ w₀ w p := by ring
      _ ≤ M_pole * localPolarWeight Γ w₀ w p :=
          mul_le_mul_of_nonneg_right hwt (localPolarWeight_nonneg Γ hw₀ p)
  by_cases hne : f.support.Nonempty
  · obtain ⟨d₀, hd₀, hsup⟩ := Finset.exists_mem_eq_sup f.support hne
      (fun d => poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d)) +
        ∑ i : Fin m, d i * poleOrd Γ p (Γ.XCoord i))
    have hN : N_max = poleOrd Γ p (Γ.weierstrassToFuncField (f.coeff d₀)) +
        ∑ i : Fin m, d₀ i * poleOrd Γ p (Γ.XCoord i) := hsup
    rw [hN]
    exact hNmax_le d₀ hd₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hN0 : N_max = 0 := by simp [N_max, hne]
    rw [hN0, Nat.cast_zero]
    exact mul_nonneg hM (localPolarWeight_nonneg Γ hw₀ p)

/-- **Concrete Zero–Pole Bound on `ProjPlace Γ` (`concrete_curve_zero_pole_ineq`)**:
If `f ∈ S_W(M_pole)` (`InPolarSectionSpace w₀ w M_pole f`, `0 ≤ M_pole`) is nonzero on `Γ`
(`f ∉ Γ.p`) and vanishes to total order `≥ M_zero` across `K` distinct projective places
`Q : Fin K → ProjPlace Γ`, then `M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w`. -/
theorem concrete_curve_zero_pole_ineq
    {K : ℕ} {w₀ M_pole M_zero : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hM_pole : 0 ≤ M_pole)
    (Q : Fin K → ProjPlace Γ) (hQ : Function.Injective Q)
    {f : EllipticAffineRing ℂ A B m}
    (hf_pol : InPolarSectionSpace w₀ w M_pole f)
    (hf_nz : f ∉ Γ.p)
    (hzero : M_zero ≤ ∑ lam : Fin K, (zeroOrd Γ (Q lam) (Γ.toFuncField f) : ℝ)) :
    M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w := by
  have hfL_ne : Γ.toFuncField f ≠ 0 := by
    intro h0
    apply hf_nz
    have hmk : Ideal.Quotient.mk Γ.p f = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p f) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  obtain ⟨hsupp_ord, _, hzp⟩ := projPlace_sum_order_eq_zero Γ hfL_ne
  have hsupp_zero : (Function.support (fun p : ProjPlace Γ => zeroOrd Γ p (Γ.toFuncField f))).Finite :=
    hsupp_ord.subset fun p hp => by
      rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [zeroOrd, h0]
  have hsupp_pole : (Function.support (fun p : ProjPlace Γ => poleOrd Γ p (Γ.toFuncField f))).Finite :=
    hsupp_ord.subset fun p hp => by
      rw [Function.mem_support] at hp ⊢; intro h0; apply hp; simp [poleOrd, h0]
  have hsupp_lp : (Function.support (localPolarWeight Γ w₀ w)).Finite :=
    localPolarWeight_support_finite Γ hw₀ hw
  let S : Finset (ProjPlace Γ) :=
    (Finset.univ.image Q) ∪ hsupp_zero.toFinset ∪ hsupp_pole.toFinset ∪ hsupp_lp.toFinset
  have hQ_sum_le :
      (∑ lam : Fin K, (zeroOrd Γ (Q lam) (Γ.toFuncField f) : ℝ)) ≤
        ((∑ᶠ p : ProjPlace Γ, zeroOrd Γ p (Γ.toFuncField f) : ℕ) : ℝ) := by
    have h1 : ∑ lam : Fin K, zeroOrd Γ (Q lam) (Γ.toFuncField f) =
        ∑ p ∈ Finset.univ.image Q, zeroOrd Γ p (Γ.toFuncField f) := by
      rw [Finset.sum_image (fun a _ b _ hab => hQ hab)]
    have h2 : ∑ p ∈ Finset.univ.image Q, zeroOrd Γ p (Γ.toFuncField f) ≤
        ∑ p ∈ S, zeroOrd Γ p (Γ.toFuncField f) :=
      Finset.sum_le_sum_of_subset (by intro p hp; simp [S, hp])
    have h3 : (∑ᶠ p : ProjPlace Γ, zeroOrd Γ p (Γ.toFuncField f)) =
        ∑ p ∈ S, zeroOrd Γ p (Γ.toFuncField f) :=
      finsum_eq_sum_of_support_subset _ fun p hp =>
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (hsupp_zero.mem_toFinset.mpr hp))))
    rw [h3]
    exact_mod_cast h1.le.trans h2
  have hpole_sum_le :
      ((∑ᶠ p : ProjPlace Γ, poleOrd Γ p (Γ.toFuncField f) : ℕ) : ℝ) ≤
        M_pole * curveWeightedDegree Γ w₀ w := by
    have h1 : (∑ᶠ p : ProjPlace Γ, poleOrd Γ p (Γ.toFuncField f)) =
        ∑ p ∈ S, poleOrd Γ p (Γ.toFuncField f) :=
      finsum_eq_sum_of_support_subset _ fun p hp =>
        Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_right _ (hsupp_pole.mem_toFinset.mpr hp)))
    have h2 : curveWeightedDegree Γ w₀ w = ∑ p ∈ S, localPolarWeight Γ w₀ w p :=
      finsum_eq_sum_of_support_subset _ fun p hp =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_lp.mem_toFinset.mpr hp))
    rw [h1, h2, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      poleOrd_toFuncField_le_of_inPolarSectionSpace Γ hw₀ hw hM_pole hf_pol p
  calc M_zero
      ≤ ∑ lam : Fin K, (zeroOrd Γ (Q lam) (Γ.toFuncField f) : ℝ) := hzero
    _ ≤ ((∑ᶠ p : ProjPlace Γ, zeroOrd Γ p (Γ.toFuncField f) : ℕ) : ℝ) := hQ_sum_le
    _ = ((∑ᶠ p : ProjPlace Γ, poleOrd Γ p (Γ.toFuncField f) : ℕ) : ℝ) := by rw [hzp]
    _ ≤ M_pole * curveWeightedDegree Γ w₀ w := hpole_sum_le

end ProjPlaceProductFormula

end ConcreteZeroPoleBound

/-! ### Part 3: Unconditional Concrete Proposition 4.5 (`unconditional_concrete_curve_inequality`) -/

section UnconditionalProposition45

/-- **Unconditional Concrete Proposition 4.5 (`unconditional_concrete_curve_inequality`)**:
For ANY concrete irreducible affine curve `Γ : ConcreteCurveModel A B m` (`4 A³ + 27 B² ≠ 0`),
combines:
1. `exists_nonzero_auxiliary_section` (at a scale `N` large enough for `(m + 2) * max_a v_a ≤ τ * N`),
2. `concrete_curve_zero_pole_ineq` (discharging both Step 2 and Step 4 zero–pole bounds with
   `d_W := curveWeightedDegree Γ w₀ w`),
3. `concrete_prime_chain_persistence` (constructing the concrete descending prime chain
   `Z_0 ⊆ Z_1 ⊆ ... ⊆ Z_{m+2} ⊆ Γ.p` in `EllipticAffineRing ℂ A B m` and extracting a
   persistent prime `Z_r = Z_{r+1}` via pigeonhole on Krull height `1 ≤ height ≤ m`),
4. `Γ.concrete_conormal_rref_dichotomy`, `NormalBasis.normalBasis_dichotomy`, and
   `ConcreteCurveZeroPole.concrete_omegaE_unconditionally_not_exact` (eliminating ALL abstract
   place/embedding/holomorphicity hypotheses),
to prove `(1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w`. -/
theorem unconditional_concrete_curve_inequality
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    -- Concrete distinct projective centres `Q_1, ..., Q_K : ProjPlace Γ`.
    (Q : Fin K → ProjPlace Γ) (hQ : Function.Injective Q)
    -- Concrete jet evaluation map and vanishing-order lower bound on `Q`.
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
          ∑ lam : Fin K, (zeroOrd Γ (Q lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ))
    -- Concrete transverse Bézout comparison on any persistent minimal prime `Z` of `derivChain`.
    (hpersist_bezout : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (m + 2)) (Z : Ideal (EllipticAffineRing ℂ A B m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A B m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M piv →
            Submodule.span Γ.FuncField (Set.range M) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b))
    -- Concrete single-fiber coordinate vanishing order on `Q`.
    (hcoord_order : 0 < H_sum →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / θ) * H_sum ≤
          ∑ lam : Fin K,
            (zeroOrd Γ (Q lam)
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c))) : ℝ)) :
    (1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w := by
  by_contra hlt
  push Not at hlt
  have hd_nn : 0 ≤ curveWeightedDegree Γ w₀ w := curveWeightedDegree_nonneg Γ hw₀
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith
    nlinarith
  -- Step 1: pick scale `N` large enough for both `exists_nonzero_auxiliary_section` and
  -- `(m + 2) * max_a v_a ≤ τ * N`.
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hvFull : ∀ a : Fin (m + 1), 0 < vFull a :=
    Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)
  let τ : ℝ := σ / (1 + (1 + σ) * (w₀ / v₀))
  have hτ_pos : 0 < τ := by
    have : 0 < 1 + (1 + σ) * (w₀ / v₀) := by positivity
    exact div_pos hσ this
  let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty vFull
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A B hm hK hw₀ hv₀ hθ0 hθ1 hσ hw hvol
  let N : ℝ := max N₀ ((((m + 2 : ℕ) : ℝ) * v_max) / τ + 1)
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN_ge_N₀
  have hN_large : ((m + 2 : ℕ) : ℝ) * v_max ≤ τ * N := by
    have h1 : (((m + 2 : ℕ) : ℝ) * v_max) / τ ≤ N := by
      have := le_max_right N₀ ((((m + 2 : ℕ) : ℝ) * v_max) / τ + 1)
      linarith
    have := (div_le_iff₀ hτ_pos).mp h1
    linarith
  obtain ⟨_, hex⟩ := hstep1 N hN_ge_N₀
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex (ev N)
  -- Step 2: every derivative `D^γ F_N` with `jetCost vFull γ ≤ τ * N` lies in `Γ.p`
  -- (using `concrete_curve_zero_pole_ineq`!).
  have hderiv_van : ∀ γ : Fin (m + 1) → ℕ,
      jetCost vFull γ ≤ τ * N → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    have hzp : ∀ M_pole M_zero : ℝ,
        InPolarSectionSpace w₀ w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - τ) * N * H_sum →
        M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w := by
      intro M_pole M_zero hpol hnz hM0
      have hM_pole_nn : 0 ≤ M_pole := by
        have hnz0 : frameIter γ F_N.1 ≠ 0 := fun h0 => hnz (h0 ▸ Γ.p.zero_mem)
        obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hnz0
        have hcd := hpol d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight ((frameIter γ F_N.1).coeff d) : ℝ) :=
          mul_nonneg hw₀.le (Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin m, w i * (d i : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
        linarith
      exact concrete_curve_zero_pole_ineq Γ hw₀ hw hM_pole_nn Q hQ hpol hnz
        (hM0 ▸ hvan_order N F_N hF_ev γ hγ hnz)
    exact (deriv_vanishes_on_curve hw₀ hσ hN_pos hH_pos hlt
      (fun i => (hw i).le) hv₀ (fun i => (div_pos (hw i) hθ0).le) F_N.2 γ hγ
      (fun f => f ∈ Γ.p) hzp).2.2
  -- In particular, all derivatives of total order `≤ m + 2` lie in `Γ.p`.
  have hvan_ord : ∀ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) ≤ m + 2 → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    apply hderiv_van γ
    have hcost : jetCost vFull γ ≤ ((∑ a : Fin (m + 1), γ a : ℕ) : ℝ) * v_max := by
      unfold jetCost
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      have hla : vFull a ≤ v_max := Finset.le_sup' vFull (Finset.mem_univ a)
      have hga : (0 : ℝ) ≤ (γ a : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hle : ((∑ a : Fin (m + 1), γ a : ℕ) : ℝ) * v_max ≤ ((m + 2 : ℕ) : ℝ) * v_max := by
      have hv_nn : 0 ≤ v_max := (hvFull 0).le.trans (Finset.le_sup' vFull (Finset.mem_univ 0))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hv_nn
    exact hcost.trans (hle.trans hN_large)
  -- Step 3: concrete prime chain persistence + pigeonhole + conormal RREF dichotomy +
  -- unconditional non-exactness of `ω_E_pullback`.
  obtain ⟨Z, hZ_min, hZ_mono, hZ_le, hZ_bounds, hZ_eq⟩ :=
    concrete_prime_chain_persistence Γ hw₀ F_N hF_ne hvan_ord
  let dimFn : (Ideal (EllipticAffineRing ℂ A B m))ᵒᵈ → ℕ :=
    fun J => if (OrderDual.ofDual J).height = ⊤ then 0 else (m + 1) - (OrderDual.ofDual J).height.toNat
  have hdim_mono : Monotone dimFn := by
    intro A₁ A₂ hle
    have hle' : OrderDual.ofDual A₂ ≤ OrderDual.ofDual A₁ := hle
    dsimp only [dimFn]
    by_cases htop : (OrderDual.ofDual A₁).height = ⊤
    · simp [htop]
    · have hmono_h : (OrderDual.ofDual A₂).height ≤ (OrderDual.ofDual A₁).height :=
        Ideal.height_mono hle'
      have htop2 : (OrderDual.ofDual A₂).height ≠ ⊤ := ne_top_of_le_ne_top htop hmono_h
      simp only [htop, htop2, ↓reduceIte]
      have hle_nat : (OrderDual.ofDual A₂).height.toNat ≤ (OrderDual.ofDual A₁).height.toNat := by
        have h1 : (((OrderDual.ofDual A₂).height.toNat : ℕ) : ℕ∞) ≤
            (((OrderDual.ofDual A₁).height.toNat : ℕ) : ℕ∞) := by
          rw [ENat.natCast_toNat htop2, ENat.natCast_toNat htop]
          exact hmono_h
        exact_mod_cast h1
      omega
  let Z_dual : Fin (m + 3) → (Ideal (EllipticAffineRing ℂ A B m))ᵒᵈ :=
    fun r => OrderDual.toDual (Z r)
  have hZ_desc : ∀ r : Fin (m + 2), Z_dual r.succ ≤ Z_dual r.castSucc := fun r => hZ_mono r
  have hZ_ne_top : ∀ r : Fin (m + 3), (Z r).height ≠ ⊤ := fun r => by
    have : (Z r).IsPrime := (hZ_min r).1.1
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZ_le r)).trans (curvePrime_height_le Γ))
  have hZ_dim_eq : ∀ r : Fin (m + 3), dimFn (Z_dual r) = (m + 1) - (Z r).height.toNat := fun r => by
    change (if (Z r).height = ⊤ then 0 else (m + 1) - (Z r).height.toNat) = _
    simp [hZ_ne_top r]
  have hZ_dim_bounds : ∀ r : Fin (m + 3), 1 ≤ dimFn (Z_dual r) ∧ dimFn (Z_dual r) ≤ m := by
    intro r
    have hb := hZ_bounds r
    rw [hZ_dim_eq r]
    omega
  obtain ⟨r, hr_dim_eq⟩ := exists_persistent_dimension Z_dual dimFn hdim_mono hZ_desc hZ_dim_bounds
  have hr_height_eq : (Z r.castSucc).height.toNat = (Z r.succ).height.toNat := by
    have hb1 := hZ_bounds r.castSucc
    have hb2 := hZ_bounds r.succ
    rw [hZ_dim_eq r.castSucc, hZ_dim_eq r.succ] at hr_dim_eq
    omega
  obtain ⟨_, hstep_r, n, g, hg_span, hg_mem⟩ := hZ_eq r hr_height_eq
  obtain ⟨hW_ne, htrans⟩ := hpersist_bezout N F_N hN_pos hF_ne hderiv_van r (Z r.castSucc)
    (hZ_min r.castSucc) (hZ_le r.castSucc) hstep_r n g hg_span
  have hx_const : IsConstOnCurve Γ := by
    rcases Γ.concrete_conormal_separated_dichotomy hsep g hg_mem hW_ne htrans with hc | hexact
    · exact hc
    · by_contra hnonconst
      exact concrete_omegaE_unconditionally_not_exact Γ hnonconst hexact
  -- Step 4: concrete single-fiber bound via `concrete_curve_zero_pole_ineq` + contradiction.
  have hzp_coord : ∀ l : Fin m,
      (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
      (∀ c : ℂ, InPolarSectionSpace w₀ w (w l)
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
          EllipticAffineRing ℂ A B m)) →
      (w l / θ) * H_sum ≤ w l * curveWeightedDegree Γ w₀ w := by
    intro l hnot hpol
    obtain ⟨c, hc⟩ := hcoord_order hH_pos l hnot
    exact concrete_curve_zero_pole_ineq Γ hw₀ hw (hw l).le Q hQ (hpol c) (hnot c) hc
  obtain ⟨l, _, hl_bound⟩ := Γ.concrete_single_fiber_bound hw₀.le hw hx_const hzp_coord
  have hgt : (1 + σ) * H_sum < curveWeightedDegree Γ w₀ w :=
    step4_single_fiber_contradiction (hw l) hθ0 hmargin hH_pos hl_bound
  linarith

/-- **Direct Bridge Wrapper (`unconditional_concrete_curve_inequality_via_bridge`)**:
Calls `ConcreteTheorem46Bridge.concrete_curve_inequality` directly, discharging `Place`, `embed`,
`expand`, `hcompat`, `hregular`, `hω_hol` via `ConcreteCurveZeroPole` and discharging `hzero_pole`
and `hzero_pole_coord` via `concrete_curve_zero_pole_ineq` with `d_W := curveWeightedDegree Γ w₀ w`. -/
theorem unconditional_concrete_curve_inequality_via_bridge
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    (Q : Fin K → ProjPlace Γ) (hQ : Function.Injective Q)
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
          ∑ lam : Fin K, (zeroOrd Γ (Q lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ))
    {Var : Type*} [Preorder Var] (dim : Var → ℕ) (hmono : Monotone dim)
    (hchain : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∃ (Z : Fin (m + 3) → Var),
        (∀ r : Fin (m + 2), Z r.succ ≤ Z r.castSucc) ∧
        (∀ r : Fin (m + 3), 1 ≤ dim (Z r) ∧ dim (Z r) ≤ m) ∧
        ∀ r : Fin (m + 2), dim (Z r.castSucc) = dim (Z r.succ) →
          ∃ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A B m),
            (∀ j : Fin n, g j ∈ Γ.p) ∧
            Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
            (∀ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
              (piv : Fin k → Fin (m + 1)),
              IsDescRREF M piv →
              Submodule.span Γ.FuncField (Set.range M) =
                Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
              ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M B_set →
                ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                  C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b))
    (hcoord_order : 0 < H_sum →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / θ) * H_sum ≤
          ∑ lam : Fin K,
            (zeroOrd Γ (Q lam)
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c))) : ℝ)) :
    (1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w :=
  concrete_curve_inequality hm hK Γ hw₀ hv₀ hθ0 hθ1 hσ (curveWeightedDegree_nonneg Γ hw₀) hw
    hvol hmargin hsep ev
    (fun N F_N hev γ hγ M_pole M_zero hpol hnz hM0 => by
      have hM_pole_nn : 0 ≤ M_pole := by
        have hnz0 : frameIter γ F_N.1 ≠ 0 := fun h0 => hnz (h0 ▸ Γ.p.zero_mem)
        obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hnz0
        have hcd := hpol d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight ((frameIter γ F_N.1).coeff d) : ℝ) :=
          mul_nonneg hw₀.le (Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin m, w i * (d i : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
        linarith
      exact concrete_curve_zero_pole_ineq Γ hw₀ hw hM_pole_nn Q hQ hpol hnz
        (hM0 ▸ hvan_order N F_N hev γ hγ hnz))
    (curveEmbed Γ) (curveExpand Γ) (curve_hcompat Γ) (curve_hregular Γ) (curve_hω_hol Γ)
    dim hmono hchain
    (fun hH l hnot hpol => by
      obtain ⟨c, hc⟩ := hcoord_order hH l hnot
      exact concrete_curve_zero_pole_ineq Γ hw₀ hw (hw l).le Q hQ (hpol c) (hnot c) hc)

end UnconditionalProposition45

end EllipticLog.ConcreteCurveChain
