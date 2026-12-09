import EllipticLog.SmoothCurveModel
import EllipticLog.FunctionFieldZeroPole
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteTheorem46Bridge
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.LaurentSeries

/-!
# Concrete Smooth Curve Places, Laurent-Series Embeddings, and Unconditional Non-Exactness of `ω_E`

This module constructs the concrete smooth projective places, local Laurent-series embeddings,
Kähler differential expansions, and everywhere-holomorphicity of `ω_E_pullback` for ANY concrete
irreducible affine curve `Γ : ConcreteCurveNormalization.ConcreteCurveModel A B m`
(`4 * A ^ 3 + 27 * B ^ 2 ≠ 0`), removing ALL abstract place/embedding/holomorphicity hypotheses
from `ConcreteTheorem46Bridge.concrete_omegaE_not_exact_of_nonconst`.

## Main results
1. **General Dedekind-Domain DVR → `LaurentSeries ℂ` Embedding**:
   For any Dedekind domain `O` integral over `Polynomial ℂ` with fraction field `L` and any
   height-one prime `v : IsDedekindDomain.HeightOneSpectrum O`:
   - `residueMapO v : O →ₐ[ℂ] ℂ` and `residueMapVal L v : (v.valuation L).valuationSubring →ₐ[ℂ] ℂ`
     (via `IsAlgClosed ℂ`);
   - `valSubringToPowerSeries L v : (v.valuation L).valuationSubring →ₐ[ℂ] PowerSeries ℂ`
     (recursive Taylor expansion in a uniformizer `π_v`, proved injective via Krull intersection);
   - `placeEmbed L v : L →ₐ[ℂ] LaurentSeries ℂ` with exact valuation criterion
     `placeEmbed_orderTop_nonneg_iff : (0 : WithTop ℤ) ≤ (placeEmbed L v f).orderTop ↔ v.valuation L f ≤ 1`;
   - `placeExpand L v : KaehlerDifferential ℂ L →ₗ[ℂ] LaurentSeries ℂ` via
     `Derivation.liftKaehlerDifferential`, satisfying `placeExpand_D` and `placeExpand_smul`.
2. **Concrete Smooth Places `CurvePlace Γ`**:
   - `O_fin Γ := integralClosure (Polynomial ℂ) Γ.FuncField` (over `ℂ[t]`);
   - `O_inf Γ := integralClosure (Polynomial ℂ) Γ.FuncField` (over `ℂ[t⁻¹]` via the involution
     `invRatFuncEquiv : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ` sending `X ↦ X⁻¹`);
   - `CurvePlace Γ := HeightOneSpectrum (O_fin Γ) ⊕ HeightOneSpectrum (O_inf Γ)`.
   - `curveEmbed Γ`, `curveExpand Γ`, `curve_hcompat Γ`, `curve_hsmul Γ`, and `curve_hregular Γ`
     (using `HeightOneSpectrum.mem_integers_of_valuation_le_one` and
     `FunctionFieldZeroPole.invPolySubalgebra_le_inftyValuation_integer`).
3. **Everywhere Holomorphicity of `ω_E_pullback` (`curve_hω_hol`)**:
   Combines `SmoothCurveModel.omegaE_no_finite_poles` (when `0 ≤ (curveEmbed Γ p Γ.xCoord).orderTop`)
   and `SmoothCurveModel.omegaE_no_infinite_poles` (when `(curveEmbed Γ p Γ.xCoord).orderTop < 0`).
4. **Unconditional Non-Exactness (`concrete_omegaE_unconditionally_not_exact`)**:
   For ANY `Γ : ConcreteCurveModel A B m` with `¬ IsConstOnCurve Γ`,
   `¬ ∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback`.
-/

noncomputable section

namespace EllipticLog.ConcreteCurveZeroPole

open Polynomial IsDedekindDomain
open EllipticLog
open EllipticLog.SmoothCurveModel
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteTheorem46Bridge
open scoped Classical

/-! ### Part 1: Residue Field `O ⧸ v.asIdeal ≃ ℂ` and Valuation-Ring Residue Map -/

section DedekindPlaceEmbedding

variable (L : Type*) {O : Type*} [Field L] [Algebra ℂ L]
variable [CommRing O] [IsDedekindDomain O]
variable [Algebra ℂ O] [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O]
variable [Algebra.IsIntegral (Polynomial ℂ) O]
variable [Algebra O L] [IsScalarTower ℂ O L] [IsFractionRing O L]

omit [Algebra ℂ O] [IsScalarTower ℂ (Polynomial ℂ) O] in
/-- Every nonzero prime ideal `v.asIdeal` of a Dedekind domain `O` integral over `Polynomial ℂ`
contracts to a nonzero prime ideal of `Polynomial ℂ`. -/
lemma comap_asIdeal_ne_bot (v : HeightOneSpectrum O) :
    v.asIdeal.comap (algebraMap (Polynomial ℂ) O) ≠ ⊥ := by
  have hne : v.asIdeal ≠ ⊥ := v.ne_bot
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ v.asIdeal, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_bot_iff]
    intro x hx
    exact Ideal.mem_bot.mpr (h x hx)
  obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial ℂ) x
  have hex_nz : ∃ Q : Polynomial (Polynomial ℂ), Q.coeff 0 ≠ 0 ∧
      Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x Q = 0 := by
    suffices ∀ n : ℕ, ∀ P : Polynomial (Polynomial ℂ), P ≠ 0 → P.natDegree ≤ n →
        Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x P = 0 →
        ∃ Q : Polynomial (Polynomial ℂ), Q.coeff 0 ≠ 0 ∧
          Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x Q = 0 by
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
        have hP'_eval : Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x P' = 0 := by
          rw [← hPeq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hPe
          exact (mul_eq_zero.mp hPe).resolve_left hx_ne
        exact ih P' hP'_ne hP'_deg hP'_eval
  obtain ⟨Q, hQ0, hQeval⟩ := hex_nz
  have hsplit := congrArg (Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x) (Polynomial.X_mul_divX_add Q)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hsplit
  rw [hQeval] at hsplit
  have hmem : algebraMap (Polynomial ℂ) O (Q.coeff 0) ∈ v.asIdeal := by
    have heq : algebraMap (Polynomial ℂ) O (Q.coeff 0) =
        -(x * Polynomial.eval₂ (algebraMap (Polynomial ℂ) O) x Q.divX) :=
      eq_neg_of_add_eq_zero_right hsplit
    rw [heq]
    exact v.asIdeal.neg_mem (v.asIdeal.mul_mem_right _ hx_mem)
  intro hbot
  have : Q.coeff 0 ∈ v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := hmem
  rw [hbot, Ideal.mem_bot] at this
  exact hQ0 this

/-- For any height-one prime `v` of `O`, the canonical map `ℂ → O ⧸ v.asIdeal` is surjective
(since `ℂ` is algebraically closed and `O ⧸ v.asIdeal` is algebraic over `ℂ`). -/
lemma algebraMap_quotient_surjective (v : HeightOneSpectrum O) :
    Function.Surjective (algebraMap ℂ (O ⧸ v.asIdeal)) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hcomap_ne : v.asIdeal.comap (algebraMap (Polynomial ℂ) O) ≠ ⊥ :=
    comap_asIdeal_ne_bot v
  obtain ⟨P, hP_mem, hP_ne⟩ : ∃ P ∈ v.asIdeal.comap (algebraMap (Polynomial ℂ) O), P ≠ 0 := by
    by_contra h
    push Not at h
    apply hcomap_ne
    rw [eq_bot_iff]
    intro P hP
    exact Ideal.mem_bot.mpr (h P hP)
  have hP_fac : Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  have hq_prime : (v.asIdeal.comap (algebraMap (Polynomial ℂ) O)).IsPrime :=
    Ideal.IsPrime.comap _
  have hlc_not_mem : Polynomial.C P.leadingCoeff ∉ v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := by
    intro hmem
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have h1 : (1 : Polynomial ℂ) ∈ v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := by
      have hmul : Polynomial.C P.leadingCoeff⁻¹ * Polynomial.C P.leadingCoeff = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
      rw [← hmul]
      exact Ideal.mul_mem_left _ _ hmem
    exact hq_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hprod_mem :
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod ∈
        v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := by
    rw [← hP_fac] at hP_mem
    exact (hq_prime.mem_or_mem hP_mem).resolve_left hlc_not_mem
  have hex_lin : ∃ a : ℂ, Polynomial.X - Polynomial.C a ∈
      v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := by
    have hmem_s := (hq_prime.multiset_prod_mem_iff_exists_mem _).mp hprod_mem
    rcases hmem_s with ⟨f, hf_mem, hf_in⟩
    rcases Multiset.mem_map.mp hf_mem with ⟨a, _, rfl⟩
    exact ⟨a, hf_in⟩
  obtain ⟨a, ha_mem⟩ := hex_lin
  have hpoly_mod : ∀ f : Polynomial ℂ,
      Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial ℂ) O f) =
        algebraMap ℂ (O ⧸ v.asIdeal) (f.eval a) := by
    intro f
    have hdvd : Polynomial.X - Polynomial.C a ∣ f - Polynomial.C (f.eval a) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
    rcases hdvd with ⟨g, hg⟩
    have hsub_mem : f - Polynomial.C (f.eval a) ∈ v.asIdeal.comap (algebraMap (Polynomial ℂ) O) := by
      rw [hg]
      exact Ideal.mul_mem_right g _ ha_mem
    have hzero : Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial ℂ) O (f - Polynomial.C (f.eval a))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem
    rw [map_sub, map_sub, sub_eq_zero] at hzero
    rw [hzero]
    change Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial ℂ) O (algebraMap ℂ (Polynomial ℂ) (f.eval a))) = _
    rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) O]
    rfl
  intro z
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial ℂ) u
  let Q_C : Polynomial ℂ := Q.map (Polynomial.evalRingHom a)
  have hQ_C_monic : Q_C.Monic := hQ_monic.map (Polynomial.evalRingHom a)
  have hQ_C_eval : Polynomial.aeval (Ideal.Quotient.mk v.asIdeal u) Q_C = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp :
        (algebraMap ℂ (O ⧸ v.asIdeal)).comp (Polynomial.evalRingHom a) =
          (Ideal.Quotient.mk v.asIdeal).comp (algebraMap (Polynomial ℂ) O) := by
      apply RingHom.ext
      intro f
      exact (hpoly_mod f).symm
    rw [hcomp]
    have hmap := congrArg (Ideal.Quotient.mk v.asIdeal) hQ_eval
    rw [Polynomial.hom_eval₂, map_zero] at hmap
    exact hmap
  have hint : IsIntegral ℂ (Ideal.Quotient.mk v.asIdeal u) := ⟨Q_C, hQ_C_monic, hQ_C_eval⟩
  obtain ⟨c, hc⟩ := eq_algebraMap_of_isIntegral_algClosed hint
  exact ⟨c, hc.symm⟩

/-- `ℂ`-algebra equivalence `O ⧸ v.asIdeal ≃ₐ[ℂ] ℂ`. -/
def residueEquivO (v : HeightOneSpectrum O) : (O ⧸ v.asIdeal) ≃ₐ[ℂ] ℂ :=
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  (AlgEquiv.ofBijective (Algebra.ofId ℂ (O ⧸ v.asIdeal))
    ⟨RingHom.injective (algebraMap ℂ (O ⧸ v.asIdeal)),
     algebraMap_quotient_surjective v⟩).symm

/-- Residue homomorphism `O →ₐ[ℂ] ℂ` at a height-one prime `v`, with kernel `v.asIdeal`. -/
def residueMapO (v : HeightOneSpectrum O) : O →ₐ[ℂ] ℂ :=
  (residueEquivO v).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ v.asIdeal)

lemma residueMapO_eq_zero_iff (v : HeightOneSpectrum O) (a : O) :
    residueMapO v a = 0 ↔ a ∈ v.asIdeal := by
  change (residueEquivO v) (Ideal.Quotient.mk v.asIdeal a) = 0 ↔ a ∈ v.asIdeal
  rw [map_eq_zero_iff _ (residueEquivO v).injective, Ideal.Quotient.eq_zero_iff_mem]

omit [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O] [Algebra.IsIntegral (Polynomial ℂ) O] in
/-- Every nonzero `c : ℂ` has `v`-adic valuation `1` in `L`. -/
lemma valuation_algebraMap_C (v : HeightOneSpectrum O) {c : ℂ} (hc : c ≠ 0) :
    v.valuation L (algebraMap ℂ L c) = 1 := by
  have h1 : algebraMap ℂ L c = algebraMap O L (algebraMap ℂ O c) :=
    IsScalarTower.algebraMap_apply ℂ O L c
  rw [h1, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  have hunit : IsUnit (algebraMap ℂ O c) := (Ne.isUnit hc).map (algebraMap ℂ O)
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem hunit)

/-- Every element `x ∈ L` with `v.valuation L x ≤ 1` admits a unique complex residue `c : ℂ`
such that `v.valuation L (x - algebraMap ℂ L c) < 1`. -/
lemma existsUnique_residue (v : HeightOneSpectrum O) {x : L} (hx : v.valuation L x ≤ 1) :
    ∃! c : ℂ, v.valuation L (x - algebraMap ℂ L c) < 1 := by
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
  have hd_not_mem : (d : O) ∉ v.asIdeal := d.property
  have hd_res_ne : residueMapO v d ≠ 0 := by
    rwa [ne_eq, residueMapO_eq_zero_iff]
  let c : ℂ := residueMapO v n / residueMapO v d
  have hc_lt : v.valuation L (x - algebraMap ℂ L c) < 1 := by
    have hsub_res : residueMapO v (n - algebraMap ℂ O c * d) = 0 := by
      simp only [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, c]
      rw [div_mul_cancel₀ _ hd_res_ne, sub_self]
    have hsub_mem : n - algebraMap ℂ O c * d ∈ v.asIdeal :=
      (residueMapO_eq_zero_iff v _).mp hsub_res
    have hd_val : v.valuation L (algebraMap O L d) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
      exact hd_not_mem
    have hmul_eq : (x - algebraMap ℂ L c) * algebraMap O L d =
        algebraMap O L (n - algebraMap ℂ O c * d) := by
      rw [sub_mul, hnd, map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ O L]
    have hval_lt : v.valuation L (algebraMap O L (n - algebraMap ℂ O c * d)) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hsub_mem
    rw [← hmul_eq, map_mul, hd_val, mul_one] at hval_lt
    exact hval_lt
  refine ⟨c, hc_lt, ?_⟩
  intro c' hc'
  by_contra hne
  have hdiff_ne : c' - c ≠ 0 := sub_ne_zero.mpr hne
  have hval1 : v.valuation L (algebraMap ℂ L (c' - c)) = 1 :=
    valuation_algebraMap_C L v hdiff_ne
  have hsub : algebraMap ℂ L (c' - c) = (x - algebraMap ℂ L c) - (x - algebraMap ℂ L c') := by
    rw [map_sub]; ring
  have hlt : v.valuation L (algebraMap ℂ L (c' - c)) < 1 := by
    rw [hsub]
    exact lt_of_le_of_lt ((v.valuation L).map_sub _ _) (max_lt hc_lt hc')
  rw [hval1] at hlt
  exact lt_irrefl _ hlt

/-- The complex residue map on the valuation subring `(v.valuation L).valuationSubring`. -/
def residueFun (v : HeightOneSpectrum O) (x : (v.valuation L).valuationSubring) : ℂ :=
  (existsUnique_residue L v x.2).choose

lemma valuation_sub_residueFun_lt_one (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) :
    v.valuation L (x.1 - algebraMap ℂ L (residueFun L v x)) < 1 :=
  (existsUnique_residue L v x.2).choose_spec.1

lemma residueFun_eq_of_lt_one (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) {c : ℂ}
    (hc : v.valuation L (x.1 - algebraMap ℂ L c) < 1) :
    residueFun L v x = c :=
  ((existsUnique_residue L v x.2).choose_spec.2 c hc).symm

/-- `ℂ`-algebra structure on `(v.valuation L).valuationSubring` via `c ↦ algebraMap ℂ L c`. -/
@[instance_reducible]
def valSubringAlgebraC (v : HeightOneSpectrum O) :
    Algebra ℂ (v.valuation L).valuationSubring :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap ℂ L c, by
        by_cases hc : c = 0
        · simp [hc]
        · exact le_of_eq (valuation_algebraMap_C L v hc)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }

/-- Residue `ℂ`-algebra homomorphism `(v.valuation L).valuationSubring →ₐ[ℂ] ℂ`. -/
def residueMapVal (v : HeightOneSpectrum O) :
    letI := valSubringAlgebraC L v
    (v.valuation L).valuationSubring →ₐ[ℂ] ℂ :=
  letI := valSubringAlgebraC L v
  { toFun := residueFun L v
    map_one' := residueFun_eq_of_lt_one L v 1 (by simp)
    map_mul' := fun x y => by
      apply residueFun_eq_of_lt_one L v (x * y)
      have hdecomp : (x * y).1 - algebraMap ℂ L (residueFun L v x * residueFun L v y) =
          (x.1 - algebraMap ℂ L (residueFun L v x)) * y.1 +
            algebraMap ℂ L (residueFun L v x) * (y.1 - algebraMap ℂ L (residueFun L v y)) := by
        change x.1 * y.1 - algebraMap ℂ L (residueFun L v x * residueFun L v y) = _
        rw [map_mul]; ring
      rw [hdecomp]
      refine lt_of_le_of_lt ((v.valuation L).map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc v.valuation L (x.1 - algebraMap ℂ L (residueFun L v x)) * v.valuation L y.1
            ≤ v.valuation L (x.1 - algebraMap ℂ L (residueFun L v x)) * 1 :=
              mul_le_mul_of_nonneg_left y.2 zero_le
          _ < 1 := by rw [mul_one]; exact valuation_sub_residueFun_lt_one L v x
      · rw [map_mul]
        have hrx : v.valuation L (algebraMap ℂ L (residueFun L v x)) ≤ 1 := by
          by_cases h0 : residueFun L v x = 0
          · simp [h0]
          · exact le_of_eq (valuation_algebraMap_C L v h0)
        calc v.valuation L (algebraMap ℂ L (residueFun L v x)) *
                v.valuation L (y.1 - algebraMap ℂ L (residueFun L v y))
            ≤ 1 * v.valuation L (y.1 - algebraMap ℂ L (residueFun L v y)) :=
              mul_le_mul_of_nonneg_right hrx zero_le
          _ < 1 := by rw [one_mul]; exact valuation_sub_residueFun_lt_one L v y
    map_zero' := residueFun_eq_of_lt_one L v 0 (by simp)
    map_add' := fun x y => by
      apply residueFun_eq_of_lt_one L v (x + y)
      have hdecomp : (x + y).1 - algebraMap ℂ L (residueFun L v x + residueFun L v y) =
          (x.1 - algebraMap ℂ L (residueFun L v x)) + (y.1 - algebraMap ℂ L (residueFun L v y)) := by
        change x.1 + y.1 - algebraMap ℂ L (residueFun L v x + residueFun L v y) = _
        rw [map_add]; ring
      rw [hdecomp]
      exact lt_of_le_of_lt ((v.valuation L).map_add _ _)
        (max_lt (valuation_sub_residueFun_lt_one L v x) (valuation_sub_residueFun_lt_one L v y))
    commutes' := fun c => residueFun_eq_of_lt_one L v _ (by
      change v.valuation L (algebraMap ℂ L c - algebraMap ℂ L c) < 1
      simp) }

lemma residueMapVal_eq_zero_iff (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) :
    residueMapVal L v x = 0 ↔ v.valuation L x.1 < 1 := by
  constructor
  · intro h0
    have hlt := valuation_sub_residueFun_lt_one L v x
    change residueFun L v x = 0 at h0
    rw [h0, map_zero, sub_zero] at hlt
    exact hlt
  · intro hlt
    exact residueFun_eq_of_lt_one L v x (by simpa using hlt)

/-! ### Part 2: Recursive Taylor Expansion `valSubringToPowerSeries` and `placeEmbed` -/

/-- Chosen uniformizer `π_v ∈ L` with `v.valuation L π_v = WithZero.exp (-1 : ℤ)`. -/
def uniformizer (v : HeightOneSpectrum O) : L :=
  (v.valuation_exists_uniformizer L).choose

omit [Algebra ℂ L] [Algebra ℂ O] [Algebra (Polynomial ℂ) O]
  [IsScalarTower ℂ (Polynomial ℂ) O] [Algebra.IsIntegral (Polynomial ℂ) O]
  [IsScalarTower ℂ O L] in
lemma valuation_uniformizer (v : HeightOneSpectrum O) :
    v.valuation L (uniformizer L v) = WithZero.exp (-1 : ℤ) :=
  (v.valuation_exists_uniformizer L).choose_spec

omit [Algebra ℂ L] [Algebra ℂ O] [Algebra (Polynomial ℂ) O]
  [IsScalarTower ℂ (Polynomial ℂ) O] [Algebra.IsIntegral (Polynomial ℂ) O]
  [IsScalarTower ℂ O L] in
lemma uniformizer_ne_zero (v : HeightOneSpectrum O) : uniformizer L v ≠ 0 := by
  intro h0
  have h := valuation_uniformizer L v
  rw [h0, map_zero] at h
  exact WithZero.zero_ne_coe h

omit [Algebra ℂ L] [Algebra ℂ O] [Algebra (Polynomial ℂ) O]
  [IsScalarTower ℂ (Polynomial ℂ) O] [Algebra.IsIntegral (Polynomial ℂ) O]
  [IsScalarTower ℂ O L] in
lemma uniformizer_mem (v : HeightOneSpectrum O) :
    uniformizer L v ∈ (v.valuation L).valuationSubring := by
  change v.valuation L (uniformizer L v) ≤ 1
  rw [valuation_uniformizer]
  exact WithZero.exp_le_exp.mpr (by omega)

/-- The uniformizer as an element of `(v.valuation L).valuationSubring`. -/
def uniformizerVal (v : HeightOneSpectrum O) : (v.valuation L).valuationSubring :=
  ⟨uniformizer L v, uniformizer_mem L v⟩

omit [Algebra ℂ L] [Algebra ℂ O] [Algebra (Polynomial ℂ) O]
  [IsScalarTower ℂ (Polynomial ℂ) O] [Algebra.IsIntegral (Polynomial ℂ) O]
  [IsScalarTower ℂ O L] in
lemma valuation_lt_one_iff_div_uniformizer_le_one (v : HeightOneSpectrum O) (x : L) :
    v.valuation L x < 1 ↔ v.valuation L (x / uniformizer L v) ≤ 1 := by
  rw [map_div₀, valuation_uniformizer]
  rcases eq_or_ne (v.valuation L x) 0 with h0 | hne
  · simp [h0]
  · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
    rw [← hk]
    change WithZero.coe k < WithZero.exp (0 : ℤ) ↔
      WithZero.coe k / WithZero.exp (-1 : ℤ) ≤ WithZero.exp (0 : ℤ)
    rw [← WithZero.exp_log (WithZero.coe_ne_zero (a := k))]
    set m : ℤ := WithZero.log (WithZero.coe k)
    rw [← WithZero.exp_sub, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

/-- One step of Taylor reduction: `x ↦ (x - res(x)) / π_v` in `(v.valuation L).valuationSubring`. -/
def taylorStep (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) : (v.valuation L).valuationSubring :=
  ⟨(x.1 - algebraMap ℂ L (residueFun L v x)) / uniformizer L v,
    (valuation_lt_one_iff_div_uniformizer_le_one L v _).mp (valuation_sub_residueFun_lt_one L v x)⟩

/-- `n`-th Taylor remainder of `x ∈ (v.valuation L).valuationSubring`. -/
def taylorRem (v : HeightOneSpectrum O) :
    ℕ → (v.valuation L).valuationSubring → (v.valuation L).valuationSubring
  | 0, x => x
  | n + 1, x => taylorStep L v (taylorRem v n x)

/-- `n`-th Taylor coefficient of `x ∈ (v.valuation L).valuationSubring`. -/
def taylorCoeff (v : HeightOneSpectrum O) (x : (v.valuation L).valuationSubring) (n : ℕ) : ℂ :=
  residueFun L v (taylorRem L v n x)

lemma taylorRem_step_eq (v : HeightOneSpectrum O) (n : ℕ)
    (x : (v.valuation L).valuationSubring) :
    (taylorRem L v n x).1 =
      algebraMap ℂ L (taylorCoeff L v x n) + uniformizer L v * (taylorRem L v (n + 1) x).1 := by
  have hpi : uniformizer L v ≠ 0 := uniformizer_ne_zero L v
  have hval : (taylorRem L v (n + 1) x).1 =
      ((taylorRem L v n x).1 - algebraMap ℂ L (taylorCoeff L v x n)) / uniformizer L v := rfl
  rw [hval, mul_div_cancel₀ _ hpi]
  ring

/-- Exact `n`-th Taylor truncation identity in `L`:
`x = ∑_{i < n} c_i π^i + π^n * rem_n(x)`. -/
lemma taylor_trunc (v : HeightOneSpectrum O) (n : ℕ)
    (x : (v.valuation L).valuationSubring) :
    x.1 = (∑ i ∈ Finset.range n, algebraMap ℂ L (taylorCoeff L v x i) * uniformizer L v ^ i) +
      uniformizer L v ^ n * (taylorRem L v n x).1 := by
  induction n with
  | zero => simp [taylorRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    rw [taylorRem_step_eq L v n x, mul_add, ← mul_assoc, pow_succ]
    ring

/-- Uniqueness of truncated Taylor expansion: if `x = ∑_{i < n} c_i π^i + π^n * r` with `r ∈ R_v`,
then `taylorCoeff L v x i = c i` for all `i < n`. -/
lemma taylorCoeff_eq_of_trunc (v : HeightOneSpectrum O) :
    ∀ (n : ℕ) (x : (v.valuation L).valuationSubring) (c : ℕ → ℂ)
      (r : (v.valuation L).valuationSubring),
      x.1 = (∑ i ∈ Finset.range n, algebraMap ℂ L (c i) * uniformizer L v ^ i) +
        uniformizer L v ^ n * r.1 →
      ∀ i < n, taylorCoeff L v x i = c i := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; omega
  | succ n ih =>
    intro x c r hx i hi
    have hsplit : x.1 - algebraMap ℂ L (c 0) =
        uniformizer L v *
          ((∑ j ∈ Finset.range n, algebraMap ℂ L (c (j + 1)) * uniformizer L v ^ j) +
            uniformizer L v ^ n * r.1) := by
      rw [hx, Finset.sum_range_succ', pow_zero, mul_one, pow_succ', mul_add, Finset.mul_sum]
      have hsum :
          ∑ j ∈ Finset.range n, uniformizer L v * (algebraMap ℂ L (c (j + 1)) * uniformizer L v ^ j) =
            ∑ j ∈ Finset.range n, algebraMap ℂ L (c (j + 1)) * uniformizer L v ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        ring
      rw [hsum]
      ring
    have h0 : taylorCoeff L v x 0 = c 0 := by
      change residueFun L v x = c 0
      apply residueFun_eq_of_lt_one L v x
      rw [hsplit, map_mul, valuation_uniformizer]
      have hmem_inner :
          v.valuation L
            ((∑ j ∈ Finset.range n, algebraMap ℂ L (c (j + 1)) * uniformizer L v ^ j) +
              uniformizer L v ^ n * r.1) ≤ 1 := by
        refine le_trans ((v.valuation L).map_add _ _) (max_le ?_ ?_)
        · refine Valuation.map_sum_le (v.valuation L) fun j _ => ?_
          rw [map_mul, map_pow]
          have hc : v.valuation L (algebraMap ℂ L (c (j + 1))) ≤ 1 := by
            by_cases hcz : c (j + 1) = 0
            · simp [hcz]
            · exact le_of_eq (valuation_algebraMap_C L v hcz)
          have hpi : v.valuation L (uniformizer L v) ^ j ≤ 1 :=
            pow_le_one₀ zero_le (uniformizer_mem L v)
          calc v.valuation L (algebraMap ℂ L (c (j + 1))) * v.valuation L (uniformizer L v) ^ j
              ≤ 1 * 1 := mul_le_mul hc hpi zero_le zero_le_one
            _ = 1 := one_mul 1
        · rw [map_mul, map_pow]
          have hpi : v.valuation L (uniformizer L v) ^ n ≤ 1 :=
            pow_le_one₀ zero_le (uniformizer_mem L v)
          calc v.valuation L (uniformizer L v) ^ n * v.valuation L r.1
              ≤ 1 * 1 := mul_le_mul hpi r.2 zero_le zero_le_one
            _ = 1 := one_mul 1
      calc WithZero.exp (-1 : ℤ) *
              v.valuation L
                ((∑ j ∈ Finset.range n, algebraMap ℂ L (c (j + 1)) * uniformizer L v ^ j) +
                  uniformizer L v ^ n * r.1)
          ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left hmem_inner zero_le
        _ < 1 := by
            rw [mul_one]
            exact WithZero.exp_lt_exp.mpr (by omega)
    cases i with
    | zero => exact h0
    | succ j =>
      have hrem1 : (taylorRem L v 1 x).1 =
          (∑ k ∈ Finset.range n, algebraMap ℂ L (c (k + 1)) * uniformizer L v ^ k) +
            uniformizer L v ^ n * r.1 := by
        have hstep := taylorRem_step_eq L v 0 x
        rw [h0] at hstep
        have hpi : uniformizer L v ≠ 0 := uniformizer_ne_zero L v
        apply mul_left_cancel₀ hpi
        change x.1 = algebraMap ℂ L (c 0) + uniformizer L v * (taylorRem L v 1 x).1 at hstep
        linear_combination -hstep + hsplit
      have hshift : ∀ m : ℕ, taylorRem L v (m + 1) x = taylorRem L v m (taylorRem L v 1 x) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          change taylorStep L v (taylorRem L v (m + 1) x) =
            taylorStep L v (taylorRem L v m (taylorRem L v 1 x))
          rw [ihm]
      change residueFun L v (taylorRem L v (j + 1) x) = c (j + 1)
      rw [hshift j]
      exact ih (taylorRem L v 1 x) (fun k => c (k + 1)) r hrem1 j (by omega)

/-- Power-series expansion `valSubringToPowerSeries L v : R_v →ₐ[ℂ] PowerSeries ℂ`. -/
def valSubringToPowerSeries (v : HeightOneSpectrum O) :
    letI := valSubringAlgebraC L v
    (v.valuation L).valuationSubring →ₐ[ℂ] PowerSeries ℂ :=
  letI := valSubringAlgebraC L v
  { toFun := fun x => PowerSeries.mk (taylorCoeff L v x)
    map_one' := by
      ext n
      rw [PowerSeries.coeff_mk]
      have htrunc : (1 : (v.valuation L).valuationSubring).1 =
          (∑ i ∈ Finset.range (n + 1),
            algebraMap ℂ L (PowerSeries.coeff i (1 : PowerSeries ℂ)) * uniformizer L v ^ i) +
            uniformizer L v ^ (n + 1) * (0 : (v.valuation L).valuationSubring).1 := by
        rw [Finset.sum_range_succ', ZeroMemClass.coe_zero, mul_zero, add_zero, pow_zero, mul_one]
        have hsum0 :
            ∑ k ∈ Finset.range n,
              algebraMap ℂ L (PowerSeries.coeff (k + 1) (1 : PowerSeries ℂ)) *
                uniformizer L v ^ (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [PowerSeries.coeff_one]
        rw [hsum0, zero_add]
        simp [PowerSeries.coeff_one]
      exact taylorCoeff_eq_of_trunc L v (n + 1) 1
        (fun i => PowerSeries.coeff i (1 : PowerSeries ℂ)) 0 htrunc n (Nat.lt_succ_self n)
    map_zero' := by
      ext n
      rw [PowerSeries.coeff_mk, map_zero]
      have htrunc : (0 : (v.valuation L).valuationSubring).1 =
          (∑ i ∈ Finset.range (n + 1), algebraMap ℂ L (0 : ℂ) * uniformizer L v ^ i) +
            uniformizer L v ^ (n + 1) * (0 : (v.valuation L).valuationSubring).1 := by
        simp
      exact taylorCoeff_eq_of_trunc L v (n + 1) 0 (fun _ => 0) 0 htrunc n (Nat.lt_succ_self n)
    map_add' := fun x y => by
      ext n
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have htrunc : (x + y).1 =
          (∑ i ∈ Finset.range (n + 1),
            algebraMap ℂ L (taylorCoeff L v x i + taylorCoeff L v y i) * uniformizer L v ^ i) +
            uniformizer L v ^ (n + 1) * (taylorRem L v (n + 1) x + taylorRem L v (n + 1) y).1 := by
        change x.1 + y.1 =
          (∑ i ∈ Finset.range (n + 1),
            algebraMap ℂ L (taylorCoeff L v x i + taylorCoeff L v y i) * uniformizer L v ^ i) +
            uniformizer L v ^ (n + 1) * ((taylorRem L v (n + 1) x).1 + (taylorRem L v (n + 1) y).1)
        rw [taylor_trunc L v (n + 1) x, taylor_trunc L v (n + 1) y]
        have hsum :
            (∑ i ∈ Finset.range (n + 1), algebraMap ℂ L (taylorCoeff L v x i) * uniformizer L v ^ i) +
              (∑ i ∈ Finset.range (n + 1), algebraMap ℂ L (taylorCoeff L v y i) * uniformizer L v ^ i) =
              ∑ i ∈ Finset.range (n + 1),
                algebraMap ℂ L (taylorCoeff L v x i + taylorCoeff L v y i) * uniformizer L v ^ i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, add_mul]
        linear_combination hsum
      exact taylorCoeff_eq_of_trunc L v (n + 1) (x + y)
        (fun i => taylorCoeff L v x i + taylorCoeff L v y i)
        (taylorRem L v (n + 1) x + taylorRem L v (n + 1) y) htrunc n (Nat.lt_succ_self n)
    map_mul' := fun x y => by
      ext n
      rw [PowerSeries.coeff_mk]
      let fx := PowerSeries.mk (taylorCoeff L v x)
      let fy := PowerSeries.mk (taylorCoeff L v y)
      let sx : L := ∑ i ∈ Finset.range (n + 1), algebraMap ℂ L (taylorCoeff L v x i) * uniformizer L v ^ i
      let sy : L := ∑ j ∈ Finset.range (n + 1), algebraMap ℂ L (taylorCoeff L v y j) * uniformizer L v ^ j
      let rx := taylorRem L v (n + 1) x
      let ry := taylorRem L v (n + 1) y
      let hiSet : Finset (ℕ × ℕ) :=
        (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2)
      let q_hi : L := ∑ p ∈ hiSet,
        algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
          uniformizer L v ^ (p.1 + p.2 - (n + 1))
      have hq_hi_mem : v.valuation L q_hi ≤ 1 := by
        refine Valuation.map_sum_le (v.valuation L) fun p _ => ?_
        rw [map_mul, map_pow]
        have hc : v.valuation L (algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2)) ≤ 1 := by
          by_cases h0 : taylorCoeff L v x p.1 * taylorCoeff L v y p.2 = 0
          · simp [h0]
          · exact le_of_eq (valuation_algebraMap_C L v h0)
        have hpi : v.valuation L (uniformizer L v) ^ (p.1 + p.2 - (n + 1)) ≤ 1 :=
          pow_le_one₀ zero_le (uniformizer_mem L v)
        calc v.valuation L (algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2)) *
                v.valuation L (uniformizer L v) ^ (p.1 + p.2 - (n + 1))
            ≤ 1 * 1 := mul_le_mul hc hpi zero_le zero_le_one
          _ = 1 := one_mul 1
      have hsx_mem : v.valuation L sx ≤ 1 := by
        refine Valuation.map_sum_le (v.valuation L) fun i _ => ?_
        rw [map_mul, map_pow]
        have hc : v.valuation L (algebraMap ℂ L (taylorCoeff L v x i)) ≤ 1 := by
          by_cases h0 : taylorCoeff L v x i = 0
          · simp [h0]
          · exact le_of_eq (valuation_algebraMap_C L v h0)
        have hpi : v.valuation L (uniformizer L v) ^ i ≤ 1 :=
          pow_le_one₀ zero_le (uniformizer_mem L v)
        calc v.valuation L (algebraMap ℂ L (taylorCoeff L v x i)) * v.valuation L (uniformizer L v) ^ i
            ≤ 1 * 1 := mul_le_mul hc hpi zero_le zero_le_one
          _ = 1 := one_mul 1
      have hsy_mem : v.valuation L sy ≤ 1 := by
        refine Valuation.map_sum_le (v.valuation L) fun j _ => ?_
        rw [map_mul, map_pow]
        have hc : v.valuation L (algebraMap ℂ L (taylorCoeff L v y j)) ≤ 1 := by
          by_cases h0 : taylorCoeff L v y j = 0
          · simp [h0]
          · exact le_of_eq (valuation_algebraMap_C L v h0)
        have hpi : v.valuation L (uniformizer L v) ^ j ≤ 1 :=
          pow_le_one₀ zero_le (uniformizer_mem L v)
        calc v.valuation L (algebraMap ℂ L (taylorCoeff L v y j)) * v.valuation L (uniformizer L v) ^ j
            ≤ 1 * 1 := mul_le_mul hc hpi zero_le zero_le_one
          _ = 1 := one_mul 1
      let rem_tot : (v.valuation L).valuationSubring :=
        ⟨q_hi + sx * ry.1 + sy * rx.1 + uniformizer L v ^ (n + 1) * rx.1 * ry.1, by
          have h1 : v.valuation L (sx * ry.1) ≤ 1 := by
            rw [map_mul]
            exact le_trans (mul_le_mul hsx_mem ry.2 zero_le zero_le_one) (by simp)
          have h2 : v.valuation L (sy * rx.1) ≤ 1 := by
            rw [map_mul]
            exact le_trans (mul_le_mul hsy_mem rx.2 zero_le zero_le_one) (by simp)
          have h3 : v.valuation L (uniformizer L v ^ (n + 1) * rx.1 * ry.1) ≤ 1 := by
            rw [map_mul, map_mul, map_pow]
            have hpi : v.valuation L (uniformizer L v) ^ (n + 1) ≤ 1 :=
              pow_le_one₀ zero_le (uniformizer_mem L v)
            have h12 : v.valuation L (uniformizer L v) ^ (n + 1) * v.valuation L rx.1 ≤ 1 :=
              le_trans (mul_le_mul hpi rx.2 zero_le zero_le_one) (by simp)
            exact le_trans (mul_le_mul h12 ry.2 zero_le zero_le_one) (by simp)
          change v.valuation L _ ≤ 1
          exact le_trans ((v.valuation L).map_add _ _) (max_le
            (le_trans ((v.valuation L).map_add _ _) (max_le
              (le_trans ((v.valuation L).map_add _ _) (max_le hq_hi_mem h1)) h2)) h3)⟩
      have hsx_sy : sx * sy =
          (∑ k ∈ Finset.range (n + 1),
            algebraMap ℂ L (PowerSeries.coeff k (fx * fy)) * uniformizer L v ^ k) +
            uniformizer L v ^ (n + 1) * q_hi := by
        have hprod : sx * sy = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
              uniformizer L v ^ (p.1 + p.2) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_mul, pow_add]
          ring
        rw [hprod]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
          (fun p => p.1 + p.2 < n + 1)]
        congr 1
        · have hlow :
              ∑ k ∈ Finset.range (n + 1),
                algebraMap ℂ L (PowerSeries.coeff k (fx * fy)) * uniformizer L v ^ k =
              ∑ k ∈ Finset.range (n + 1),
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
                  algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
                    uniformizer L v ^ (p.1 + p.2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hsum_k : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [hsum_k, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          rw [hlow]
          symm
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext ⟨i, j⟩
            simp only [Finset.mem_biUnion, Finset.mem_range,
              Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ⟨k, hk, hijk⟩
              exact ⟨⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨⟨_, _⟩, hij⟩
              exact ⟨i + j, hij, rfl⟩
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp1).symm.trans
              (Finset.HasAntidiagonal.mem_antidiagonal.mp hp2))
        · rw [Finset.mul_sum]
          have hfilt :
              (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => ¬ p.1 + p.2 < n + 1) =
                hiSet := by
            ext p; simp [hiSet]
          rw [hfilt]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hge : n + 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
          have hexp : (n + 1) + (p.1 + p.2 - (n + 1)) = p.1 + p.2 := by omega
          calc algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
                  uniformizer L v ^ (p.1 + p.2)
              = algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
                  (uniformizer L v ^ (n + 1) * uniformizer L v ^ (p.1 + p.2 - (n + 1))) := by
                rw [← pow_add, hexp]
            _ = uniformizer L v ^ (n + 1) *
                  (algebraMap ℂ L (taylorCoeff L v x p.1 * taylorCoeff L v y p.2) *
                    uniformizer L v ^ (p.1 + p.2 - (n + 1))) := by ring
      have htrunc : (x * y).1 =
          (∑ k ∈ Finset.range (n + 1),
            algebraMap ℂ L (PowerSeries.coeff k (fx * fy)) * uniformizer L v ^ k) +
            uniformizer L v ^ (n + 1) * rem_tot.1 := by
        change x.1 * y.1 = _
        rw [taylor_trunc L v (n + 1) x, taylor_trunc L v (n + 1) y]
        change (sx + uniformizer L v ^ (n + 1) * rx.1) * (sy + uniformizer L v ^ (n + 1) * ry.1) = _
        have hexpand :
            (sx + uniformizer L v ^ (n + 1) * rx.1) * (sy + uniformizer L v ^ (n + 1) * ry.1) =
              sx * sy + uniformizer L v ^ (n + 1) *
                (sx * ry.1 + sy * rx.1 + uniformizer L v ^ (n + 1) * rx.1 * ry.1) := by ring
        rw [hexpand, hsx_sy]
        dsimp [rem_tot]
        ring
      exact taylorCoeff_eq_of_trunc L v (n + 1) (x * y)
        (fun k => PowerSeries.coeff k (fx * fy)) rem_tot htrunc n (Nat.lt_succ_self n)
    commutes' := fun c => by
      ext n
      rw [PowerSeries.coeff_mk]
      have htrunc : (algebraMap ℂ (v.valuation L).valuationSubring c).1 =
          (∑ i ∈ Finset.range (n + 1),
            algebraMap ℂ L (PowerSeries.coeff i (PowerSeries.C c)) * uniformizer L v ^ i) +
            uniformizer L v ^ (n + 1) * (0 : (v.valuation L).valuationSubring).1 := by
        rw [Finset.sum_range_succ', ZeroMemClass.coe_zero, mul_zero, add_zero, pow_zero, mul_one]
        have hsum0 :
            ∑ k ∈ Finset.range n,
              algebraMap ℂ L (PowerSeries.coeff (k + 1) (PowerSeries.C c)) *
                uniformizer L v ^ (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp
        rw [hsum0, zero_add]
        simp [PowerSeries.coeff_C]
        rfl
      exact taylorCoeff_eq_of_trunc L v (n + 1) (algebraMap ℂ (v.valuation L).valuationSubring c)
        (fun i => PowerSeries.coeff i (PowerSeries.C c)) 0 htrunc n (Nat.lt_succ_self n) }

lemma coeff_valSubringToPowerSeries (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) (n : ℕ) :
    PowerSeries.coeff n (valSubringToPowerSeries L v x) = taylorCoeff L v x n := by
  dsimp [valSubringToPowerSeries]
  rw [PowerSeries.coeff_mk]

lemma valSubringToPowerSeries_uniformizer (v : HeightOneSpectrum O) :
    valSubringToPowerSeries L v (uniformizerVal L v) = PowerSeries.X := by
  ext n
  rw [coeff_valSubringToPowerSeries]
  have htrunc : (uniformizerVal L v).1 =
      (∑ i ∈ Finset.range (n + 2),
        algebraMap ℂ L (PowerSeries.coeff i (PowerSeries.X : PowerSeries ℂ)) * uniformizer L v ^ i) +
        uniformizer L v ^ (n + 2) * (0 : (v.valuation L).valuationSubring).1 := by
    rw [ZeroMemClass.coe_zero, mul_zero, add_zero]
    rw [Finset.sum_eq_single 1]
    · simp [uniformizerVal, PowerSeries.coeff_X]
    · intro b _ hb1
      simp [PowerSeries.coeff_X, hb1]
    · intro h1
      exfalso
      exact h1 (Finset.mem_range.mpr (by omega))
  exact taylorCoeff_eq_of_trunc L v (n + 2) (uniformizerVal L v)
    (fun i => PowerSeries.coeff i (PowerSeries.X : PowerSeries ℂ)) 0 htrunc n (by omega)

/-- `valSubringToPowerSeries L v` is injective (via Krull intersection in `ℤᵐ⁰`). -/
lemma valSubringToPowerSeries_injective (v : HeightOneSpectrum O) :
    Function.Injective (valSubringToPowerSeries L v) := by
  let _ := valSubringAlgebraC L v
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext
  change x.1 = 0
  by_contra hx_ne
  have hval_ne : v.valuation L x.1 ≠ 0 := (Valuation.ne_zero_iff _).mpr hx_ne
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
  set m : ℤ := WithZero.log (WithZero.coe k)
  set n : ℕ := (-m).toNat + 1
  have htrunc := taylor_trunc L v n x
  have hsum0 : ∑ i ∈ Finset.range n, algebraMap ℂ L (taylorCoeff L v x i) * uniformizer L v ^ i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hci : taylorCoeff L v x i = 0 := by
      rw [← coeff_valSubringToPowerSeries L v x i, hx, map_zero]
    rw [hci, map_zero, zero_mul]
  rw [hsum0, zero_add] at htrunc
  have hle : v.valuation L x.1 ≤ WithZero.exp (-(n : ℤ)) := by
    rw [htrunc, map_mul, map_pow, valuation_uniformizer]
    have hpow : (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp
    rw [hpow]
    calc WithZero.exp (-(n : ℤ)) * v.valuation L (taylorRem L v n x).1
        ≤ WithZero.exp (-(n : ℤ)) * 1 := mul_le_mul_of_nonneg_left (taylorRem L v n x).2 zero_le
      _ = WithZero.exp (-(n : ℤ)) := mul_one _
  rw [← hk, ← WithZero.exp_log (WithZero.coe_ne_zero (a := k))] at hle
  have hmlt : m ≤ -(n : ℤ) := WithZero.exp_le_exp.mp hle
  omega

/-- Ring homomorphism `(v.valuation L).valuationSubring →+* LaurentSeries ℂ`. -/
def valSubringToLaurent (v : HeightOneSpectrum O) :
    (v.valuation L).valuationSubring →+* LaurentSeries ℂ :=
  letI := valSubringAlgebraC L v
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (valSubringToPowerSeries L v).toRingHom

lemma valSubringToLaurent_injective (v : HeightOneSpectrum O) :
    Function.Injective (valSubringToLaurent L v) :=
  (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ)).comp
    (valSubringToPowerSeries_injective L v)

/-- Local Laurent-series embedding `placeEmbed L v : L →ₐ[ℂ] LaurentSeries ℂ` at a height-one prime `v`. -/
def placeEmbed (v : HeightOneSpectrum O) : L →ₐ[ℂ] LaurentSeries ℂ :=
  letI := valSubringAlgebraC L v
  { toRingHom := IsFractionRing.lift (K := L) (valSubringToLaurent_injective L v)
    commutes' := fun c => by
      change IsFractionRing.lift (K := L) (valSubringToLaurent_injective L v)
          (algebraMap (v.valuation L).valuationSubring L
            (algebraMap ℂ (v.valuation L).valuationSubring c)) = _
      rw [IsFractionRing.lift_algebraMap]
      unfold valSubringToLaurent
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rfl }

lemma placeEmbed_of_valSubring (v : HeightOneSpectrum O)
    (x : (v.valuation L).valuationSubring) :
    placeEmbed L v x.1 = HahnSeries.ofPowerSeries ℤ ℂ (valSubringToPowerSeries L v x) := by
  change IsFractionRing.lift (K := L) (valSubringToLaurent_injective L v)
      (algebraMap (v.valuation L).valuationSubring L x) = _
  rw [IsFractionRing.lift_algebraMap]
  unfold valSubringToLaurent
  rfl

lemma placeEmbed_uniformizer (v : HeightOneSpectrum O) :
    placeEmbed L v (uniformizer L v) = HahnSeries.single 1 (1 : ℂ) := by
  have h := placeEmbed_of_valSubring L v (uniformizerVal L v)
  rw [valSubringToPowerSeries_uniformizer] at h
  exact h.trans PowerSeries.coe_X

/-- Valuation compatibility: `0 ≤ (placeEmbed L v f).orderTop ↔ v.valuation L f ≤ 1`. -/
theorem placeEmbed_orderTop_nonneg_iff (v : HeightOneSpectrum O) (f : L) :
    (0 : WithTop ℤ) ≤ (placeEmbed L v f).orderTop ↔ v.valuation L f ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf]
  · have hval_ne : v.valuation L f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
    set k : ℤ := -(WithZero.log (WithZero.coe g))
    have hvf : v.valuation L f = WithZero.exp (-k) := by
      rw [← hg, neg_neg, WithZero.exp_log (WithZero.coe_ne_zero (a := g))]
    let uL : L := f * uniformizer L v ^ (-k)
    have hvu : v.valuation L uL = 1 := by
      rw [map_mul, map_zpow₀, hvf, valuation_uniformizer, ← WithZero.exp_zsmul]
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
        rw [Int.ofNat_eq_natCast, zpow_natCast, orderTop_pow_eq, hpi_ord]
        show (m : ℕ) • ((1 : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ)
        norm_cast
        simp
      | negSucc m =>
        rw [zpow_negSucc]
        have hpow_ne : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero _ hpi_ne
        have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hpow_ne)
        have hpow_ord : ((HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (m + 1)).orderTop =
            (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
          rw [orderTop_pow_eq, hpi_ord]
          show (m + 1 : ℕ) • ((1 : ℤ) : WithTop ℤ) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ)
          norm_cast
          simp
        rw [orderTop_mul_eq, hpow_ord, orderTop_one] at h1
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
    have hf_ord : (placeEmbed L v f).orderTop = (k : WithTop ℤ) := by
      conv_lhs => rw [hf_eq]
      rw [map_mul, orderTop_mul_eq, hu_ord, hpi_zpow_ord, zero_add]
    rw [hf_ord, hvf]
    change ((0 : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ) ↔ WithZero.exp (-k) ≤ WithZero.exp (0 : ℤ)
    rw [WithTop.coe_le_coe, WithZero.exp_le_exp]
    omega

lemma algebraMap_C_mul_laurent (c : ℂ) (f : LaurentSeries ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c * f = c • f := by
  have h : algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.C c
    exact HahnSeries.ofPowerSeries_C c
  rw [h, HahnSeries.C_mul_eq_smul]

/-- Local differential expansion `placeExpand L v : KaehlerDifferential ℂ L →ₗ[ℂ] LaurentSeries ℂ`
constructed via `Derivation.liftKaehlerDifferential`. -/
def placeExpand (v : HeightOneSpectrum O) : KaehlerDifferential ℂ L →ₗ[ℂ] LaurentSeries ℂ :=
  letI : Algebra L (LaurentSeries ℂ) := (placeEmbed L v).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ L (LaurentSeries ℂ) :=
    ⟨fun c x y => by
      change placeEmbed L v (c • x) * y = c • (placeEmbed L v x * y)
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, algebraMap_C_mul_laurent]⟩
  let D : Derivation ℂ L (LaurentSeries ℂ) :=
    { toFun := fun f => LaurentSeries.derivative ℂ (placeEmbed L v f)
      map_add' := fun f g => by simp [map_add]
      map_smul' := fun c f => by
        change LaurentSeries.derivative ℂ (placeEmbed L v (c • f)) =
          c • LaurentSeries.derivative ℂ (placeEmbed L v f)
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_derivative_algebraMap_mul,
          algebraMap_C_mul_laurent]
      map_one_eq_zero' := by
        change LaurentSeries.derivative ℂ (placeEmbed L v 1) = 0
        rw [map_one]
        have h1 : (1 : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) 1 := (map_one _).symm
        rw [h1]
        exact laurent_derivative_algebraMap 1
      leibniz' := fun f g => by
        change LaurentSeries.derivative ℂ (placeEmbed L v (f * g)) =
          placeEmbed L v f * LaurentSeries.derivative ℂ (placeEmbed L v g) +
          placeEmbed L v g * LaurentSeries.derivative ℂ (placeEmbed L v f)
        rw [map_mul, laurent_derivative_mul]
        ring }
  D.liftKaehlerDifferential.restrictScalars ℂ

lemma placeExpand_D (v : HeightOneSpectrum O) (f : L) :
    placeExpand L v (KaehlerDifferential.D ℂ L f) = LaurentSeries.derivative ℂ (placeEmbed L v f) := by
  let _ : Algebra L (LaurentSeries ℂ) := (placeEmbed L v).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ L (LaurentSeries ℂ) :=
    ⟨fun c x y => by
      change placeEmbed L v (c • x) * y = c • (placeEmbed L v x * y)
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, algebraMap_C_mul_laurent]⟩
  exact Derivation.liftKaehlerDifferential_comp_D _ f

lemma placeExpand_smul (v : HeightOneSpectrum O) (g : L) (η : KaehlerDifferential ℂ L) :
    placeExpand L v (g • η) = placeEmbed L v g * placeExpand L v η := by
  let _ : Algebra L (LaurentSeries ℂ) := (placeEmbed L v).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ L (LaurentSeries ℂ) :=
    ⟨fun c x y => by
      change placeEmbed L v (c • x) * y = c • (placeEmbed L v x * y)
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, algebraMap_C_mul_laurent]⟩
  exact LinearMap.map_smul _ g η

/-- If `f : L` has no poles at any height-one prime `v : HeightOneSpectrum O`, then `f` lies in `O`. -/
theorem mem_dedekind_of_forall_orderTop_nonneg (f : L)
    (h : ∀ v : HeightOneSpectrum O, (0 : WithTop ℤ) ≤ (placeEmbed L v f).orderTop) :
    f ∈ (algebraMap O L).range :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (R := O) L f fun v =>
    (placeEmbed_orderTop_nonneg_iff L v f).mp (h v)

end DedekindPlaceEmbedding

/-! ### Part 3: Involution `X ↦ X⁻¹` on `RatFunc ℂ` for Places at Infinity -/

section RatFuncInvolution

/-- `Polynomial.aeval (RatFunc.X⁻¹) : Polynomial ℂ →ₐ[ℂ] RatFunc ℂ` is injective. -/
lemma aeval_X_inv_injective :
    Function.Injective (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) : Polynomial ℂ →ₐ[ℂ] RatFunc ℂ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP_ne
  have hX_ne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  let d := P.natDegree
  let Q : Polynomial ℂ := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (P.coeff i)
  have hQ_eq : (RatFunc.X : RatFunc ℂ) ^ d * Polynomial.aeval (RatFunc.X⁻¹) P =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
    rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, RatFunc.algebraMap_X]
    have hpow : (RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
        (RatFunc.X : RatFunc ℂ) ^ (d - i) := by
      have hd_eq : d = (d - i) + i := by omega
      conv_lhs => rw [hd_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hX_ne, one_pow, mul_one]
    have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (P.coeff i)) =
        algebraMap ℂ (RatFunc ℂ) (P.coeff i) := by
      rw [RatFunc.algebraMap_eq_C]; rfl
    rw [hC]
    calc (RatFunc.X : RatFunc ℂ) ^ d * (algebraMap ℂ (RatFunc ℂ) (P.coeff i) * (RatFunc.X⁻¹) ^ i)
        = algebraMap ℂ (RatFunc ℂ) (P.coeff i) * ((RatFunc.X : RatFunc ℂ) ^ d * (RatFunc.X⁻¹) ^ i) := by ring
      _ = algebraMap ℂ (RatFunc ℂ) (P.coeff i) * (RatFunc.X : RatFunc ℂ) ^ (d - i) := by rw [hpow]
  rw [hP, mul_zero] at hQ_eq
  have hQ0 : Q = 0 :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by rw [← hQ_eq, map_zero])
  have hQ_coeff0 : Q.coeff 0 = P.leadingCoeff := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp [d]
    · intro i hi hid
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : d - i ≠ 0 := by omega
      simp [hne]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  have hlc0 : P.leadingCoeff = 0 := by rw [← hQ_coeff0, hQ0, Polynomial.coeff_zero]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlc0

/-- Ring endomorphism `RatFunc ℂ →+* RatFunc ℂ` sending `X ↦ X⁻¹`. -/
def invRatFuncHom : RatFunc ℂ →+* RatFunc ℂ :=
  IsFractionRing.lift (K := RatFunc ℂ) aeval_X_inv_injective

lemma invRatFuncHom_algebraMap (P : Polynomial ℂ) :
    invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) =
      Polynomial.aeval (RatFunc.X⁻¹) P :=
  IsFractionRing.lift_algebraMap aeval_X_inv_injective P

lemma invRatFuncHom_C (c : ℂ) :
    invRatFuncHom (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ (RatFunc ℂ) c := by
  have h : algebraMap ℂ (RatFunc ℂ) c =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := by
    rw [RatFunc.algebraMap_eq_C]; rfl
  rw [h, invRatFuncHom_algebraMap, Polynomial.aeval_C]
  exact h

lemma invRatFuncHom_X : invRatFuncHom (RatFunc.X : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ)⁻¹ := by
  rw [← RatFunc.algebraMap_X, invRatFuncHom_algebraMap, Polynomial.aeval_X, RatFunc.algebraMap_X]

lemma invRatFuncHom_involutive (r : RatFunc ℂ) : invRatFuncHom (invRatFuncHom r) = r := by
  have hpoly : ∀ P : Polynomial ℂ,
      invRatFuncHom (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) P)) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
      have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) =
          algebraMap ℂ (RatFunc ℂ) c := by rw [RatFunc.algebraMap_eq_C]; rfl
      rw [hC, invRatFuncHom_C, invRatFuncHom_C, RatFunc.algebraMap_X, invRatFuncHom_X,
        map_inv₀, invRatFuncHom_X, inv_inv]
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hpoly r.num, hpoly r.denom]

/-- `ℂ`-algebra involution `RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ` sending `X ↦ X⁻¹`. -/
def invRatFuncEquiv : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ where
  toFun := invRatFuncHom
  invFun := invRatFuncHom
  left_inv := invRatFuncHom_involutive
  right_inv := invRatFuncHom_involutive
  map_mul' := map_mul invRatFuncHom
  map_add' := map_add invRatFuncHom
  commutes' := invRatFuncHom_C

end RatFuncInvolution

/-! ### Part 4: Concrete Smooth Places (`CurvePlace Γ`), `curveEmbed`, `curveExpand`, `curve_hregular` -/

section ConcreteSmoothPlaces

variable {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)

/-- Finite integral closure `O_fin Γ = integralClosure ℂ[t] L_Γ`. -/
def O_fin : Type :=
  letI : Algebra (Polynomial ℂ) Γ.FuncField := Γ.instAlgebraPolyFuncField
  integralClosure (Polynomial ℂ) Γ.FuncField

/-- `Polynomial ℂ`-algebra structure on `Γ.FuncField` via `T ↦ t⁻¹`. -/
def polyToFuncFieldInv : Polynomial ℂ →+* Γ.FuncField :=
  Γ.ratFuncToFuncField.comp (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹)).toRingHom

/-- `RatFunc ℂ`-algebra structure on `Γ.FuncField` via `X ↦ t⁻¹`. -/
def ratFuncToFuncFieldInv : RatFunc ℂ →+* Γ.FuncField :=
  Γ.ratFuncToFuncField.comp invRatFuncHom

@[instance_reducible]
def instAlgebraPolyFuncFieldInv : Algebra (Polynomial ℂ) Γ.FuncField :=
  (polyToFuncFieldInv Γ).toAlgebra

@[instance_reducible]
def instAlgebraRatFuncFuncFieldInv : Algebra (RatFunc ℂ) Γ.FuncField :=
  (ratFuncToFuncFieldInv Γ).toAlgebra

/-- Infinite-chart integral closure `O_inf Γ = integralClosure ℂ[t⁻¹] L_Γ`. -/
def O_inf : Type :=
  letI : Algebra (Polynomial ℂ) Γ.FuncField := instAlgebraPolyFuncFieldInv Γ
  integralClosure (Polynomial ℂ) Γ.FuncField

lemma integralClosure_isDedekindDomain
    (algP : Algebra (Polynomial ℂ) Γ.FuncField)
    (algRF : Algebra (RatFunc ℂ) Γ.FuncField)
    (hTowerPRF : @IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField _ algRF.toSMul algP.toSMul)
    (hFin : @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ algRF.toModule) :
    let _ := algP
    IsDedekindDomain (integralClosure (Polynomial ℂ) Γ.FuncField) := by
  let _ := algP
  let _ := algRF
  have _ := hTowerPRF
  have _ := hFin
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : Algebra.IsSeparable (RatFunc ℂ) Γ.FuncField :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) Γ.FuncField
  exact integralClosure.isDedekindDomain (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField

lemma integralClosure_isFractionRing
    (algP : Algebra (Polynomial ℂ) Γ.FuncField)
    (algRF : Algebra (RatFunc ℂ) Γ.FuncField)
    (hTowerPRF : @IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField _ algRF.toSMul algP.toSMul)
    (hFin : @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ algRF.toModule) :
    let _ := algP
    IsFractionRing (integralClosure (Polynomial ℂ) Γ.FuncField) Γ.FuncField := by
  let _ := algP
  let _ := algRF
  have _ := hTowerPRF
  have _ := hFin
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) (RatFunc ℂ)
    Γ.FuncField (integralClosure (Polynomial ℂ) Γ.FuncField)

instance instCommRingOFin : CommRing (O_fin Γ) := by
  letI := Γ.instAlgebraPolyFuncField
  change CommRing (integralClosure (Polynomial ℂ) Γ.FuncField)
  infer_instance

instance instAlgebraCOFin : Algebra ℂ (O_fin Γ) := by
  letI := Γ.instAlgebraPolyFuncField
  haveI := ConcreteCurveModel.isScalarTower_C_poly_func Γ
  exact RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap ℂ Γ.FuncField c, by
        change IsIntegral (Polynomial ℂ) (algebraMap ℂ Γ.FuncField c)
        rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField]
        exact isIntegral_algebraMap⟩
      map_one' := Subtype.ext (map_one (algebraMap ℂ Γ.FuncField))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap ℂ Γ.FuncField) a b)
      map_zero' := Subtype.ext (map_zero (algebraMap ℂ Γ.FuncField))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap ℂ Γ.FuncField) a b) }

instance instAlgebraPolyOFin : Algebra (Polynomial ℂ) (O_fin Γ) := by
  letI := Γ.instAlgebraPolyFuncField
  change Algebra (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  infer_instance

instance instIsScalarTowerCPolyOFin : IsScalarTower ℂ (Polynomial ℂ) (O_fin Γ) := by
  let _ := Γ.instAlgebraPolyFuncField
  have _ := ConcreteCurveModel.isScalarTower_C_poly_func Γ
  refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
  exact IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField c

instance instAlgebraOFinFunc : Algebra (O_fin Γ) Γ.FuncField := by
  letI := Γ.instAlgebraPolyFuncField
  change Algebra (integralClosure (Polynomial ℂ) Γ.FuncField) Γ.FuncField
  infer_instance

instance instIsIntegralPolyOFin : Algebra.IsIntegral (Polynomial ℂ) (O_fin Γ) := by
  let _ := Γ.instAlgebraPolyFuncField
  change Algebra.IsIntegral (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  exact IsIntegralClosure.isIntegral_algebra (Polynomial ℂ) Γ.FuncField

instance instIsScalarTowerCOFinFunc : IsScalarTower ℂ (O_fin Γ) Γ.FuncField :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsDedekindDomainOFin : IsDedekindDomain (O_fin Γ) :=
  integralClosure_isDedekindDomain Γ Γ.instAlgebraPolyFuncField Γ.instAlgebraRatFuncFuncField
    (ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ) Γ.concreteCurve_functionField

instance instIsFractionRingOFin : IsFractionRing (O_fin Γ) Γ.FuncField :=
  integralClosure_isFractionRing Γ Γ.instAlgebraPolyFuncField Γ.instAlgebraRatFuncFuncField
    (ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ) Γ.concreteCurve_functionField

lemma isScalarTower_C_poly_func_inv :
    @IsScalarTower ℂ (Polynomial ℂ) Γ.FuncField _ (instAlgebraPolyFuncFieldInv Γ).toSMul _ := by
  let _ := instAlgebraPolyFuncFieldInv Γ
  let _ := Γ.instAlgebraRatFuncFuncField
  have _ := ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change algebraMap ℂ Γ.FuncField c =
    Γ.ratFuncToFuncField (Polynomial.aeval (RatFunc.X⁻¹) (Polynomial.C c))
  rw [Polynomial.aeval_C]
  exact IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Γ.FuncField c

lemma isScalarTower_poly_ratFunc_func_inv :
    @IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField _
      (instAlgebraRatFuncFuncFieldInv Γ).toSMul (instAlgebraPolyFuncFieldInv Γ).toSMul := by
  let _ := instAlgebraPolyFuncFieldInv Γ
  let _ := instAlgebraRatFuncFuncFieldInv Γ
  refine IsScalarTower.of_algebraMap_eq fun P => ?_
  change Γ.ratFuncToFuncField (Polynomial.aeval (RatFunc.X⁻¹) P) =
    Γ.ratFuncToFuncField (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) P))
  rw [invRatFuncHom_algebraMap]

lemma isScalarTower_C_ratFunc_func_inv :
    @IsScalarTower ℂ (RatFunc ℂ) Γ.FuncField _ (instAlgebraRatFuncFuncFieldInv Γ).toSMul _ := by
  let _ := instAlgebraRatFuncFuncFieldInv Γ
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change algebraMap ℂ Γ.FuncField c =
    Γ.ratFuncToFuncField (invRatFuncHom (algebraMap ℂ (RatFunc ℂ) c))
  rw [invRatFuncHom_C]
  let _ := Γ.instAlgebraRatFuncFuncField
  have _ := ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
  exact IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Γ.FuncField c

lemma finite_ratFunc_func_inv :
    @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ (instAlgebraRatFuncFuncFieldInv Γ).toModule := by
  have hfin0 : @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField.toModule :=
    Γ.concreteCurve_functionField
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top (RatFunc ℂ) Γ.FuncField _ _
    Γ.instAlgebraRatFuncFuncField.toModule hfin0
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := instAlgebraRatFuncFuncFieldInv Γ
  refine Module.Finite.of_fg_top ⟨S, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ @Submodule.span (RatFunc ℂ) Γ.FuncField _ _
      Γ.instAlgebraRatFuncFuncField.toModule (S : Set Γ.FuncField) := by
    rw [hS]; trivial
  refine @Submodule.span_induction (RatFunc ℂ) Γ.FuncField _ _
    Γ.instAlgebraRatFuncFuncField.toModule (S : Set Γ.FuncField)
    (fun y _ => y ∈ Submodule.span (RatFunc ℂ) (S : Set Γ.FuncField))
    ?_ ?_ ?_ ?_ x hx
  · intro y hy
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    have hsmul : Γ.ratFuncToFuncField r * u = (invRatFuncHom r) • u := by
      change Γ.ratFuncToFuncField r * u = Γ.ratFuncToFuncField (invRatFuncHom (invRatFuncHom r)) * u
      rw [invRatFuncHom_involutive]
    change Γ.ratFuncToFuncField r * u ∈ Submodule.span (RatFunc ℂ) (S : Set Γ.FuncField)
    rw [hsmul]
    exact Submodule.smul_mem _ _ hu

instance instCommRingOInf : CommRing (O_inf Γ) := by
  letI := instAlgebraPolyFuncFieldInv Γ
  change CommRing (integralClosure (Polynomial ℂ) Γ.FuncField)
  infer_instance

instance instAlgebraCOInf : Algebra ℂ (O_inf Γ) := by
  letI := instAlgebraPolyFuncFieldInv Γ
  haveI := isScalarTower_C_poly_func_inv Γ
  exact RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap ℂ Γ.FuncField c, by
        change IsIntegral (Polynomial ℂ) (algebraMap ℂ Γ.FuncField c)
        rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField]
        exact isIntegral_algebraMap⟩
      map_one' := Subtype.ext (map_one (algebraMap ℂ Γ.FuncField))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap ℂ Γ.FuncField) a b)
      map_zero' := Subtype.ext (map_zero (algebraMap ℂ Γ.FuncField))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap ℂ Γ.FuncField) a b) }

instance instAlgebraPolyOInf : Algebra (Polynomial ℂ) (O_inf Γ) := by
  letI := instAlgebraPolyFuncFieldInv Γ
  change Algebra (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  infer_instance

instance instIsScalarTowerCPolyOInf : IsScalarTower ℂ (Polynomial ℂ) (O_inf Γ) := by
  let _ := instAlgebraPolyFuncFieldInv Γ
  have _ := isScalarTower_C_poly_func_inv Γ
  refine IsScalarTower.of_algebraMap_eq fun c => Subtype.ext ?_
  exact IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField c

instance instAlgebraOInfFunc : Algebra (O_inf Γ) Γ.FuncField := by
  letI := instAlgebraPolyFuncFieldInv Γ
  change Algebra (integralClosure (Polynomial ℂ) Γ.FuncField) Γ.FuncField
  infer_instance

instance instIsIntegralPolyOInf : Algebra.IsIntegral (Polynomial ℂ) (O_inf Γ) := by
  let _ := instAlgebraPolyFuncFieldInv Γ
  change Algebra.IsIntegral (Polynomial ℂ) (integralClosure (Polynomial ℂ) Γ.FuncField)
  exact IsIntegralClosure.isIntegral_algebra (Polynomial ℂ) Γ.FuncField

instance instIsScalarTowerCOInfFunc : IsScalarTower ℂ (O_inf Γ) Γ.FuncField :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsDedekindDomainOInf : IsDedekindDomain (O_inf Γ) :=
  integralClosure_isDedekindDomain Γ (instAlgebraPolyFuncFieldInv Γ)
    (instAlgebraRatFuncFuncFieldInv Γ) (isScalarTower_poly_ratFunc_func_inv Γ)
    (finite_ratFunc_func_inv Γ)

instance instIsFractionRingOInf : IsFractionRing (O_inf Γ) Γ.FuncField :=
  integralClosure_isFractionRing Γ (instAlgebraPolyFuncFieldInv Γ)
    (instAlgebraRatFuncFuncFieldInv Γ) (isScalarTower_poly_ratFunc_func_inv Γ)
    (finite_ratFunc_func_inv Γ)

/-- Ring homomorphism `Polynomial ℂ →+* (RatFunc.inftyValuation ℂ).integer` sending `X ↦ X⁻¹`. -/
def polyToInftyInteger : Polynomial ℂ →+* (RatFunc.inftyValuation ℂ).integer where
  toFun q := ⟨Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) q, by
    apply invPolySubalgebra_le_inftyValuation_integer ℂ
    change Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) q ∈ invPolySubalgebra ℂ
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ h₁ h₂
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      have hX : (RatFunc.X : RatFunc ℂ)⁻¹ ∈ invPolySubalgebra ℂ :=
        Algebra.subset_adjoin (Set.mem_singleton _)
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (Subalgebra.pow_mem _ hX n)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp)

/-- Any element in the image of `O_inf Γ → Γ.FuncField` is integral over
`(RatFunc.inftyValuation ℂ).integer` (with respect to `Γ.instAlgebraRatFuncFuncField`). -/
lemma isIntegral_inftyValuation_of_mem_OInf {f : Γ.FuncField}
    (hf : f ∈ (algebraMap (O_inf Γ) Γ.FuncField).range) :
    let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
    IsIntegral (RatFunc.inftyValuation ℂ).integer f := by
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  rcases hf with ⟨a, rfl⟩
  obtain ⟨P, hP_monic, hP_eval⟩ := a.2
  refine ⟨P.map polyToInftyInteger, hP_monic.map polyToInftyInteger, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp :
      (algebraMap (RatFunc.inftyValuation ℂ).integer Γ.FuncField).comp polyToInftyInteger =
        polyToFuncFieldInv Γ := by
    apply RingHom.ext
    intro q
    rfl
  rw [hcomp]
  exact hP_eval

/-- **Concrete smooth places** of `Γ`: height-one primes of `O_fin Γ` (finite places)
together with height-one primes of `O_inf Γ` (infinite-chart places). -/
def CurvePlace : Type :=
  HeightOneSpectrum (O_fin Γ) ⊕ HeightOneSpectrum (O_inf Γ)

/-- Concrete Laurent-series embedding `curveEmbed Γ p : Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ`
at every smooth place `p : CurvePlace Γ`. -/
def curveEmbed : CurvePlace Γ → (Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ)
  | Sum.inl v => placeEmbed Γ.FuncField (O := O_fin Γ) v
  | Sum.inr v => placeEmbed Γ.FuncField (O := O_inf Γ) v

/-- Concrete differential expansion `curveExpand Γ p : Γ.DiffModule →ₗ[ℂ] LaurentSeries ℂ`
at every smooth place `p : CurvePlace Γ`. -/
def curveExpand : CurvePlace Γ → (Γ.DiffModule →ₗ[ℂ] LaurentSeries ℂ)
  | Sum.inl v => placeExpand Γ.FuncField (O := O_fin Γ) v
  | Sum.inr v => placeExpand Γ.FuncField (O := O_inf Γ) v

/-- Compatibility of `curveExpand` with formal Laurent-series differentiation (`hcompat`). -/
theorem curve_hcompat (p : CurvePlace Γ) (f : Γ.FuncField) :
    curveExpand Γ p (Γ.d_ext f) = LaurentSeries.derivative ℂ (curveEmbed Γ p f) := by
  cases p with
  | inl v => exact placeExpand_D Γ.FuncField (O := O_fin Γ) v f
  | inr v => exact placeExpand_D Γ.FuncField (O := O_inf Γ) v f

/-- `L_Γ`-linearity of `curveExpand` (`hsmul`). -/
theorem curve_hsmul (p : CurvePlace Γ) (g : Γ.FuncField) (η : Γ.DiffModule) :
    curveExpand Γ p (g • η) = curveEmbed Γ p g * curveExpand Γ p η := by
  cases p with
  | inl v => exact placeExpand_smul Γ.FuncField (O := O_fin Γ) v g η
  | inr v => exact placeExpand_smul Γ.FuncField (O := O_inf Γ) v g η

/-- **Concrete valuative integrality criterion (`curve_hregular`)**:
Any function `f : Γ.FuncField` with no poles at any place `p : CurvePlace Γ` is regular on `Γ`
(`IsRegularOnCurve Γ f`: integral over both `Polynomial ℂ` and `(RatFunc.inftyValuation ℂ).integer`). -/
theorem curve_hregular (f : Γ.FuncField)
    (h : ∀ p : CurvePlace Γ, (0 : WithTop ℤ) ≤ (curveEmbed Γ p f).orderTop) :
    IsRegularOnCurve Γ f := by
  constructor
  · have hfin := mem_dedekind_of_forall_orderTop_nonneg Γ.FuncField (O := O_fin Γ) f
      (fun v => h (Sum.inl v))
    rcases hfin with ⟨a, rfl⟩
    exact a.2
  · have hinf := mem_dedekind_of_forall_orderTop_nonneg Γ.FuncField (O := O_inf Γ) f
      (fun v => h (Sum.inr v))
    exact isIntegral_inftyValuation_of_mem_OInf Γ hinf

/-! ### Part 5: Everywhere Holomorphicity of `ω_E_pullback` (`curve_hω_hol`) -/

/-- **Holomorphicity of `Γ.omegaE_pullback` at EVERY smooth place `p : CurvePlace Γ`**:
- Where `0 ≤ (embed p x).orderTop`, `0 ≤ (embed p y).orderTop` and
  `SmoothCurveModel.omegaE_no_finite_poles` gives `0 ≤ (expand p ω_E).orderTop`.
- Where `(embed p x).orderTop < 0`, `SmoothCurveModel.omegaE_no_infinite_poles` gives
  `0 ≤ (expand p ω_E).orderTop`. -/
theorem curve_hω_hol (p : CurvePlace Γ) :
    (0 : WithTop ℤ) ≤ (curveExpand Γ p Γ.omegaE_pullback).orderTop := by
  set xL : LaurentSeries ℂ := curveEmbed Γ p Γ.xCoord
  set yL : LaurentSeries ℂ := curveEmbed Γ p Γ.yCoord
  set ωL : LaurentSeries ℂ := curveExpand Γ p Γ.omegaE_pullback
  have hE : yL ^ 2 = xL ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * xL +
      algebraMap ℂ (LaurentSeries ℂ) B := by
    have h := congrArg (curveEmbed Γ p) Γ.weierstrass_rel
    simpa only [xL, yL, map_add, map_mul, map_pow, AlgHom.commutes] using h
  have hrel1 : 2 * yL * ωL = LaurentSeries.derivative ℂ xL := by
    have h := congrArg (curveExpand Γ p) Γ.two_y_smul_omegaE_pullback
    rw [curve_hsmul, curve_hcompat, map_mul, map_ofNat] at h
    exact h
  have hrel2 : (3 * xL ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) * ωL =
      LaurentSeries.derivative ℂ yL := by
    have h := congrArg (curveExpand Γ p) Γ.cubicDeriv_smul_omegaE_pullback
    rw [curve_hsmul, curve_hcompat, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes] at h
    exact h
  rcases le_or_gt (0 : WithTop ℤ) xL.orderTop with hx_fin | hx_inf
  · have hy_fin : (0 : WithTop ℤ) ≤ yL.orderTop := orderTop_y_nonneg_of_x_nonneg hE hx_fin
    exact (omegaE_no_finite_poles Γ.hΔ hE hx_fin hy_fin).2 ωL hrel1 hrel2
  · have hinf := omegaE_no_infinite_poles hE hx_inf
    have hy_ne : yL ≠ 0 := by
      intro hy0
      have h2y := hinf.1
      rw [hy0, HahnSeries.orderTop_zero] at h2y
      have hx_ne_top : xL.orderTop ≠ ⊤ := ne_top_of_lt hx_inf
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx_ne_top
      rw [← hn] at h2y
      change (2 : ℕ) • (⊤ : WithTop ℤ) = (3 : ℕ) • (n : WithTop ℤ) at h2y
      have h3 : (3 : ℕ) • (n : WithTop ℤ) = ((3 * n : ℤ) : WithTop ℤ) := by norm_cast
      have h2top : (2 : ℕ) • (⊤ : WithTop ℤ) = ⊤ := by rw [two_nsmul]; rfl
      rw [h3, h2top] at h2y
      exact WithTop.top_ne_coe h2y
    have h2y_ne : (2 : LaurentSeries ℂ) * yL ≠ 0 :=
      mul_ne_zero two_ne_zero_laurent hy_ne
    have hω_eq : ωL = LaurentSeries.derivative ℂ xL / (2 * yL) := by
      rw [eq_div_iff h2y_ne, mul_comm]
      exact hrel1
    rw [hω_eq]
    exact hinf.2.2.2.2.2.2

/-! ### Part 6: Unconditional Non-Exactness of `ω_E_pullback` -/

/-- Predicate asserting that the elliptic projection `π_E : Γ → E` is constant on `Γ`. -/
def IsConstOnCurve : Prop :=
  ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c

/-- **Unconditional Non-Exactness of `ω_E_pullback` (`concrete_omegaE_unconditionally_not_exact`)**:
For ANY concrete irreducible affine curve `Γ : ConcreteCurveModel A B m` (`4 * A ^ 3 + 27 * B ^ 2 ≠ 0`)
on which `π_E` is nonconstant (`¬ IsConstOnCurve Γ`), `Γ.omegaE_pullback` is NOT exact in
`Γ.DiffModule = KaehlerDifferential ℂ Γ.FuncField` — with ZERO abstract `Place`, `embed`, `expand`,
`hcompat`, `hregular`, or `hω_hol` hypotheses! -/
theorem concrete_omegaE_unconditionally_not_exact
    (hnonconst : ¬ IsConstOnCurve Γ) :
    ¬ ∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback :=
  concrete_omegaE_not_exact_of_nonconst Γ
    (curveEmbed Γ) (curveExpand Γ) (curve_hcompat Γ) (curve_hregular Γ) (curve_hω_hol Γ)
    hnonconst

end ConcreteSmoothPlaces

end EllipticLog.ConcreteCurveZeroPole
