import EllipticLog.PrimeCurveInequalityClosure
import EllipticLog.ConcreteCurveZeroPole
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.BivariateBlowupEuler
import EllipticLog.SubvarietyLerayEdge

/-!
# Normalization vs. Čech Euler Characteristic Bridge on Prime Horizontal Curves

This module proves the exact comparison between the bivariate Čech Euler characteristic
intersection numbers `A_geom · C`, `E_geom k₀_gen · C` and the smooth projective normalization
`ProjPlace Γ` on any 1-dimensional prime horizontal curve `I_bihom` on the embedded subvariety
blow-up `subvarietyBlowupRoot M gens k_seg ≤ I_bihom` (strictly on top of Mathlib, ZERO `sorry`,
ZERO `axiom`, ZERO `native_decide`):

1. **Section 1 — Riemann–Roch Spaces `L(D)` & Elementary Upper Bound:**
   - `isConst_of_forall_projPlace_orderTop_nonneg`: every function in `Γ.FuncField` with no poles
     on `ProjPlace Γ` is constant in `ℂ`.
   - `riemannRochSpace Γ D` and `riemannRochSpace_finrank_le`:
     `Module.finrank ℂ (riemannRochSpace Γ D) ≤ (∑ v ∈ D.support, D v) + 1`.

2. **Section 2 — Function Field Degree Bound & Graded Span Lower Bound:**
   - `sum_poleOrd_le_finrank_ratFunc`: for any `t : Γ.FuncField` with at least one pole,
     `∑ᶠ v : ProjPlace Γ, poleOrd Γ v t ≤ [Γ.FuncField : ℂ(t)]`.
   - `span_prod_finrank_ge`: for any finite generating tuple `s : Fin (M' + 1) → Γ.FuncField`
     with `s i₀ = 1` and `Frac(ℂ[s]) = Γ.FuncField`, the `d`-fold product span `V_d` satisfies
     `d * deg(D_s) ≤ finrank ℂ V_d + C`.

3. **Section 3 — Curve Evaluation on `BihomRing ⧸ I_bihom` and Čech `H^0` Injection:**
   - `evalCurveQuot`: injective on every bihomogeneous piece of `BihomRing M.N M_gen ⧸ I_bihom`.
   - `cechH0ToRiemannRoch`: injective `ℂ`-linear map from
     `CechH 0 ((bihomSliceModule I_bihom hI k_seg p q).twist m')` into
     `riemannRochSpace Γ ((p + m' * k_seg).toNat • D_X + (q + m').toNat • D_Y)`.
   - `bihomEulerChar_eq_finrank_cechH0_eventually`: via `CechSerre.serre_vanishing`.

4. **Section 4 — Exact Normalization–Euler Comparison:**
   - `A_geom_eq_modelProjDegree` and `modelProjDegree_le_A_geom`.
   - `localGenOrd`, `localGenSupport`, `E_geom_eq_sum_local_gen_vanishing`, and
     `E_geom_le_sum_local_gen_vanishing`.
   - `exists_gen_notMem_base_of_centreIdeal`: automatic discharge of non-vanishing of `gens` on `Γ`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial IsDedekindDomain
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.EllipticCurveInequality
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.NefAmpleCore
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.CurveBaseBlowup
open EllipticLog.BivariateNakaiVanishing
open EllipticLog.BivariateCurveNefBridge
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveBridge
open EllipticLog.PrimeCurveInequalityClosure
open EllipticLog.SubvarietyLerayEdge

namespace EllipticLog.NormalizationEulerBridge

/-! ### Section 1: Riemann–Roch Spaces `L(D)` & Elementary Upper Bound -/

section RiemannRochSpace

variable {A_c B_c : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A_c B_c m)

private lemma algebraMap_C_laurent_eq (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.C c
  exact HahnSeries.ofPowerSeries_C c

private lemma orderTop_C_eq {c : ℂ} (hc : c ≠ 0) :
    (HahnSeries.C c : LaurentSeries ℂ).orderTop = (0 : WithTop ℤ) := by
  have hC : (HahnSeries.C c : LaurentSeries ℂ) = HahnSeries.single (0 : ℤ) c := rfl
  rw [hC, HahnSeries.orderTop_single hc]; rfl

/-- Existence of at least one finite place `HeightOneSpectrum (O_fin Γ)` (lying over `(X) ⊂ ℂ[X]`). -/
lemma nonempty_heightOneSpectrum_OFin : Nonempty (HeightOneSpectrum (O_fin Γ)) := by
  let _ : Algebra (Polynomial ℂ) Γ.FuncField := Γ.instAlgebraPolyFuncField
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  have _ := ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ
  let xO : O_fin Γ := algebraMap (Polynomial ℂ) (O_fin Γ) Polynomial.X
  have hxO_val : algebraMap (O_fin Γ) Γ.FuncField xO =
      Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) := by
    change algebraMap (Polynomial ℂ) Γ.FuncField Polynomial.X = _
    exact IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField Polynomial.X
  have hx_ne : xO ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (O_fin Γ) Γ.FuncField) h0
    rw [map_zero, hxO_val] at h1
    have hX0 : Polynomial.X = (0 : Polynomial ℂ) :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
        (RingHom.injective Γ.ratFuncToFuncField (by simpa using h1))
    exact Polynomial.X_ne_zero hX0
  have hx_nonunit : ¬ IsUnit xO := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hinv : IsIntegral (Polynomial ℂ) ((algebraMap (O_fin Γ) Γ.FuncField) (u⁻¹ : (O_fin Γ)ˣ).1) :=
      (u⁻¹ : (O_fin Γ)ˣ).1.2
    have hmul : algebraMap (O_fin Γ) Γ.FuncField xO *
        algebraMap (O_fin Γ) Γ.FuncField (u⁻¹ : (O_fin Γ)ˣ).1 = 1 := by
      rw [← map_mul, ← hu, Units.mul_inv, map_one]
    have hxL : algebraMap (O_fin Γ) Γ.FuncField xO = Γ.ratFuncToFuncField RatFunc.X := by
      rw [hxO_val, RatFunc.algebraMap_X]
    have hinv_eq : algebraMap (O_fin Γ) Γ.FuncField (u⁻¹ : (O_fin Γ)ˣ).1 =
        Γ.ratFuncToFuncField ((RatFunc.X : RatFunc ℂ)⁻¹) := by
      have hxL_ne : Γ.ratFuncToFuncField RatFunc.X ≠ 0 := by
        rw [← hxL]; exact (map_ne_zero_iff _ (IsFractionRing.injective (O_fin Γ) Γ.FuncField)).mpr hx_ne
      apply mul_left_cancel₀ hxL_ne
      rw [← hxL, hmul, hxL, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
    rw [hinv_eq] at hinv
    rcases hinv with ⟨P, hP_monic, hP_eval⟩
    have hP_rf : Polynomial.eval₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ)) ((RatFunc.X : RatFunc ℂ)⁻¹) P = 0 := by
      apply RingHom.injective Γ.ratFuncToFuncField
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp : Γ.ratFuncToFuncField.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          algebraMap (Polynomial ℂ) Γ.FuncField := by
        apply RingHom.ext; intro p
        exact (IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField p).symm
      rw [hcomp]; exact hP_eval
    set d := P.natDegree
    have hmul_poly : (RatFunc.X : RatFunc ℂ) ^ d *
        Polynomial.eval₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ)) ((RatFunc.X : RatFunc ℂ)⁻¹) P = 0 := by
      rw [hP_rf, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
      map_one, one_mul, mul_add, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow,
      Finset.mul_sum] at hmul_poly
    have hsum_poly : ∃ q : Polynomial ℂ,
        ∑ i ∈ Finset.range d, (RatFunc.X : RatFunc ℂ) ^ d *
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.coeff i) * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X * q) := by
      refine ⟨∑ i ∈ Finset.range d, P.coeff i * Polynomial.X ^ (d - 1 - i), ?_⟩
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      simp only [map_mul, map_pow, RatFunc.algebraMap_X]
      have hpow : (RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i =
          (RatFunc.X : RatFunc ℂ) * (RatFunc.X : RatFunc ℂ) ^ (d - 1 - i) := by
        have hd : d = (1 + (d - 1 - i)) + i := by omega
        conv_lhs => rw [hd, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero,
          one_pow, mul_one, pow_add, pow_one]
      calc (RatFunc.X : RatFunc ℂ) ^ d *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.coeff i) * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i)
          = algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.coeff i) *
              ((RatFunc.X : RatFunc ℂ) ^ d * ((RatFunc.X : RatFunc ℂ)⁻¹) ^ i) := by ring
        _ = (RatFunc.X : RatFunc ℂ) *
              (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.coeff i) *
                (RatFunc.X : RatFunc ℂ) ^ (d - 1 - i)) := by rw [hpow]; ring
    rcases hsum_poly with ⟨q, hq⟩
    rw [hq, ← map_one (algebraMap (Polynomial ℂ) (RatFunc ℂ)), ← map_add] at hmul_poly
    have hpoly0 : Polynomial.X * q + 1 = 0 :=
      IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using hmul_poly)
    have hev0 := congrArg (Polynomial.eval 0) hpoly0
    simp at hev0
  have hne_top : Ideal.span {xO} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    exact hx_nonunit (isUnit_iff_exists_inv.mpr ⟨y, hy.symm⟩)
  obtain ⟨M_id, hM_max, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {xO}) hne_top
  have hM_ne_bot : M_id ≠ ⊥ := by
    intro hbot
    have hx_in : xO ∈ M_id := hxM (Ideal.subset_span (Set.mem_singleton xO))
    rw [hbot, Ideal.mem_bot] at hx_in
    exact hx_ne hx_in
  exact ⟨⟨M_id, hM_max.isPrime, hM_ne_bot⟩⟩

/-- Every function `f : Γ.FuncField` with nonnegative order at all projective places `v : ProjPlace Γ`
is a complex constant `algebraMap ℂ Γ.FuncField c`. -/
theorem isConst_of_forall_projPlace_orderTop_nonneg (f : Γ.FuncField)
    (h : ∀ v : ProjPlace Γ, (0 : WithTop ℤ) ≤ (projEmbed Γ v f).orderTop) :
    ∃ c : ℂ, f = algebraMap ℂ Γ.FuncField c := by
  obtain ⟨v₀⟩ := nonempty_heightOneSpectrum_OFin Γ
  let p₀ : ProjPlace Γ := Sum.inl v₀
  let c : ℂ := (projEmbed Γ p₀ f).coeff 0
  refine ⟨c, ?_⟩
  by_contra hne
  let g : Γ.FuncField := f - algebraMap ℂ Γ.FuncField c
  have hg_ne : g ≠ 0 := sub_ne_zero.mpr hne
  have hg_nonneg : ∀ v : ProjPlace Γ, (0 : WithTop ℤ) ≤ (projEmbed Γ v g).orderTop := by
    intro v
    rw [map_sub, AlgHom.commutes, algebraMap_C_laurent_eq]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_sub
    refine le_min (h v) ?_
    by_cases hc : c = 0
    · simp [hc]
    · rw [orderTop_C_eq hc]
  have hg_pole0 : ∀ v : ProjPlace Γ, poleOrd Γ v g = 0 :=
    fun v => poleOrd_eq_zero_of_orderTop_nonneg Γ v (hg_nonneg v)
  have hg_v0_coeff0 : (projEmbed Γ p₀ g).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraMap_C_laurent_eq, HahnSeries.coeff_sub]
    simp [c]
  have hg_v0_pos : ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ p₀ g).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hn_lt : n < 1 := WithTop.coe_lt_coe.mp hn
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hneg) (hg_nonneg p₀))
    · exact hg_v0_coeff0
  have hg_zero_pos : 1 ≤ zeroOrd Γ p₀ g := by
    rw [projEmbed_orderTop_eq_placeOrder Γ p₀ hg_ne, WithTop.coe_le_coe] at hg_v0_pos
    unfold zeroOrd; omega
  obtain ⟨hsupp, _, hzp⟩ := projPlace_sum_order_eq_zero Γ hg_ne
  have hsum_pole0 : (∑ᶠ v : ProjPlace Γ, poleOrd Γ v g) = 0 := by
    simp [hg_pole0]
  rw [hsum_pole0] at hzp
  have hsupp_z : (Function.support (fun v : ProjPlace Γ => zeroOrd Γ v g)).Finite := by
    refine hsupp.subset fun v hv => ?_
    rw [Function.mem_support] at hv ⊢
    intro h0; apply hv; simp [zeroOrd, h0]
  have hle_sum : zeroOrd Γ p₀ g ≤ ∑ᶠ v : ProjPlace Γ, zeroOrd Γ v g := by
    rw [finsum_eq_sum_of_support_subset (fun v : ProjPlace Γ => zeroOrd Γ v g)
      (s := insert p₀ hsupp_z.toFinset)
      (fun v hv => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hsupp_z.mem_toFinset.mpr hv)))]
    exact Finset.single_le_sum (f := fun v : ProjPlace Γ => zeroOrd Γ v g)
      (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self p₀ hsupp_z.toFinset)
  omega

/-- The Riemann–Roch `ℂ`-subspace `L(D) ⊆ Γ.FuncField` of functions with poles bounded by an
effective divisor `D : ProjPlace Γ →₀ ℕ`. -/
def riemannRochSpace (D : ProjPlace Γ →₀ ℕ) : Submodule ℂ Γ.FuncField where
  carrier := { f : Γ.FuncField | ∀ v : ProjPlace Γ, ((-(D v : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v f).orderTop }
  zero_mem' := fun v => by simp
  add_mem' := fun {f g} hf hg v => by
    rw [map_add]
    exact le_trans (le_min (hf v) (hg v)) HahnSeries.min_orderTop_le_orderTop_add
  smul_mem' := fun c {f} hf v => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_C_laurent_eq,
      SmoothCurveModel.orderTop_mul_eq]
    by_cases hc : c = 0
    · simp [hc]
    · rw [orderTop_C_eq hc, zero_add]
      exact hf v

/-- **Elementary Riemann–Roch Upper Bound (`riemannRochSpace_finrank_le`):**
For any effective divisor `D : ProjPlace Γ →₀ ℕ`, `L(D)` is finite-dimensional over `ℂ` and
`Module.finrank ℂ (riemannRochSpace Γ D) ≤ (∑ v ∈ D.support, D v) + 1`. -/
theorem riemannRochSpace_finrank_le (D : ProjPlace Γ →₀ ℕ) :
    Module.Finite ℂ (riemannRochSpace Γ D) ∧
    Module.finrank ℂ (riemannRochSpace Γ D) ≤ (∑ v ∈ D.support, D v) + 1 := by
  let Target := ∀ v : D.support, Fin (D v.1) → ℂ
  let pp : riemannRochSpace Γ D →ₗ[ℂ] Target := {
    toFun := fun f v k => (projEmbed Γ v.1 f.1).coeff (-(D v.1 : ℤ) + (k.1 : ℤ))
    map_add' := fun f g => by
      funext v k
      change (projEmbed Γ v.1 (f.1 + g.1)).coeff _ =
        (projEmbed Γ v.1 f.1).coeff _ + (projEmbed Γ v.1 g.1).coeff _
      rw [map_add, HahnSeries.coeff_add]
    map_smul' := fun c f => by
      funext v k
      change (projEmbed Γ v.1 (c • f.1)).coeff _ = c * (projEmbed Γ v.1 f.1).coeff _
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_C_laurent_eq,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  }
  let constMap : ℂ →ₗ[ℂ] riemannRochSpace Γ D := {
    toFun := fun c => ⟨algebraMap ℂ Γ.FuncField c, fun v => by
      rw [AlgHom.commutes, algebraMap_C_laurent_eq]
      by_cases hc : c = 0
      · simp [hc]
      · rw [orderTop_C_eq hc]
        exact WithTop.coe_le_coe.mpr (by omega)⟩
    map_add' := fun a b => Subtype.ext (map_add _ a b)
    map_smul' := fun a b => Subtype.ext (by simp [Algebra.smul_def])
  }
  have hker_le : LinearMap.ker pp ≤ LinearMap.range constMap := by
    intro f hf
    have hnonneg : ∀ v : ProjPlace Γ, (0 : WithTop ℤ) ≤ (projEmbed Γ v f.1).orderTop := by
      intro v
      by_cases hv : v ∈ D.support
      · rw [HahnSeries.le_orderTop_iff_forall]
        intro n hn
        have hn_neg : n < 0 := WithTop.coe_lt_coe.mp hn
        by_cases hlt : n < -(D v : ℤ)
        · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) (f.2 v))
        · push Not at hlt
          let k : Fin (D v) := ⟨(n + (D v : ℤ)).toNat, by omega⟩
          have hk_eq : -(D v : ℤ) + (k.1 : ℤ) = n := by dsimp [k]; omega
          have h0 := congrFun (congrFun hf ⟨v, hv⟩) k
          change (projEmbed Γ v f.1).coeff (-(D v : ℤ) + (k.1 : ℤ)) = 0 at h0
          rwa [hk_eq] at h0
      · have hDv0 : D v = 0 := Finsupp.notMem_support_iff.mp hv
        simpa [hDv0] using f.2 v
    obtain ⟨c, hc⟩ := isConst_of_forall_projPlace_orderTop_nonneg Γ f.1 hnonneg
    exact ⟨c, Subtype.ext hc.symm⟩
  have hker_fin : Module.Finite ℂ (LinearMap.ker pp) := by
    have : Module.Finite ℂ (LinearMap.range constMap) := Module.Finite.range constMap
    exact Module.Finite.of_injective (Submodule.inclusion hker_le) (Submodule.inclusion_injective hker_le)
  have hker_rank : Module.finrank ℂ (LinearMap.ker pp) ≤ 1 := by
    have : Module.Finite ℂ (LinearMap.range constMap) := Module.Finite.range constMap
    calc Module.finrank ℂ (LinearMap.ker pp)
        ≤ Module.finrank ℂ (LinearMap.range constMap) := Submodule.finrank_mono hker_le
      _ ≤ Module.finrank ℂ ℂ := LinearMap.finrank_range_le constMap
      _ = 1 := Module.finrank_self ℂ
  have htarget_rank : Module.finrank ℂ Target = ∑ v ∈ D.support, D v := by
    dsimp only [Target]
    rw [Module.finrank_pi_fintype]
    have hsum : ∑ v : D.support, Module.finrank ℂ (Fin (D v.1) → ℂ) = ∑ v : D.support, D v.1 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hsum, Finset.sum_coe_sort]
  have hrange_fin : Module.Finite ℂ (LinearMap.range pp) := inferInstance
  have hrange_rank : Module.finrank ℂ (LinearMap.range pp) ≤ ∑ v ∈ D.support, D v := by
    rw [← htarget_rank]
    exact Submodule.finrank_le _
  have hfin : Module.Finite ℂ (riemannRochSpace Γ D) := by
    have hq_fin : Module.Finite ℂ (riemannRochSpace Γ D ⧸ LinearMap.ker pp) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange pp).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker pp)
  refine ⟨hfin, ?_⟩
  have hadd := LinearMap.finrank_range_add_finrank_ker pp
  omega

end RiemannRochSpace

/-! ### Section 2: Function Field Degree Bound & Graded Span Lower Bound -/

section GradedSpanLowerBound

variable {A_c B_c : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A_c B_c m)

/-- If `t : Γ.FuncField` has a pole at some place `v₀ : ProjPlace Γ`, then `Polynomial.aeval t`
is injective (i.e., `t` is transcendental over `ℂ`). -/
lemma aeval_injective_of_exists_pole {t : Γ.FuncField}
    (hpole : ∃ v₀ : ProjPlace Γ, 0 < poleOrd Γ v₀ t) :
    Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] Γ.FuncField) := by
  rcases hpole with ⟨v₀, hv₀⟩
  have ht_ne : t ≠ 0 := by
    intro h0; simp [h0, poleOrd, placeOrder] at hv₀
  have hord_neg : placeOrder Γ v₀ t < 0 := by
    unfold poleOrd at hv₀; omega
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP_ne
  set d := P.natDegree
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hsum : Polynomial.aeval t P =
      algebraMap ℂ Γ.FuncField P.leadingCoeff * t ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Finset.sum_range_succ, map_add, map_sum, add_comm]
    congr 1
    · rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; rfl
    · refine Finset.sum_congr rfl fun i _ => by
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  have hlead_ord : (projEmbed Γ v₀ (algebraMap ℂ Γ.FuncField P.leadingCoeff * t ^ d)).orderTop =
      (((d : ℤ) * placeOrder Γ v₀ t : ℤ) : WithTop ℤ) := by
    rw [map_mul, map_pow, AlgHom.commutes, algebraMap_C_laurent_eq, SmoothCurveModel.orderTop_mul_eq,
      orderTop_C_eq hlc_ne, zero_add, SmoothCurveModel.orderTop_pow_eq,
      projEmbed_orderTop_eq_placeOrder Γ v₀ ht_ne, ← WithTop.coe_nsmul]
    simp [nsmul_eq_mul]
  have htail_ge : ∀ i ∈ Finset.range d,
      ((((d : ℤ) * placeOrder Γ v₀ t + 1 : ℤ) : WithTop ℤ)) ≤
        (projEmbed Γ v₀ (algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i)).orderTop := by
    intro i hi
    have hi_lt : i < d := Finset.mem_range.mp hi
    by_cases hci : P.coeff i = 0
    · simp [hci]
    · rw [map_mul, map_pow, AlgHom.commutes, algebraMap_C_laurent_eq, SmoothCurveModel.orderTop_mul_eq,
        orderTop_C_eq hci, zero_add, SmoothCurveModel.orderTop_pow_eq,
        projEmbed_orderTop_eq_placeOrder Γ v₀ ht_ne, ← WithTop.coe_nsmul]
      have h1 : (i : ℕ) • placeOrder Γ v₀ t = (i : ℤ) * placeOrder Γ v₀ t := by simp [nsmul_eq_mul]
      rw [h1, WithTop.coe_le_coe]
      nlinarith
  have htail_sum_ge : ((((d : ℤ) * placeOrder Γ v₀ t + 1 : ℤ) : WithTop ℤ)) ≤
      (projEmbed Γ v₀ (∑ i ∈ Finset.range d, algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i)).orderTop := by
    rw [map_sum]
    have hgen : ∀ s : Finset ℕ,
        (∀ i ∈ s, ((((d : ℤ) * placeOrder Γ v₀ t + 1 : ℤ) : WithTop ℤ)) ≤
          (projEmbed Γ v₀ (algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i)).orderTop) →
        ((((d : ℤ) * placeOrder Γ v₀ t + 1 : ℤ) : WithTop ℤ)) ≤
          (∑ i ∈ s, projEmbed Γ v₀ (algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i)).orderTop := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hs
        rw [Finset.sum_insert has]
        exact le_trans (le_min (hs a (Finset.mem_insert_self a s))
          (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))))
          HahnSeries.min_orderTop_le_orderTop_add
    exact hgen (Finset.range d) htail_ge
  have hlead_eq_neg_tail : algebraMap ℂ Γ.FuncField P.leadingCoeff * t ^ d =
      -(∑ i ∈ Finset.range d, algebraMap ℂ Γ.FuncField (P.coeff i) * t ^ i) := by
    rw [hsum] at hP
    exact eq_neg_of_add_eq_zero_left hP
  have hcontr : ((((d : ℤ) * placeOrder Γ v₀ t + 1 : ℤ) : WithTop ℤ)) ≤
      (((d : ℤ) * placeOrder Γ v₀ t : ℤ) : WithTop ℤ) := by
    rw [← hlead_ord, hlead_eq_neg_tail, map_neg, HahnSeries.orderTop_neg]
    exact htail_sum_ge
  have hcontr' := WithTop.coe_le_coe.mp hcontr
  omega

/-- If `a : Γ.FuncField` is integral over `Polynomial ℂ` (acting via `X ↦ u`) and
`(projEmbed Γ w u).orderTop ≥ 0`, then `(projEmbed Γ w a).orderTop ≥ 0`. -/
lemma orderTop_nonneg_of_isIntegral_aeval {u a : Γ.FuncField} {w : ProjPlace Γ}
    (hu : (0 : WithTop ℤ) ≤ (projEmbed Γ w u).orderTop)
    (ha : @IsIntegral (Polynomial ℂ) Γ.FuncField _ _ (Polynomial.aeval u).toRingHom.toAlgebra a) :
    (0 : WithTop ℤ) ≤ (projEmbed Γ w a).orderTop := by
  by_contra hneg
  push Not at hneg
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at hneg; exact not_lt_of_ge le_top hneg
  have ha_neg : placeOrder Γ w a < 0 := by
    rw [projEmbed_orderTop_eq_placeOrder Γ w ha_ne] at hneg
    exact WithTop.coe_lt_coe.mp hneg
  rcases ha with ⟨P, hP_monic, hP_eval⟩
  set d := P.natDegree
  have hsum : a ^ d = -(∑ i ∈ Finset.range d, Polynomial.aeval u (P.coeff i) * a ^ i) := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
      map_one, one_mul] at hP_eval
    exact eq_neg_of_add_eq_zero_right hP_eval
  have hpoly_nonneg : ∀ q : Polynomial ℂ, (0 : WithTop ℤ) ≤ (projEmbed Γ w (Polynomial.aeval u q)).orderTop := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact le_trans (le_min h₁ h₂) HahnSeries.min_orderTop_le_orderTop_add
    | monomial k c =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, algebraMap_C_laurent_eq,
        SmoothCurveModel.orderTop_mul_eq, SmoothCurveModel.orderTop_pow_eq]
      by_cases hc : c = 0
      · simp [hc]
      · rw [orderTop_C_eq hc, zero_add]
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [succ_nsmul]
          exact add_nonneg ihk hu
  have htail_ge : ∀ i ∈ Finset.range d,
      ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
        (projEmbed Γ w (Polynomial.aeval u (P.coeff i) * a ^ i)).orderTop := by
    intro i hi
    have hi_lt : i < d := Finset.mem_range.mp hi
    rw [map_mul, map_pow, SmoothCurveModel.orderTop_mul_eq, SmoothCurveModel.orderTop_pow_eq,
      projEmbed_orderTop_eq_placeOrder Γ w ha_ne, ← WithTop.coe_nsmul]
    have h1 : (i : ℕ) • placeOrder Γ w a = (i : ℤ) * placeOrder Γ w a := by simp [nsmul_eq_mul]
    rw [h1]
    have h2 : ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
        (((i : ℤ) * placeOrder Γ w a : ℤ) : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by nlinarith)
    calc ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ))
        ≤ 0 + (((i : ℤ) * placeOrder Γ w a : ℤ) : WithTop ℤ) := by simpa using h2
      _ ≤ (projEmbed Γ w (Polynomial.aeval u (P.coeff i))).orderTop +
            (((i : ℤ) * placeOrder Γ w a : ℤ) : WithTop ℤ) :=
          add_le_add (hpoly_nonneg (P.coeff i)) le_rfl
  have htail_sum_ge : ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
      (projEmbed Γ w (∑ i ∈ Finset.range d, Polynomial.aeval u (P.coeff i) * a ^ i)).orderTop := by
    rw [map_sum]
    have hgen : ∀ s : Finset ℕ,
        (∀ i ∈ s, ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
          (projEmbed Γ w (Polynomial.aeval u (P.coeff i) * a ^ i)).orderTop) →
        ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
          (∑ i ∈ s, projEmbed Γ w (Polynomial.aeval u (P.coeff i) * a ^ i)).orderTop := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hks ih =>
        intro hs
        rw [Finset.sum_insert hks]
        exact le_trans (le_min (hs k (Finset.mem_insert_self k s))
          (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))))
          HahnSeries.min_orderTop_le_orderTop_add
    exact hgen (Finset.range d) htail_ge
  have hlead_ord : (projEmbed Γ w (a ^ d)).orderTop =
      (((d : ℤ) * placeOrder Γ w a : ℤ) : WithTop ℤ) := by
    rw [map_pow, SmoothCurveModel.orderTop_pow_eq, projEmbed_orderTop_eq_placeOrder Γ w ha_ne,
      ← WithTop.coe_nsmul]
    simp [nsmul_eq_mul]
  have hcontr : ((((d : ℤ) * placeOrder Γ w a + 1 : ℤ) : WithTop ℤ)) ≤
      (((d : ℤ) * placeOrder Γ w a : ℤ) : WithTop ℤ) := by
    rw [← hlead_ord, hsum, map_neg, HahnSeries.orderTop_neg]
    exact htail_sum_ge
  have hcontr' := WithTop.coe_le_coe.mp hcontr
  omega

/-- Two places `w₁ w₂ : ProjPlace Γ` with the same nonnegativity predicate on `Γ.FuncField`
are equal. -/
lemma projPlace_eq_of_orderTop_nonneg_iff {w₁ w₂ : ProjPlace Γ}
    (hiff : ∀ f : Γ.FuncField,
      (0 : WithTop ℤ) ≤ (projEmbed Γ w₁ f).orderTop ↔
      (0 : WithTop ℤ) ≤ (projEmbed Γ w₂ f).orderTop) :
    w₁ = w₂ := by
  let t0 : Γ.FuncField := Γ.ratFuncToFuncField RatFunc.X
  have ht0_fin : ∀ v : HeightOneSpectrum (O_fin Γ),
      (0 : WithTop ℤ) ≤ (projEmbed Γ (Sum.inl v) t0).orderTop := fun v => by
    change (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O_fin Γ) v t0).orderTop
    rw [placeEmbed_orderTop_nonneg_iff]
    let xO : O_fin Γ := algebraMap (Polynomial ℂ) (O_fin Γ) Polynomial.X
    have hxO : algebraMap (O_fin Γ) Γ.FuncField xO = t0 := by
      let _ : Algebra (Polynomial ℂ) Γ.FuncField := Γ.instAlgebraPolyFuncField
      let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
      have _ := ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ
      change algebraMap (Polynomial ℂ) Γ.FuncField Polynomial.X = Γ.ratFuncToFuncField RatFunc.X
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField Polynomial.X,
        RatFunc.algebraMap_X]; rfl
    rw [← hxO, HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one xO
  have ht0_inf : ∀ v : {v : HeightOneSpectrum (O_inf Γ) // IsInfinitePlace Γ v},
      ¬ (0 : WithTop ℤ) ≤ (projEmbed Γ (Sum.inr v) t0).orderTop := fun v hle => by
    change (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O_inf Γ) v.1 t0).orderTop at hle
    rw [placeEmbed_orderTop_nonneg_iff] at hle
    let xI : O_inf Γ := algebraMap (Polynomial ℂ) (O_inf Γ) Polynomial.X
    have hxI_mem : xI ∈ v.1.asIdeal := v.2
    have hxI_val : algebraMap (O_inf Γ) Γ.FuncField xI = t0⁻¹ := by
      change Γ.ratFuncToFuncField (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) Polynomial.X) = _
      rw [Polynomial.aeval_X, map_inv₀]
    have hlt : v.1.valuation Γ.FuncField t0⁻¹ < 1 := by
      rw [← hxI_val, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hxI_mem
    have ht0_ne : t0 ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective Γ.ratFuncToFuncField)).mpr RatFunc.X_ne_zero
    have h1 : v.1.valuation Γ.FuncField (t0 * t0⁻¹) = 1 := by
      rw [mul_inv_cancel₀ ht0_ne, map_one]
    rw [map_mul] at h1
    have hlt1 : v.1.valuation Γ.FuncField t0 * v.1.valuation Γ.FuncField t0⁻¹ < 1 := by
      calc v.1.valuation Γ.FuncField t0 * v.1.valuation Γ.FuncField t0⁻¹
          ≤ 1 * v.1.valuation Γ.FuncField t0⁻¹ := mul_le_mul_of_nonneg_right hle zero_le
        _ = v.1.valuation Γ.FuncField t0⁻¹ := one_mul _
        _ < 1 := hlt
    rw [h1] at hlt1
    exact lt_irrefl 1 hlt1
  have hmem_iff_O : ∀ {O : Type} [CommRing O] [IsDedekindDomain O]
      [Algebra ℂ O] [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O]
      [Algebra.IsIntegral (Polynomial ℂ) O] [Algebra O Γ.FuncField] [IsScalarTower ℂ O Γ.FuncField]
      [IsFractionRing O Γ.FuncField] (v : HeightOneSpectrum O) {a : O}, a ≠ 0 →
      (a ∈ v.asIdeal ↔ ¬ (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O) v (algebraMap O Γ.FuncField a)⁻¹).orderTop) := by
    intro O _ _ _ _ _ _ _ _ _ v a ha
    rw [placeEmbed_orderTop_nonneg_iff, map_inv₀, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := Γ.FuncField)]
    have haL : algebraMap O Γ.FuncField a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O Γ.FuncField)).mpr ha
    have hv_ne : v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr haL
    constructor
    · intro hlt hle
      have h1 : v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
          (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ = 1 := mul_inv_cancel₀ hv_ne
      have hlt1 : v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
          (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ < 1 := by
        calc v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
                (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹
            ≤ v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) * 1 :=
              mul_le_mul_of_nonneg_left hle zero_le
          _ = v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) := mul_one _
          _ < 1 := hlt
      rw [h1] at hlt1; exact lt_irrefl 1 hlt1
    · intro hnle
      have hgt : 1 < (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ := lt_of_not_ge hnle
      by_contra hnot
      have hge1 : 1 ≤ v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) := le_of_not_gt hnot
      have h1 : v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
          (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ = 1 := mul_inv_cancel₀ hv_ne
      have hgt1 : 1 < v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
          (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ := by
        calc (1 : WithZero (Multiplicative ℤ)) = 1 * 1 := (one_mul 1).symm
          _ < 1 * (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ := by
              simpa using hgt
          _ ≤ v.valuation Γ.FuncField (algebraMap O Γ.FuncField a) *
                (v.valuation Γ.FuncField (algebraMap O Γ.FuncField a))⁻¹ :=
              mul_le_mul_of_nonneg_right hge1 zero_le
      rw [h1] at hgt1; exact lt_irrefl 1 hgt1
  cases w₁ with
  | inl v₁ =>
    cases w₂ with
    | inl v₂ =>
      congr 1
      apply HeightOneSpectrum.ext
      ext a
      by_cases ha : a = 0
      · subst ha; simp
      · rw [hmem_iff_O (O := O_fin Γ) v₁ ha, hmem_iff_O (O := O_fin Γ) v₂ ha]
        exact not_congr (hiff (algebraMap (O_fin Γ) Γ.FuncField a)⁻¹)
    | inr v₂ => exact absurd ((hiff t0).mp (ht0_fin v₁)) (ht0_inf v₂)
  | inr v₁ =>
    cases w₂ with
    | inl v₂ => exact absurd ((hiff t0).mpr (ht0_fin v₂)) (ht0_inf v₁)
    | inr v₂ =>
      congr 1
      apply Subtype.ext
      apply HeightOneSpectrum.ext
      ext a
      by_cases ha : a = 0
      · subst ha; simp
      · rw [hmem_iff_O (O := O_inf Γ) v₁.1 ha, hmem_iff_O (O := O_inf Γ) v₂.1 ha]
        exact not_congr (hiff (algebraMap (O_inf Γ) Γ.FuncField a)⁻¹)

/-- If a height-one prime `u : HeightOneSpectrum O` (of a Dedekind domain `O` with fraction field
`Γ.FuncField`) has the same nonnegativity predicate on `Γ.FuncField` as `w : ProjPlace Γ`, then
their additive orders coincide on all of `Γ.FuncField`. -/
lemma placeOrderO_eq_placeOrder_of_orderTop_nonneg_iff
    {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra ℂ O] [Algebra (Polynomial ℂ) O] [IsScalarTower ℂ (Polynomial ℂ) O]
    [Algebra.IsIntegral (Polynomial ℂ) O] [Algebra O Γ.FuncField] [IsScalarTower ℂ O Γ.FuncField]
    [IsFractionRing O Γ.FuncField]
    (u : HeightOneSpectrum O) (w : ProjPlace Γ)
    (hiff : ∀ f : Γ.FuncField,
      (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O) u f).orderTop ↔
      (0 : WithTop ℤ) ≤ (projEmbed Γ w f).orderTop)
    (f : Γ.FuncField) :
    placeOrderO Γ.FuncField u f = placeOrder Γ w f := by
  by_cases hf : f = 0
  · subst hf; simp [placeOrderO, placeOrder]
  · have hord_neg_iff : ∀ g : Γ.FuncField, g ≠ 0 →
        (0 ≤ placeOrderO Γ.FuncField u g ↔ 0 ≤ placeOrder Γ w g) := fun g hg => by
      have h1 : (placeEmbed Γ.FuncField (O := O) u g).orderTop = (placeOrderO Γ.FuncField u g : WithTop ℤ) := by
        unfold placeOrderO
        have hne : (placeEmbed Γ.FuncField (O := O) u g).orderTop ≠ ⊤ :=
          HahnSeries.orderTop_ne_top.mpr ((map_ne_zero_iff _ (RingHom.injective _)).mpr hg)
        cases h : (placeEmbed Γ.FuncField (O := O) u g).orderTop with
        | top => exact absurd h hne
        | coe k => rfl
      have h2 := projEmbed_orderTop_eq_placeOrder Γ w hg
      have h3 := hiff g
      rw [h1, h2] at h3
      constructor
      · intro h; exact WithTop.coe_le_coe.mp (h3.mp (WithTop.coe_le_coe.mpr h))
      · intro h; exact WithTop.coe_le_coe.mp (h3.mpr (WithTop.coe_le_coe.mpr h))
    have hord_mul_w : ∀ a b : Γ.FuncField, a ≠ 0 → b ≠ 0 →
        placeOrder Γ w (a * b) = placeOrder Γ w a + placeOrder Γ w b := fun a b ha hb => by
      have h1 := projEmbed_orderTop_eq_placeOrder Γ w (mul_ne_zero ha hb)
      rw [map_mul, SmoothCurveModel.orderTop_mul_eq, projEmbed_orderTop_eq_placeOrder Γ w ha,
        projEmbed_orderTop_eq_placeOrder Γ w hb, ← WithTop.coe_add] at h1
      exact (WithTop.coe_injective h1).symm
    have hord_zpow_w : ∀ (a : Γ.FuncField) (k : ℤ), a ≠ 0 →
        placeOrder Γ w (a ^ k) = k * placeOrder Γ w a := by
      intro a k ha
      have hinv : placeOrder Γ w a⁻¹ = -placeOrder Γ w a := by
        have h1 := hord_mul_w a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha] at h1
        have h0 : placeOrder Γ w 1 = 0 := by simp [placeOrder]
        linarith
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        induction n with
        | zero => simp [placeOrder]
        | succ n ihn =>
          rw [pow_succ, hord_mul_w _ _ (pow_ne_zero n ha) ha, ihn]
          push_cast; ring
      | negSucc n =>
        rw [zpow_negSucc]
        have hpow : placeOrder Γ w (a ^ (n + 1)) = ((n + 1 : ℕ) : ℤ) * placeOrder Γ w a := by
          induction (n + 1) with
          | zero => simp [placeOrder]
          | succ k ihk =>
            rw [pow_succ, hord_mul_w _ _ (pow_ne_zero k ha) ha, ihk]
            push_cast; ring
        have h1 := hord_mul_w (a ^ (n + 1)) (a ^ (n + 1))⁻¹ (pow_ne_zero _ ha) (inv_ne_zero (pow_ne_zero _ ha))
        rw [mul_inv_cancel₀ (pow_ne_zero _ ha), hpow] at h1
        have h0 : placeOrder Γ w 1 = 0 := by simp [placeOrder]
        rw [h0] at h1
        have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [hneg]; linarith
    have hord_mul_u : ∀ a b : Γ.FuncField, a ≠ 0 → b ≠ 0 →
        placeOrderO Γ.FuncField u (a * b) = placeOrderO Γ.FuncField u a + placeOrderO Γ.FuncField u b := by
      intro a b ha hb
      have hord : ∀ g : Γ.FuncField, g ≠ 0 →
          (placeEmbed Γ.FuncField (O := O) u g).orderTop = (placeOrderO Γ.FuncField u g : WithTop ℤ) := by
        intro g hg; unfold placeOrderO
        have hne : (placeEmbed Γ.FuncField (O := O) u g).orderTop ≠ ⊤ :=
          HahnSeries.orderTop_ne_top.mpr ((map_ne_zero_iff _ (RingHom.injective _)).mpr hg)
        cases h : (placeEmbed Γ.FuncField (O := O) u g).orderTop with
        | top => exact absurd h hne
        | coe k => rfl
      have h1 := hord (a * b) (mul_ne_zero ha hb)
      rw [map_mul, SmoothCurveModel.orderTop_mul_eq, hord a ha, hord b hb, ← WithTop.coe_add] at h1
      exact (WithTop.coe_injective h1).symm
    have hord_zpow_u : ∀ (a : Γ.FuncField) (k : ℤ), a ≠ 0 →
        placeOrderO Γ.FuncField u (a ^ k) = k * placeOrderO Γ.FuncField u a := by
      intro a k ha
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        induction n with
        | zero => simp [placeOrderO]
        | succ n ihn =>
          rw [pow_succ, hord_mul_u _ _ (pow_ne_zero n ha) ha, ihn]
          push_cast; ring
      | negSucc n =>
        rw [zpow_negSucc]
        have hpow : placeOrderO Γ.FuncField u (a ^ (n + 1)) = ((n + 1 : ℕ) : ℤ) * placeOrderO Γ.FuncField u a := by
          induction (n + 1) with
          | zero => simp [placeOrderO]
          | succ k ihk =>
            rw [pow_succ, hord_mul_u _ _ (pow_ne_zero k ha) ha, ihk]
            push_cast; ring
        have h1 := hord_mul_u (a ^ (n + 1)) (a ^ (n + 1))⁻¹ (pow_ne_zero _ ha) (inv_ne_zero (pow_ne_zero _ ha))
        rw [mul_inv_cancel₀ (pow_ne_zero _ ha), hpow] at h1
        have h0 : placeOrderO Γ.FuncField u 1 = 0 := by simp [placeOrderO]
        rw [h0] at h1
        have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [hneg]; linarith
    have hpi_w : ∃ π_w : Γ.FuncField, π_w ≠ 0 ∧ placeOrder Γ w π_w = 1 := by
      cases w with
      | inl v =>
        refine ⟨uniformizer Γ.FuncField (O := O_fin Γ) v, uniformizer_ne_zero Γ.FuncField v, ?_⟩
        unfold placeOrder
        change WithTop.untopD 0 (placeEmbed Γ.FuncField (O := O_fin Γ) v (uniformizer Γ.FuncField v)).orderTop = 1
        rw [placeEmbed_uniformizer, HahnSeries.orderTop_single one_ne_zero]; rfl
      | inr v =>
        refine ⟨uniformizer Γ.FuncField (O := O_inf Γ) v.1, uniformizer_ne_zero Γ.FuncField v.1, ?_⟩
        unfold placeOrder
        change WithTop.untopD 0 (placeEmbed Γ.FuncField (O := O_inf Γ) v.1 (uniformizer Γ.FuncField v.1)).orderTop = 1
        rw [placeEmbed_uniformizer, HahnSeries.orderTop_single one_ne_zero]; rfl
    rcases hpi_w with ⟨π_w, hπw_ne, hπw_ord⟩
    let π_u : Γ.FuncField := uniformizer Γ.FuncField (O := O) u
    have hπu_ne : π_u ≠ 0 := uniformizer_ne_zero Γ.FuncField u
    have hπu_ord : placeOrderO Γ.FuncField u π_u = 1 := by
      unfold placeOrderO π_u
      rw [placeEmbed_uniformizer, HahnSeries.orderTop_single one_ne_zero]; rfl
    have hpos_iff : ∀ g : Γ.FuncField, g ≠ 0 →
        (1 ≤ placeOrderO Γ.FuncField u g ↔ 1 ≤ placeOrder Γ w g) := fun g hg => by
      have hinv := hord_neg_iff g⁻¹ (inv_ne_zero hg)
      have h1 : placeOrderO Γ.FuncField u g⁻¹ = -placeOrderO Γ.FuncField u g := by
        simpa using hord_zpow_u g (-1) hg
      have h2 : placeOrder Γ w g⁻¹ = -placeOrder Γ w g := by
        simpa using hord_zpow_w g (-1) hg
      rw [h1, h2] at hinv
      omega
    have hπu_w_ge1 : 1 ≤ placeOrder Γ w π_u := (hpos_iff π_u hπu_ne).mp (by omega)
    have hπw_u_ge1 : 1 ≤ placeOrderO Γ.FuncField u π_w := (hpos_iff π_w hπw_ne).mpr (by omega)
    have hrat_w : 0 ≤ placeOrder Γ w (π_u * π_w⁻¹) := by
      rw [hord_mul_w _ _ hπu_ne (inv_ne_zero hπw_ne), show placeOrder Γ w π_w⁻¹ = -placeOrder Γ w π_w by
        simpa using hord_zpow_w π_w (-1) hπw_ne]
      omega
    have hrat_u : 0 ≤ placeOrderO Γ.FuncField u (π_u * π_w⁻¹) :=
      (hord_neg_iff _ (mul_ne_zero hπu_ne (inv_ne_zero hπw_ne))).mpr hrat_w
    rw [hord_mul_u _ _ hπu_ne (inv_ne_zero hπw_ne), show placeOrderO Γ.FuncField u π_w⁻¹ = -placeOrderO Γ.FuncField u π_w by
      simpa using hord_zpow_u π_w (-1) hπw_ne, hπu_ord] at hrat_u
    have hπw_u_eq1 : placeOrderO Γ.FuncField u π_w = 1 := by omega
    set k := placeOrder Γ w f
    let unit : Γ.FuncField := f * π_w ^ (-k)
    have hunit_ne : unit ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hπw_ne)
    have hunit_w : placeOrder Γ w unit = 0 := by
      rw [hord_mul_w _ _ hf (zpow_ne_zero _ hπw_ne), hord_zpow_w _ _ hπw_ne, hπw_ord]; ring
    have hunit_u_ge : 0 ≤ placeOrderO Γ.FuncField u unit := (hord_neg_iff unit hunit_ne).mpr (by omega)
    have hunit_u_le : placeOrderO Γ.FuncField u unit ≤ 0 := by
      have h1 := (hord_neg_iff unit⁻¹ (inv_ne_zero hunit_ne)).mpr (by
        have : placeOrder Γ w unit⁻¹ = -placeOrder Γ w unit := by simpa using hord_zpow_w unit (-1) hunit_ne
        omega)
      have : placeOrderO Γ.FuncField u unit⁻¹ = -placeOrderO Γ.FuncField u unit := by
        simpa using hord_zpow_u unit (-1) hunit_ne
      omega
    have hunit_u : placeOrderO Γ.FuncField u unit = 0 := by omega
    have hf_eq : f = unit * π_w ^ k := by
      dsimp only [unit]; rw [mul_assoc, ← zpow_add₀ hπw_ne, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [hf_eq]
    rw [hord_mul_u _ _ hunit_ne (zpow_ne_zero _ hπw_ne), hunit_u, zero_add, hord_zpow_u _ _ hπw_ne,
      hπw_u_eq1, mul_one]

set_option maxHeartbeats 800000 in
/-- **Function-Field Degree Bound (`sum_poleOrd_le_finrank_ratFunc`):**
For any `t : Γ.FuncField` with at least one pole on `ProjPlace Γ`, the field extension
`Γ.FuncField / ℂ(t)` is finite and `∑ᶠ v : ProjPlace Γ, poleOrd Γ v t ≤ [Γ.FuncField : ℂ(t)]`. -/
theorem sum_poleOrd_le_finrank_ratFunc {t : Γ.FuncField}
    (hpole : ∃ v₀ : ProjPlace Γ, 0 < poleOrd Γ v₀ t) :
    letI : Algebra (RatFunc ℂ) Γ.FuncField :=
      (IsFractionRing.lift (A := Polynomial ℂ) (K := RatFunc ℂ) (g := (Polynomial.aeval t).toRingHom) (aeval_injective_of_exists_pole Γ hpole)).toAlgebra
    Module.Finite (RatFunc ℂ) Γ.FuncField ∧
    (Function.support (fun v : ProjPlace Γ => poleOrd Γ v t)).Finite ∧
    (∑ᶠ v : ProjPlace Γ, poleOrd Γ v t) ≤ Module.finrank (RatFunc ℂ) Γ.FuncField := by
  have ht_ne : t ≠ 0 := by
    rcases hpole with ⟨v₀, hv₀⟩
    intro h0; simp [h0, poleOrd, placeOrder] at hv₀
  let embT : RatFunc ℂ →+* Γ.FuncField :=
    IsFractionRing.lift (A := Polynomial ℂ) (K := RatFunc ℂ) (g := (Polynomial.aeval t).toRingHom) (aeval_injective_of_exists_pole Γ hpole)
  let algT : Algebra (RatFunc ℂ) Γ.FuncField := embT.toAlgebra
  have hembT_alg : ∀ P : Polynomial ℂ, embT (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = Polynomial.aeval t P :=
    IsFractionRing.lift_algebraMap (A := Polynomial ℂ) (K := RatFunc ℂ) (g := (Polynomial.aeval t).toRingHom)
      (aeval_injective_of_exists_pole Γ hpole)
  have hembT_X : embT RatFunc.X = t := by
    rw [← RatFunc.algebraMap_X, hembT_alg, Polynomial.aeval_X]
  -- Step 1: Prove `Module.Finite (RatFunc ℂ) Γ.FuncField` under `algT`.
  have hfinT : @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ algT.toModule := by
    let u : Γ.FuncField := Γ.ratFuncToFuncField RatFunc.X
    -- `t` is algebraic over `ℂ(u)` via `Γ.concreteCurve_functionField`.
    have ht_int_u : @IsIntegral (RatFunc ℂ) Γ.FuncField _ _ Γ.instAlgebraRatFuncFuncField t := by
      let _ := Γ.instAlgebraRatFuncFuncField
      have _ : Module.Finite (RatFunc ℂ) Γ.FuncField := Γ.concreteCurve_functionField
      exact Algebra.IsIntegral.isIntegral t
    rcases ht_int_u with ⟨P_rf, hP_monic, hP_eval⟩
    -- Clear denominators of `P_rf : Polynomial (RatFunc ℂ)` to get `P : Polynomial (Polynomial ℂ)`.
    let den : Polynomial ℂ := ∏ j ∈ Finset.range (P_rf.natDegree + 1), (P_rf.coeff j).denom
    have hden_ne : den ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (P_rf.coeff j)
    let P_coeff : ℕ → Polynomial ℂ := fun j =>
      if j ≤ P_rf.natDegree then
        (P_rf.coeff j).num * ∏ k ∈ (Finset.range (P_rf.natDegree + 1)).erase j, (P_rf.coeff k).denom
      else 0
    have hP_coeff_eq : ∀ j ≤ P_rf.natDegree,
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_coeff j) =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) den * P_rf.coeff j := by
      intro j hj
      have hj_mem : j ∈ Finset.range (P_rf.natDegree + 1) := Finset.mem_range.mpr (by omega)
      simp only [P_coeff, hj, ↓reduceIte, map_mul]
      have hden_split : den = (P_rf.coeff j).denom *
          ∏ k ∈ (Finset.range (P_rf.natDegree + 1)).erase j, (P_rf.coeff k).denom :=
        (Finset.mul_prod_erase (Finset.range (P_rf.natDegree + 1)) (fun k => (P_rf.coeff k).denom) hj_mem).symm
      rw [hden_split, map_mul]
      have hd_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr (RatFunc.denom_ne_zero _)
      have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).denom * P_rf.coeff j =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).num := by
        calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).denom * P_rf.coeff j
            = algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).denom *
                (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).num /
                  algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).denom) := by
                rw [RatFunc.num_div_denom]
          _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_rf.coeff j).num := mul_div_cancel₀ _ hd_ne
      rw [mul_assoc, mul_left_comm, hmul]; ring
    let D_t := P_rf.natDegree
    let D_u := Finset.sup (Finset.range (D_t + 1)) fun j => (P_coeff j).natDegree
    -- Swap variables: `Q_rf : Polynomial (RatFunc ℂ)` with `Q_rf(u) = 0` over `algT`.
    let Q_poly : ℕ → Polynomial ℂ := fun i =>
      ∑ j ∈ Finset.range (D_t + 1), Polynomial.C ((P_coeff j).coeff i) * Polynomial.X ^ j
    let Q_rf : Polynomial (RatFunc ℂ) :=
      ∑ i ∈ Finset.range (D_u + 1), Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q_poly i)) * Polynomial.X ^ i
    have hQ_ne : Q_rf ≠ 0 := by
      have hlead_ne : P_coeff D_t ≠ 0 := by
        intro h0
        have h1 := hP_coeff_eq D_t le_rfl
        rw [h0, map_zero, hP_monic.coeff_natDegree, mul_one] at h1
        exact hden_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using h1.symm))
      set i₀ := (P_coeff D_t).natDegree
      have hi₀_le : i₀ ≤ D_u := Finset.le_sup (f := fun j => (P_coeff j).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_self D_t))
      have hQi₀_ne : Q_poly i₀ ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial ℂ => p.coeff D_t) h0
        rw [Polynomial.coeff_zero] at hc
        dsimp only [Q_poly] at hc
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single D_t] at hc
        · rw [Polynomial.coeff_C_mul_X_pow] at hc
          simp only [↓reduceIte] at hc
          exact Polynomial.leadingCoeff_ne_zero.mpr hlead_ne hc
        · intro j _ hj; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hj]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D_t)) hnot
      intro hQ0
      have hc := congrArg (fun p : Polynomial (RatFunc ℂ) => p.coeff i₀) hQ0
      rw [Polynomial.coeff_zero] at hc
      dsimp only [Q_rf] at hc
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hc
      · rw [Polynomial.coeff_C_mul_X_pow] at hc
        simp only [↓reduceIte] at hc
        exact hQi₀_ne (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using hc))
      · intro i _ hi; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hi]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hQ_eval : Polynomial.eval₂ embT u Q_rf = 0 := by
      dsimp only [Q_rf]
      rw [Polynomial.eval₂_finsetSum]
      have hstep : ∑ i ∈ Finset.range (D_u + 1),
          Polynomial.eval₂ embT u (Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q_poly i)) * Polynomial.X ^ i) =
          ∑ j ∈ Finset.range (D_t + 1), Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_coeff j)) * t ^ j := by
        have h1 : ∀ i ∈ Finset.range (D_u + 1),
            Polynomial.eval₂ embT u (Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q_poly i)) * Polynomial.X ^ i) =
              ∑ j ∈ Finset.range (D_t + 1),
                algebraMap ℂ Γ.FuncField ((P_coeff j).coeff i) * u ^ i * t ^ j := by
          intro i _
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hembT_alg]
          dsimp only [Q_poly]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hdeg_le : (P_coeff j).natDegree ≤ D_u :=
          Finset.le_sup (f := fun k => (P_coeff k).natDegree) hj
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P_coeff j) (Nat.lt_succ_of_le hdeg_le), map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
        have hC : Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C ((P_coeff j).coeff i))) =
            algebraMap ℂ Γ.FuncField ((P_coeff j).coeff i) := by
          have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C ((P_coeff j).coeff i)) =
              algebraMap ℂ (RatFunc ℂ) ((P_coeff j).coeff i) := by rw [RatFunc.algebraMap_eq_C]; rfl
          rw [h1]
          let _ := Γ.instAlgebraRatFuncFuncField
          have _ := ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
          exact (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Γ.FuncField _).symm
        rw [hC]
      rw [hstep]
      have h2 : ∑ j ∈ Finset.range (D_t + 1),
          Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_coeff j)) * t ^ j =
          Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) den) *
            Polynomial.eval₂ Γ.ratFuncToFuncField t P_rf := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ D_t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hP_coeff_eq j hj_le, map_mul]; ring
      have hP_eval' : Polynomial.eval₂ Γ.ratFuncToFuncField t P_rf = 0 := hP_eval
      rw [h2, hP_eval', mul_zero]
    -- Now `u` is integral over `RatFunc ℂ` (under `algT`).
    let _ : Algebra (RatFunc ℂ) Γ.FuncField := algT
    have hu_int : IsIntegral (RatFunc ℂ) u := by
      refine ⟨Q_rf * Polynomial.C Q_rf.leadingCoeff⁻¹, ?_, ?_⟩
      · exact Polynomial.monic_mul_leadingCoeff_inv hQ_ne
      · rw [Polynomial.eval₂_mul]; change Polynomial.eval₂ embT u Q_rf * _ = 0; rw [hQ_eval, zero_mul]
    -- Hence `Algebra.adjoin (RatFunc ℂ) {u}` is a finite-dimensional `RatFunc ℂ`-subalgebra (hence a field!),
    -- so `Γ.ratFuncToFuncField r ∈ Algebra.adjoin (RatFunc ℂ) {u}` for all `r : RatFunc ℂ`.
    let K_u := Algebra.adjoin (RatFunc ℂ) ({u} : Set Γ.FuncField)
    have hKu_fin : Module.Finite (RatFunc ℂ) K_u :=
      Algebra.finite_adjoin_simple_of_isIntegral hu_int
    have hu_in : u ∈ K_u := Algebra.subset_adjoin (Set.mem_singleton u)
    have hpoly_in : ∀ p : Polynomial ℂ, Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) ∈ K_u := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact Subalgebra.add_mem K_u h₁ h₂
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
        have hC : Γ.ratFuncToFuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
            algebraMap (RatFunc ℂ) Γ.FuncField (algebraMap ℂ (RatFunc ℂ) c) := by
          have h0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c := by
            rw [RatFunc.algebraMap_eq_C]; rfl
          have h1 : algebraMap (RatFunc ℂ) Γ.FuncField (algebraMap ℂ (RatFunc ℂ) c) =
              algebraMap ℂ Γ.FuncField c := by
            rw [← h0]; change embT (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) = _
            rw [hembT_alg, Polynomial.aeval_C]
          rw [h0, h1]
          let _ := Γ.instAlgebraRatFuncFuncField
          have _ := ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
          exact (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Γ.FuncField c).symm
        rw [hC]
        exact Subalgebra.mul_mem K_u (Subalgebra.algebraMap_mem K_u _) (Subalgebra.pow_mem K_u hu_in k)
    have hKu_inv : ∀ x : Γ.FuncField, x ∈ K_u → x⁻¹ ∈ K_u := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_int : IsIntegral (RatFunc ℂ) (⟨x, hx⟩ : K_u) :=
          Algebra.IsIntegral.isIntegral (R := RatFunc ℂ) (⟨x, hx⟩ : K_u)
        have hKu_field : IsField K_u :=
          isField_of_isIntegral_of_isField' (R := RatFunc ℂ) (S := K_u) (Field.toIsField (RatFunc ℂ))
        obtain ⟨y, hy⟩ := hKu_field.mul_inv_cancel (show (⟨x, hx⟩ : K_u) ≠ 0 from fun h => hx0 (congrArg Subtype.val h))
        have hy_eq : y.1 = x⁻¹ := by
          apply mul_left_cancel₀ hx0
          rw [mul_inv_cancel₀ hx0]
          exact congrArg Subtype.val hy
        rw [← hy_eq]; exact y.2
    have hrf_in : ∀ r : RatFunc ℂ, Γ.ratFuncToFuncField r ∈ K_u := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀, div_eq_mul_inv]
      exact Subalgebra.mul_mem K_u (hpoly_in r.num) (hKu_inv _ (hpoly_in r.denom))
    -- Now combine a finite `RatFunc ℂ`-spanning set of `K_u` with a finite `ℂ(u)`-spanning set of `Γ.FuncField`.
    obtain ⟨S_u, hSu⟩ := Module.Finite.fg_top (R := RatFunc ℂ) (M := K_u)
    obtain ⟨S_L, hSL⟩ := @Module.Finite.fg_top (RatFunc ℂ) Γ.FuncField _ _
      Γ.instAlgebraRatFuncFuncField.toModule Γ.concreteCurve_functionField
    let S_prod : Finset Γ.FuncField := (S_u ×ˢ S_L).image (fun p => p.1.1 * p.2)
    refine Module.Finite.of_fg_top ⟨S_prod, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx_SL : x ∈ @Submodule.span (RatFunc ℂ) Γ.FuncField _ _
        Γ.instAlgebraRatFuncFuncField.toModule (S_L : Set Γ.FuncField) := by
      rw [hSL]; trivial
    refine @Submodule.span_induction (RatFunc ℂ) Γ.FuncField _ _
      Γ.instAlgebraRatFuncFuncField.toModule (S_L : Set Γ.FuncField)
      (fun y _ => y ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField))
      ?_ ?_ ?_ ?_ x hx_SL
    · intro y hy
      have h1_in : (1 : K_u) ∈ Submodule.span (RatFunc ℂ) (S_u : Set K_u) := by rw [hSu]; trivial
      refine Submodule.span_induction (p := fun a _ => a.1 * y ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField))
        ?_ ?_ ?_ ?_ h1_in |> fun h => by simpa using h
      · intro a ha
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, y), Finset.mem_product.mpr ⟨ha, hy⟩, rfl⟩))
      · simp
      · intro a b _ _ ha hb; change (a.1 + b.1) * y ∈ _; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        change (embT r * a.1) * y ∈ _
        rw [mul_assoc]
        exact Submodule.smul_mem _ r ha
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r y _ hy
      have hr_Ku : Γ.ratFuncToFuncField r ∈ K_u := hrf_in r
      have hr_span : (⟨Γ.ratFuncToFuncField r, hr_Ku⟩ : K_u) ∈ Submodule.span (RatFunc ℂ) (S_u : Set K_u) := by
        rw [hSu]; trivial
      have hmul_prod : ∀ z ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField),
          ∀ a : K_u, a.1 * z ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField) := by
        intro z hz
        refine Submodule.span_induction (p := fun z _ => ∀ a : K_u, a.1 * z ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField))
          ?_ ?_ ?_ ?_ hz
        · intro z0 hz0 a
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hz0) with ⟨⟨b, e⟩, hbe, rfl⟩
          rcases Finset.mem_product.mp hbe with ⟨_, he⟩
          have hab_span : a * b ∈ Submodule.span (RatFunc ℂ) (S_u : Set K_u) := by rw [hSu]; trivial
          have h1 : (a * b).1 * e ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField) := by
            refine Submodule.span_induction (p := fun c _ => c.1 * e ∈ Submodule.span (RatFunc ℂ) (S_prod : Set Γ.FuncField))
              ?_ ?_ ?_ ?_ hab_span
            · intro c hc
              exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(c, e), Finset.mem_product.mpr ⟨hc, he⟩, rfl⟩))
            · simp
            · intro c₁ c₂ _ _ h1 h2; change (c₁.1 + c₂.1) * e ∈ _; rw [add_mul]; exact Submodule.add_mem _ h1 h2
            · intro r' c _ hc; change (embT r' * c.1) * e ∈ _; rw [mul_assoc]; exact Submodule.smul_mem _ r' hc
          simpa [mul_assoc] using h1
        · intro a; simp
        · intro z₁ z₂ _ _ h1 h2 a; rw [mul_add]; exact Submodule.add_mem _ (h1 a) (h2 a)
        · intro r' z' _ hz' a
          change a.1 * (embT r' * z') ∈ _
          rw [mul_left_comm]
          exact Submodule.smul_mem _ r' (hz' a)
      exact hmul_prod y hy ⟨Γ.ratFuncToFuncField r, hr_Ku⟩
  -- Step 2: Build `O_t := integralClosure ℂ[t⁻¹] Γ.FuncField` and apply `finsum_placeOrderO_algebraMap`.
  let embTInv : RatFunc ℂ →+* Γ.FuncField := embT.comp invRatFuncHom
  let algTInv : Algebra (RatFunc ℂ) Γ.FuncField := embTInv.toAlgebra
  let polyTInv : Polynomial ℂ →+* Γ.FuncField := embTInv.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))
  let algPolyTInv : Algebra (Polynomial ℂ) Γ.FuncField := polyTInv.toAlgebra
  have hpolyTInv_eq : polyTInv = (Polynomial.aeval t⁻¹).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      have h1 : (Polynomial.aeval t⁻¹).toRingHom (Polynomial.C c) = algebraMap ℂ Γ.FuncField c := by simp
      rw [h1]
      change embT (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c))) = _
      have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c := by
        rw [RatFunc.algebraMap_eq_C]; rfl
      rw [h2, invRatFuncHom_C, ← h2, hembT_alg, Polynomial.aeval_C]
    · have h1 : (Polynomial.aeval t⁻¹).toRingHom (Polynomial.X : Polynomial ℂ) = t⁻¹ := by simp
      rw [h1]
      change embT (invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) = t⁻¹
      rw [RatFunc.algebraMap_X, invRatFuncHom_X, map_inv₀, hembT_X]
  have hTowerPRF : @IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField _ algTInv.toSMul algPolyTInv.toSMul := by
    let _ := algPolyTInv; let _ := algTInv
    exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTowerC : @IsScalarTower ℂ (Polynomial ℂ) Γ.FuncField _ algPolyTInv.toSMul _ := by
    let _ := algPolyTInv
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap ℂ Γ.FuncField c = polyTInv (Polynomial.C c)
    rw [hpolyTInv_eq]; simp
  have hfinTInv : @Module.Finite (RatFunc ℂ) Γ.FuncField _ _ algTInv.toModule := by
    obtain ⟨S, hS⟩ := @Module.Finite.fg_top (RatFunc ℂ) Γ.FuncField _ _ algT.toModule hfinT
    let _ : Algebra (RatFunc ℂ) Γ.FuncField := algTInv
    refine Module.Finite.of_fg_top ⟨S, ?_⟩
    rw [eq_top_iff]; intro x _
    have hx : x ∈ @Submodule.span (RatFunc ℂ) Γ.FuncField _ _ algT.toModule (S : Set Γ.FuncField) := by
      rw [hS]; trivial
    refine @Submodule.span_induction (RatFunc ℂ) Γ.FuncField _ _ algT.toModule (S : Set Γ.FuncField)
      (fun y _ => y ∈ Submodule.span (RatFunc ℂ) (S : Set Γ.FuncField)) ?_ ?_ ?_ ?_ x hx
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      have hsmul : embT r * a = (invRatFuncHom r) • a := by
        change embT r * a = embT (invRatFuncHom (invRatFuncHom r)) * a
        rw [invRatFuncHom_involutive]
      change embT r * a ∈ _; rw [hsmul]; exact Submodule.smul_mem _ _ ha
  -- Equality of `finrank` over `algT` and `algTInv`.
  have hfinrank_eq : @Module.finrank (RatFunc ℂ) Γ.FuncField _ _ algTInv.toModule =
      @Module.finrank (RatFunc ℂ) Γ.FuncField _ _ algT.toModule := by
    have hbasis : ∃ (n : ℕ) (v : Fin n → Γ.FuncField),
        n = @Module.finrank (RatFunc ℂ) Γ.FuncField _ _ algT.toModule ∧
        (∀ c : Fin n → RatFunc ℂ, (∑ j, embT (c j) * v j = 0) → ∀ i, c i = 0) ∧
        (∀ x : Γ.FuncField, ∃ c : Fin n → RatFunc ℂ, x = ∑ j, embT (c j) * v j) := by
      letI : Algebra (RatFunc ℂ) Γ.FuncField := algT
      have _ : Module.Finite (RatFunc ℂ) Γ.FuncField := hfinT
      let b := Module.finBasis (RatFunc ℂ) Γ.FuncField
      refine ⟨Module.finrank (RatFunc ℂ) Γ.FuncField, b, rfl, ?_, ?_⟩
      · intro c hc i
        have hc' : ∑ j : Fin (Module.finrank (RatFunc ℂ) Γ.FuncField), c j • b j = 0 := hc
        exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c hc' i
      · intro x
        exact ⟨fun j => b.repr x j, (b.sum_repr x).symm⟩
    rcases hbasis with ⟨n, v, hn, hli₁, hsp₁⟩
    letI : Algebra (RatFunc ℂ) Γ.FuncField := algTInv
    have hli₂ : LinearIndependent (RatFunc ℂ) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ j : Fin n, embT (invRatFuncHom (c j)) * v j = 0 := by
        convert hc using 2 with j
      have h0 := hli₁ (fun j => invRatFuncHom (c j)) hc' i
      simpa [invRatFuncHom_involutive] using congrArg invRatFuncHom h0
    have hsp₂ : ⊤ ≤ Submodule.span (RatFunc ℂ) (Set.range v) := by
      intro x _
      obtain ⟨c, rfl⟩ := hsp₁ x
      refine Submodule.sum_mem _ fun j _ => ?_
      have hsm : embT (c j) * v j = (invRatFuncHom (c j)) • v j := by
        change embT (c j) * v j = embT (invRatFuncHom (invRatFuncHom (c j))) * v j
        rw [invRatFuncHom_involutive]
      rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let b₂ : Module.Basis (Fin n) (RatFunc ℂ) Γ.FuncField := Module.Basis.mk hli₂ hsp₂
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin, hn]
  -- Now work inside `O_t := integralClosure (Polynomial ℂ) Γ.FuncField` under `algPolyTInv`.
  letI : Algebra (Polynomial ℂ) Γ.FuncField := algPolyTInv
  letI : Algebra (RatFunc ℂ) Γ.FuncField := algTInv
  haveI : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField := hTowerPRF
  haveI : IsScalarTower ℂ (Polynomial ℂ) Γ.FuncField := hTowerC
  haveI : Module.Finite (RatFunc ℂ) Γ.FuncField := hfinTInv
  haveI : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  haveI : Algebra.IsSeparable (RatFunc ℂ) Γ.FuncField :=
    Algebra.IsSeparable.of_integral (RatFunc ℂ) Γ.FuncField
  let O_t := integralClosure (Polynomial ℂ) Γ.FuncField
  haveI : IsDedekindDomain O_t := integralClosure.isDedekindDomain (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField
  haveI : IsFractionRing O_t Γ.FuncField :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField O_t
  letI : Algebra ℂ O_t := RingHom.toAlgebra
    { toFun := fun c => ⟨algebraMap ℂ Γ.FuncField c, by
        change IsIntegral (Polynomial ℂ) (algebraMap ℂ Γ.FuncField c)
        rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField]
        exact isIntegral_algebraMap⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  haveI : IsScalarTower ℂ (Polynomial ℂ) O_t :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) Γ.FuncField c)
  haveI : IsScalarTower ℂ O_t Γ.FuncField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (Polynomial ℂ) O_t := IsIntegralClosure.isIntegral_algebra (Polynomial ℂ) Γ.FuncField
  haveI : Module.Finite (Polynomial ℂ) O_t :=
    IsIntegralClosure.finite (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField O_t
  haveI : Module.IsTorsionFree (Polynomial ℂ) O_t := by
    have hinj : Function.Injective (algebraMap (Polynomial ℂ) O_t) := fun p q hpq => by
      have h1 := congrArg (algebraMap O_t Γ.FuncField) hpq
      change polyTInv p = polyTInv q at h1
      have h2 : invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
          invRatFuncHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) := RingHom.injective embT h1
      have h3 := congrArg invRatFuncHom h2
      rw [invRatFuncHom_involutive, invRatFuncHom_involutive] at h3
      exact IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) h3
    have hnz : ∀ (p : Polynomial ℂ) (a : O_t), p • a = 0 → p = 0 ∨ a = 0 := fun p a hpa => by
      rw [Algebra.smul_def] at hpa
      rcases mul_eq_zero.mp hpa with hp | ha
      · left; exact hinj (hp.trans (map_zero _).symm)
      · right; exact ha
    exact Module.IsTorsionFree.of_smul_eq_zero hnz
  letI : Algebra (FractionRing (Polynomial ℂ)) (FractionRing O_t) :=
    FractionRing.liftAlgebra (Polynomial ℂ) (FractionRing O_t)
  haveI : CharZero (FractionRing (Polynomial ℂ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ)))
  haveI : Module.Finite (FractionRing (Polynomial ℂ)) (FractionRing O_t) :=
    Module.Finite.of_isLocalizedModule (nonZeroDivisors (Polynomial ℂ))
      (IsScalarTower.toAlgHom (Polynomial ℂ) O_t (FractionRing O_t)).toLinearMap
  haveI : Algebra.IsIntegral (FractionRing (Polynomial ℂ)) (FractionRing O_t) :=
    Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsSeparable (FractionRing (Polynomial ℂ)) (FractionRing O_t) :=
    Algebra.IsSeparable.of_integral _ _
  let x_t : O_t := algebraMap (Polynomial ℂ) O_t Polynomial.X
  have hx_t_val : algebraMap O_t Γ.FuncField x_t = t⁻¹ := by
    change polyTInv Polynomial.X = t⁻¹
    rw [hpolyTInv_eq]; simp
  have hx_t_ne : x_t ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap O_t Γ.FuncField) h0
    rw [hx_t_val, map_zero] at h1
    exact inv_ne_zero ht_ne h1
  obtain ⟨hsupp_O, hsum_O, _⟩ := finsum_placeOrderO_algebraMap (L := Γ.FuncField) (O := O_t) hx_t_ne
  -- Compute `Algebra.intNorm (Polynomial ℂ) O_t x_t = Polynomial.X ^ n`.
  have hintNorm_eq : Algebra.intNorm (Polynomial ℂ) O_t x_t =
      Polynomial.X ^ Module.finrank (RatFunc ℂ) Γ.FuncField := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [Algebra.algebraMap_intNorm (A := Polynomial ℂ) (B := O_t) (K := RatFunc ℂ) (L := Γ.FuncField) x_t]
    have h1 : algebraMap O_t Γ.FuncField x_t = algebraMap (RatFunc ℂ) Γ.FuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) := by
      change polyTInv Polynomial.X = embTInv (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X); rfl
    rw [h1, Algebra.norm_algebraMap, map_pow]
  have hdeg_norm : (Algebra.intNorm (Polynomial ℂ) O_t x_t).natDegree = Module.finrank (RatFunc ℂ) Γ.FuncField := by
    rw [hintNorm_eq, Polynomial.natDegree_X_pow]
  rw [hdeg_norm] at hsum_O
  -- Step 3: Map each pole `w : ProjPlace Γ` of `t` into `HeightOneSpectrum O_t`.
  obtain ⟨hsupp_t, _, _⟩ := projPlace_sum_order_eq_zero Γ ht_ne
  have hsupp_pole : (Function.support (fun v : ProjPlace Γ => poleOrd Γ v t)).Finite := by
    refine hsupp_t.subset fun v hv => ?_
    rw [Function.mem_support] at hv ⊢
    intro h0; apply hv; simp [poleOrd, h0]
  have h_ord_nonneg_Ot : ∀ (w : ProjPlace Γ), 0 < poleOrd Γ w t → ∀ a : O_t,
      (0 : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField a)).orderTop := by
    intro w hw a
    have ht_inv_pos : (0 : WithTop ℤ) ≤ (projEmbed Γ w t⁻¹).orderTop := by
      have h1 := projEmbed_orderTop_eq_placeOrder Γ w ht_ne
      have h2 := projEmbed_orderTop_eq_placeOrder Γ w (inv_ne_zero ht_ne)
      have hmul := congrArg HahnSeries.orderTop (map_mul (projEmbed Γ w) t t⁻¹)
      rw [mul_inv_cancel₀ ht_ne, map_one, HahnSeries.orderTop_one, SmoothCurveModel.orderTop_mul_eq, h1, h2, ← WithTop.coe_add] at hmul
      have hsum0 : placeOrder Γ w t + placeOrder Γ w t⁻¹ = 0 := WithTop.coe_injective hmul.symm
      rw [h2]
      exact WithTop.coe_le_coe.mpr (by unfold poleOrd at hw; omega)
    have ha_int : @IsIntegral (Polynomial ℂ) Γ.FuncField _ _ (Polynomial.aeval t⁻¹).toRingHom.toAlgebra a.1 := by
      have ha2 : @IsIntegral (Polynomial ℂ) Γ.FuncField _ _ algPolyTInv a.1 := a.2
      rwa [show algPolyTInv = (Polynomial.aeval t⁻¹).toRingHom.toAlgebra by
        dsimp only [algPolyTInv]; rw [hpolyTInv_eq]] at ha2
    exact orderTop_nonneg_of_isIntegral_aeval Γ ht_inv_pos ha_int
  let mapIdeal : ∀ w : ProjPlace Γ, 0 < poleOrd Γ w t → Ideal O_t := fun w hw =>
    { carrier := { a : O_t | ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField a)).orderTop }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (a.1 + b.1)).orderTop
        rw [map_add]
        exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
      smul_mem' := fun c {a} ha => by
        change ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField (c * a))).orderTop
        rw [map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq]
        calc ((1 : ℤ) : WithTop ℤ) = 0 + 1 := (zero_add _).symm
          _ ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField c)).orderTop +
              (projEmbed Γ w (algebraMap O_t Γ.FuncField a)).orderTop :=
            add_le_add (h_ord_nonneg_Ot w hw c) ha }
  let mapPlace : ∀ w : ProjPlace Γ, 0 < poleOrd Γ w t → HeightOneSpectrum O_t := fun w hw =>
    { asIdeal := mapIdeal w hw
      isPrime := by
        constructor
        · intro htop
          have h1 : (1 : O_t) ∈ mapIdeal w hw := by rw [htop]; trivial
          change ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField 1)).orderTop at h1
          rw [map_one, map_one, HahnSeries.orderTop_one] at h1
          have h10 : (1 : ℤ) ≤ 0 := WithTop.coe_le_coe.mp h1
          omega
        · intro a b hab
          by_contra hnot
          push Not at hnot
          have ha_ne : a ≠ 0 := fun h0 => hnot.1 (by simp [h0])
          have hb_ne : b ≠ 0 := fun h0 => hnot.2 (by simp [h0])
          have haL : algebraMap O_t Γ.FuncField a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O_t Γ.FuncField)).mpr ha_ne
          have hbL : algebraMap O_t Γ.FuncField b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O_t Γ.FuncField)).mpr hb_ne
          have ha0 : placeOrder Γ w (algebraMap O_t Γ.FuncField a) = 0 := by
            have hge := h_ord_nonneg_Ot w hw a
            rw [projEmbed_orderTop_eq_placeOrder Γ w haL] at hge
            have hlt : ¬ ((1 : ℤ) : WithTop ℤ) ≤ (placeOrder Γ w (algebraMap O_t Γ.FuncField a) : WithTop ℤ) := by
              rw [← projEmbed_orderTop_eq_placeOrder Γ w haL]; exact hnot.1
            have h1 := WithTop.coe_le_coe.mp hge
            have h2 : ¬ (1 : ℤ) ≤ placeOrder Γ w (algebraMap O_t Γ.FuncField a) := fun h => hlt (WithTop.coe_le_coe.mpr h)
            omega
          have hb0 : placeOrder Γ w (algebraMap O_t Γ.FuncField b) = 0 := by
            have hge := h_ord_nonneg_Ot w hw b
            rw [projEmbed_orderTop_eq_placeOrder Γ w hbL] at hge
            have hlt : ¬ ((1 : ℤ) : WithTop ℤ) ≤ (placeOrder Γ w (algebraMap O_t Γ.FuncField b) : WithTop ℤ) := by
              rw [← projEmbed_orderTop_eq_placeOrder Γ w hbL]; exact hnot.2
            have h1 := WithTop.coe_le_coe.mp hge
            have h2 : ¬ (1 : ℤ) ≤ placeOrder Γ w (algebraMap O_t Γ.FuncField b) := fun h => hlt (WithTop.coe_le_coe.mpr h)
            omega
          have hab' : ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField (a * b))).orderTop := hab
          rw [map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq,
            projEmbed_orderTop_eq_placeOrder Γ w haL, projEmbed_orderTop_eq_placeOrder Γ w hbL,
            ha0, hb0, ← WithTop.coe_add, add_zero] at hab'
          have h10 : (1 : ℤ) ≤ 0 := WithTop.coe_le_coe.mp hab'
          omega
      ne_bot := by
        intro hbot
        have hx_mem : x_t ∈ mapIdeal w hw := by
          change ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w (algebraMap O_t Γ.FuncField x_t)).orderTop
          rw [hx_t_val]
          have h1 := projEmbed_orderTop_eq_placeOrder Γ w ht_ne
          have h2 := projEmbed_orderTop_eq_placeOrder Γ w (inv_ne_zero ht_ne)
          have hmul := congrArg HahnSeries.orderTop (map_mul (projEmbed Γ w) t t⁻¹)
          rw [mul_inv_cancel₀ ht_ne, map_one, HahnSeries.orderTop_one, SmoothCurveModel.orderTop_mul_eq, h1, h2, ← WithTop.coe_add] at hmul
          have hsum0 : placeOrder Γ w t + placeOrder Γ w t⁻¹ = 0 := WithTop.coe_injective hmul.symm
          rw [h2, WithTop.coe_le_coe]
          unfold poleOrd at hw; omega
        have hx_in : x_t ∈ (⊥ : Ideal O_t) := hbot ▸ hx_mem
        rw [Ideal.mem_bot] at hx_in
        exact hx_t_ne hx_in }
  -- Step 4: Show `mapPlace w hw` has the exact same nonnegativity predicate as `w`.
  have hiff_map : ∀ (w : ProjPlace Γ) (hw : 0 < poleOrd Γ w t) (f : Γ.FuncField),
      (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O_t) (mapPlace w hw) f).orderTop ↔
      (0 : WithTop ℤ) ≤ (projEmbed Γ w f).orderTop := by
    intro w hw f
    rw [placeEmbed_orderTop_nonneg_iff]
    constructor
    · intro hv
      obtain ⟨n, d, hnd⟩ := (mapPlace w hw).exists_primeCompl_mul_eq_of_integer f hv
      have hd_not : (d : O_t) ∉ (mapPlace w hw).asIdeal := d.2
      have hd_ne : (d : O_t) ≠ 0 := fun h0 => hd_not (h0 ▸ Submodule.zero_mem _)
      have hdL_ne : algebraMap O_t Γ.FuncField d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O_t Γ.FuncField)).mpr hd_ne
      have hd_ord0 : (projEmbed Γ w (algebraMap O_t Γ.FuncField d)).orderTop = (0 : WithTop ℤ) := by
        have hge := h_ord_nonneg_Ot w hw d
        rw [projEmbed_orderTop_eq_placeOrder Γ w hdL_ne] at hge ⊢
        have h1 := WithTop.coe_le_coe.mp hge
        have h2 : ¬ (1 : ℤ) ≤ placeOrder Γ w (algebraMap O_t Γ.FuncField d) := fun h =>
          hd_not (by change ((1 : ℤ) : WithTop ℤ) ≤ _; rw [projEmbed_orderTop_eq_placeOrder Γ w hdL_ne]; exact WithTop.coe_le_coe.mpr h)
        congr 1; omega
      have hmul := congrArg (fun x => (projEmbed Γ w x).orderTop) hnd
      rw [map_mul, SmoothCurveModel.orderTop_mul_eq, hd_ord0, add_zero] at hmul
      rw [hmul]
      exact h_ord_nonneg_Ot w hw n
    · intro hge
      by_contra hgt
      have hlt_inv : (mapPlace w hw).valuation Γ.FuncField f⁻¹ < 1 := by
        have hf_ne : f ≠ 0 := fun h0 => hgt (by simp [h0])
        have hfv_ne : (mapPlace w hw).valuation Γ.FuncField f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf_ne
        rw [map_inv₀]
        by_contra hge_inv
        have h1 : (mapPlace w hw).valuation Γ.FuncField f * ((mapPlace w hw).valuation Γ.FuncField f)⁻¹ = 1 :=
          mul_inv_cancel₀ hfv_ne
        have hgt1 : 1 < (mapPlace w hw).valuation Γ.FuncField f * ((mapPlace w hw).valuation Γ.FuncField f)⁻¹ := by
          have hgt' : 1 < (mapPlace w hw).valuation Γ.FuncField f := lt_of_not_ge hgt
          have hge' : 1 ≤ ((mapPlace w hw).valuation Γ.FuncField f)⁻¹ := le_of_not_gt hge_inv
          calc (1 : WithZero (Multiplicative ℤ)) = 1 * 1 := (one_mul 1).symm
            _ < (mapPlace w hw).valuation Γ.FuncField f * 1 := by simpa using hgt'
            _ ≤ (mapPlace w hw).valuation Γ.FuncField f * ((mapPlace w hw).valuation Γ.FuncField f)⁻¹ :=
                mul_le_mul_of_nonneg_left hge' zero_le
        rw [h1] at hgt1; exact lt_irrefl 1 hgt1
      obtain ⟨n, d, hnd⟩ := (mapPlace w hw).exists_primeCompl_mul_eq_of_integer f⁻¹ hlt_inv.le
      have hd_not : (d : O_t) ∉ (mapPlace w hw).asIdeal := d.2
      have hd_ne : (d : O_t) ≠ 0 := fun h0 => hd_not (h0 ▸ Submodule.zero_mem _)
      have hdL_ne : algebraMap O_t Γ.FuncField d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O_t Γ.FuncField)).mpr hd_ne
      have hd_val : (mapPlace w hw).valuation Γ.FuncField (algebraMap O_t Γ.FuncField d) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hd_not
      have hn_mem : n ∈ (mapPlace w hw).asIdeal := by
        rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := Γ.FuncField)]
        change (mapPlace w hw).valuation Γ.FuncField (algebraMap O_t Γ.FuncField n) < 1
        rw [← hnd, map_mul, hd_val, mul_one]
        exact hlt_inv
      have hf_ne : f ≠ 0 := fun h0 => hgt (by simp [h0])
      have hd_ord0 : (projEmbed Γ w (algebraMap O_t Γ.FuncField d)).orderTop = (0 : WithTop ℤ) := by
        have hge' := h_ord_nonneg_Ot w hw d
        rw [projEmbed_orderTop_eq_placeOrder Γ w hdL_ne] at hge' ⊢
        have h1 := WithTop.coe_le_coe.mp hge'
        have h2 : ¬ (1 : ℤ) ≤ placeOrder Γ w (algebraMap O_t Γ.FuncField d) := fun h =>
          hd_not (by change ((1 : ℤ) : WithTop ℤ) ≤ _; rw [projEmbed_orderTop_eq_placeOrder Γ w hdL_ne]; exact WithTop.coe_le_coe.mpr h)
        congr 1; omega
      have hmul := congrArg (fun x => (projEmbed Γ w x).orderTop) hnd
      rw [map_mul, SmoothCurveModel.orderTop_mul_eq, hd_ord0, add_zero] at hmul
      have hinv_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ (projEmbed Γ w f⁻¹).orderTop := by
        rw [hmul]; exact hn_mem
      have h1_ord : (0 : WithTop ℤ) = (projEmbed Γ w f).orderTop + (projEmbed Γ w f⁻¹).orderTop := by
        rw [← SmoothCurveModel.orderTop_mul_eq, ← map_mul, mul_inv_cancel₀ hf_ne, map_one, HahnSeries.orderTop_one]
      have hcontr : ((1 : ℤ) : WithTop ℤ) ≤ (0 : WithTop ℤ) := by
        rw [h1_ord]
        calc ((1 : ℤ) : WithTop ℤ) = 0 + 1 := (zero_add _).symm
          _ ≤ (projEmbed Γ w f).orderTop + (projEmbed Γ w f⁻¹).orderTop := add_le_add hge hinv_ge1
      have h10 : (1 : ℤ) ≤ 0 := WithTop.coe_le_coe.mp hcontr
      omega
  -- Step 5: Sum over `S = hsupp_pole.toFinset`, inject into `HeightOneSpectrum O_t`, and conclude!
  refine ⟨hfinT, hsupp_pole, ?_⟩
  rw [← hfinrank_eq]
  have hsum_le : ((∑ᶠ v : ProjPlace Γ, poleOrd Γ v t : ℕ) : ℤ) ≤
      (∑ᶠ u : HeightOneSpectrum O_t, placeOrderO Γ.FuncField u (algebraMap O_t Γ.FuncField x_t)) := by
    let S : Finset (ProjPlace Γ) := hsupp_pole.toFinset
    rw [finsum_eq_sum_of_support_subset (fun v => poleOrd Γ v t) (s := S)
      (fun v hv => Finset.mem_coe.mpr (hsupp_pole.mem_toFinset.mpr hv))]
    let T : Finset (HeightOneSpectrum O_t) :=
      S.attach.image (fun w => mapPlace w.1 (Nat.pos_of_ne_zero (hsupp_pole.mem_toFinset.mp w.2)))
    have hT_sub : T ⊆ hsupp_O.toFinset := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨w, hw⟩, _, rfl⟩
      have hw_pos : 0 < poleOrd Γ w t := Nat.pos_of_ne_zero (hsupp_pole.mem_toFinset.mp hw)
      rw [hsupp_O.mem_toFinset, Function.mem_support,
        placeOrderO_eq_placeOrder_of_orderTop_nonneg_iff Γ _ w (hiff_map w hw_pos), hx_t_val]
      have h1 := projEmbed_orderTop_eq_placeOrder Γ w ht_ne
      have h2 := projEmbed_orderTop_eq_placeOrder Γ w (inv_ne_zero ht_ne)
      have hmul := congrArg HahnSeries.orderTop (map_mul (projEmbed Γ w) t t⁻¹)
      rw [mul_inv_cancel₀ ht_ne, map_one, HahnSeries.orderTop_one, SmoothCurveModel.orderTop_mul_eq, h1, h2, ← WithTop.coe_add] at hmul
      have hsum0 : placeOrder Γ w t + placeOrder Γ w t⁻¹ = 0 := WithTop.coe_injective hmul.symm
      unfold poleOrd at hw_pos; omega
    rw [finsum_eq_sum_of_support_subset _ (s := hsupp_O.toFinset)
      (fun u hu => Finset.mem_coe.mpr (hsupp_O.mem_toFinset.mpr hu))]
    have hsum_T : ((∑ v ∈ S, poleOrd Γ v t : ℕ) : ℤ) =
        ∑ u ∈ T, placeOrderO Γ.FuncField u (algebraMap O_t Γ.FuncField x_t) := by
      rw [Nat.cast_sum, ← Finset.sum_attach S]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun ⟨w, hw⟩ _ => ?_
        have hw_pos : 0 < poleOrd Γ w t := Nat.pos_of_ne_zero (hsupp_pole.mem_toFinset.mp hw)
        rw [placeOrderO_eq_placeOrder_of_orderTop_nonneg_iff Γ _ w (hiff_map w hw_pos), hx_t_val]
        have h1 := projEmbed_orderTop_eq_placeOrder Γ w ht_ne
        have h2 := projEmbed_orderTop_eq_placeOrder Γ w (inv_ne_zero ht_ne)
        have hmul := congrArg HahnSeries.orderTop (map_mul (projEmbed Γ w) t t⁻¹)
        rw [mul_inv_cancel₀ ht_ne, map_one, HahnSeries.orderTop_one, SmoothCurveModel.orderTop_mul_eq, h1, h2, ← WithTop.coe_add] at hmul
        have hsum0 : placeOrder Γ w t + placeOrder Γ w t⁻¹ = 0 := WithTop.coe_injective hmul.symm
        dsimp only; unfold poleOrd at hw_pos ⊢; omega
      · intro ⟨w₁, hw₁⟩ _ ⟨w₂, hw₂⟩ _ heq
        apply Subtype.ext
        apply projPlace_eq_of_orderTop_nonneg_iff Γ
        intro f
        have h1 := hiff_map w₁ (Nat.pos_of_ne_zero (hsupp_pole.mem_toFinset.mp hw₁)) f
        have h2 := hiff_map w₂ (Nat.pos_of_ne_zero (hsupp_pole.mem_toFinset.mp hw₂)) f
        dsimp only at heq ⊢
        rw [heq] at h1
        exact h1.symm.trans h2
    rw [hsum_T]
    refine Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun u _ _ => ?_
    have hge : (0 : WithTop ℤ) ≤ (placeEmbed Γ.FuncField (O := O_t) u (algebraMap O_t Γ.FuncField x_t)).orderTop := by
      rw [placeEmbed_orderTop_nonneg_iff, HeightOneSpectrum.valuation_of_algebraMap]
      exact u.intValuation_le_one x_t
    have hne : (placeEmbed Γ.FuncField (O := O_t) u (algebraMap O_t Γ.FuncField x_t)).orderTop ≠ ⊤ :=
      HahnSeries.orderTop_ne_top.mpr ((map_ne_zero_iff _ (RingHom.injective _)).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective O_t Γ.FuncField)).mpr hx_t_ne))
    unfold placeOrderO
    cases h : (placeEmbed Γ.FuncField (O := O_t) u (algebraMap O_t Γ.FuncField x_t)).orderTop with
    | top => exact absurd h hne
    | coe k =>
      rw [h] at hge
      exact WithTop.coe_le_coe.mp hge
  rw [hsum_O] at hsum_le
  exact_mod_cast hsum_le

/-- The `d`-fold product span `V_d ⊆ Γ.FuncField` of a tuple `s : Fin (M' + 1) → Γ.FuncField`. -/
def prodSpan {M' : ℕ} (s : Fin (M' + 1) → Γ.FuncField) (d : ℕ) : Submodule ℂ Γ.FuncField :=
  Submodule.span ℂ { x : Γ.FuncField | ∃ f : Fin d → Fin (M' + 1), x = ∏ k : Fin d, s (f k) }

/-- Effective pole divisor `D_s : ProjPlace Γ →₀ ℕ` of a tuple `s : Fin (M' + 1) → Γ.FuncField`. -/
def tuplePoleDivisor {M' : ℕ} (s : Fin (M' + 1) → Γ.FuncField) : ProjPlace Γ →₀ ℕ :=
  Finsupp.onFinset
    ((Set.finite_iUnion fun i : Fin (M' + 1) =>
      show (Function.support (fun v : ProjPlace Γ => poleOrd Γ v (s i))).Finite from by
        by_cases hsi : s i = 0
        · simp [hsi, poleOrd, placeOrder]
        · exact (projPlace_sum_order_eq_zero Γ hsi).1.subset fun v hv => by
            rw [Function.mem_support] at hv ⊢
            intro h0; apply hv; simp [poleOrd, h0]).toFinset)
    (fun v => Finset.univ.sup fun i : Fin (M' + 1) => poleOrd Γ v (s i))
    (fun v hv => by
      rw [Set.Finite.mem_toFinset, Set.mem_iUnion]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : Fin (M' + 1) => poleOrd Γ v (s i))
      exact ⟨i, by rw [Function.mem_support, ← hi]; exact hv⟩)

lemma tuplePoleDivisor_apply {M' : ℕ} (s : Fin (M' + 1) → Γ.FuncField) (v : ProjPlace Γ) :
    tuplePoleDivisor Γ s v = Finset.univ.sup fun i : Fin (M' + 1) => poleOrd Γ v (s i) := rfl

lemma prodSpan_le_riemannRochSpace {M' : ℕ} (s : Fin (M' + 1) → Γ.FuncField) (d : ℕ) :
    prodSpan Γ s d ≤ riemannRochSpace Γ (d • tuplePoleDivisor Γ s) := by
  rw [prodSpan, Submodule.span_le]
  rintro _ ⟨f, rfl⟩ v
  change ((-( (d * tuplePoleDivisor Γ s v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (∏ k : Fin d, s (f k))).orderTop
  rw [map_prod]
  have hgen : ∀ S : Finset (Fin d),
      ((-( (S.card * tuplePoleDivisor Γ s v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (∏ k ∈ S, projEmbed Γ v (s (f k))).orderTop := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, SmoothCurveModel.orderTop_mul_eq]
      have ha_le : ((-(tuplePoleDivisor Γ s v : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (s (f a))).orderTop := by
        have h1 := neg_poleOrd_le_orderTop Γ v (s (f a))
        have h2 : poleOrd Γ v (s (f a)) ≤ tuplePoleDivisor Γ s v :=
          Finset.le_sup (f := fun i => poleOrd Γ v (s i)) (Finset.mem_univ (f a))
        exact le_trans (WithTop.coe_le_coe.mpr (by omega)) h1
      have hadd_eq : ((-( ((S.card + 1) * tuplePoleDivisor Γ s v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
          ((-(tuplePoleDivisor Γ s v : ℤ) : ℤ) : WithTop ℤ) +
          ((-( (S.card * tuplePoleDivisor Γ s v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
      rw [hadd_eq]
      exact add_le_add ha_le ih
  simpa using hgen Finset.univ

/-- **Graded Span Lower Bound (`span_prod_finrank_ge`):**
For any tuple `s : Fin (M' + 1) → Γ.FuncField` with `s i₀ = 1` whose `ℂ`-subalgebra has fraction
field `Γ.FuncField`, there exists `C : ℕ` such that for all `d : ℕ`,
`d * (∑ v ∈ (tuplePoleDivisor Γ s).support, tuplePoleDivisor Γ s v) ≤ Module.finrank ℂ (prodSpan Γ s d) + C`. -/
theorem span_prod_finrank_ge {M' : ℕ} (s : Fin (M' + 1) → Γ.FuncField)
    (i₀ : Fin (M' + 1)) (hs₀ : s i₀ = 1)
    (hfrac : ∀ f : Γ.FuncField, ∃ a b : Γ.FuncField,
      a ∈ Algebra.adjoin ℂ (Set.range s) ∧ b ∈ Algebra.adjoin ℂ (Set.range s) ∧ b ≠ 0 ∧ f = a / b) :
    ∃ C : ℕ, ∀ d : ℕ,
      d * (∑ v ∈ (tuplePoleDivisor Γ s).support, tuplePoleDivisor Γ s v) ≤
        Module.finrank ℂ (prodSpan Γ s d) + C := by
  let D := tuplePoleDivisor Γ s
  by_cases hD_empty : D.support = ∅
  · exact ⟨0, fun d => by change d * ∑ v ∈ D.support, D v ≤ _; simp [hD_empty]⟩
  have hD_nonempty : D.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD_empty
  -- Find a generic `ℂ`-linear combination `t = ∑ i, c i • s i` with `poleOrd Γ v t = D v` for all `v`.
  let kerAt : ProjPlace Γ → Submodule ℂ (Fin (M' + 1) → ℂ) := fun v =>
    LinearMap.ker
      ({ toFun := fun c => (projEmbed Γ v (∑ i : Fin (M' + 1), c i • s i)).coeff (-(D v : ℤ))
         map_add' := fun c₁ c₂ => by
           have hsum : ∑ i : Fin (M' + 1), (c₁ + c₂) i • s i =
               (∑ i, c₁ i • s i) + ∑ i, c₂ i • s i := by
             rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [add_smul]
           rw [hsum, map_add, HahnSeries.coeff_add]
         map_smul' := fun a c => by
           have hsum : ∑ i : Fin (M' + 1), (a • c) i • s i = a • ∑ i, c i • s i := by
             rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
           change (projEmbed Γ v (∑ i : Fin (M' + 1), (a • c) i • s i)).coeff (-(D v : ℤ)) =
             a * (projEmbed Γ v (∑ i : Fin (M' + 1), c i • s i)).coeff (-(D v : ℤ))
           rw [hsum, Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_C_laurent_eq,
             HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] } :
        (Fin (M' + 1) → ℂ) →ₗ[ℂ] ℂ)
  have hproper : ∀ W ∈ D.support.image kerAt, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨v, hv, rfl⟩
    have hDv_pos : 0 < D v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    obtain ⟨i_v, _, hi_v⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i : Fin (M' + 1) => poleOrd Γ v (s i))
    have hsi_ne : s i_v ≠ 0 := by
      intro h0; rw [h0, poleOrd, placeOrder, map_zero, HahnSeries.orderTop_zero] at hi_v
      simp [D, tuplePoleDivisor_apply, hi_v] at hDv_pos
    have hord_eq : (projEmbed Γ v (s i_v)).orderTop = ((-(D v : ℤ) : ℤ) : WithTop ℤ) := by
      rw [projEmbed_orderTop_eq_placeOrder Γ v hsi_ne]
      congr 1
      have h1 : D v = poleOrd Γ v (s i_v) := hi_v
      unfold poleOrd at h1; omega
    have hcoeff_ne : (projEmbed Γ v (s i_v)).coeff (-(D v : ℤ)) ≠ 0 := by
      intro h0
      have hge : (((-(D v : ℤ) + 1 : ℤ) : WithTop ℤ)) ≤ (projEmbed Γ v (s i_v)).orderTop := by
        rw [HahnSeries.le_orderTop_iff_forall]
        intro n hn
        have hn_lt : n < -(D v : ℤ) + 1 := WithTop.coe_lt_coe.mp hn
        rcases lt_or_eq_of_le (show n ≤ -(D v : ℤ) by omega) with hlt | rfl
        · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hord_eq]; exact WithTop.coe_lt_coe.mpr hlt)
        · exact h0
      rw [hord_eq, WithTop.coe_le_coe] at hge; omega
    intro htop
    let e_iv : Fin (M' + 1) → ℂ := fun i => if i = i_v then 1 else 0
    have hmem : e_iv ∈ kerAt v := by rw [htop]; trivial
    have hsum_e : ∑ i : Fin (M' + 1), e_iv i • s i = s i_v := by
      rw [Finset.sum_eq_single i_v]
      · simp [e_iv]
      · intro i _ hi; simp [e_iv, hi]
      · intro hnot; exact absurd (Finset.mem_univ i_v) hnot
    change (projEmbed Γ v (∑ i : Fin (M' + 1), e_iv i • s i)).coeff (-(D v : ℤ)) = 0 at hmem
    rw [hsum_e] at hmem
    exact hcoeff_ne hmem
  obtain ⟨c_gen, hc_gen⟩ := exists_notMem_iUnion_of_infinite (D.support.image kerAt) hproper
  let t : Γ.FuncField := ∑ i : Fin (M' + 1), c_gen i • s i
  have ht_mem_V1 : t ∈ prodSpan Γ s 1 := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨fun _ => i, by simp⟩
  have ht_pole : ∀ v : ProjPlace Γ, poleOrd Γ v t = D v := by
    intro v
    have hle : poleOrd Γ v t ≤ D v := by
      have h1 : t ∈ riemannRochSpace Γ (1 • D) := prodSpan_le_riemannRochSpace Γ s 1 ht_mem_V1
      exact poleOrd_le_of_neg_le_orderTop Γ v (by simpa using h1 v)
    by_cases hv : v ∈ D.support
    · have hc_ne : (projEmbed Γ v t).coeff (-(D v : ℤ)) ≠ 0 :=
        hc_gen (kerAt v) (Finset.mem_image_of_mem kerAt hv)
      have hord_le : (projEmbed Γ v t).orderTop ≤ ((-(D v : ℤ) : ℤ) : WithTop ℤ) :=
        HahnSeries.orderTop_le_of_coeff_ne_zero hc_ne
      have ht_ne : t ≠ 0 := by intro h0; simp [h0] at hc_ne
      rw [projEmbed_orderTop_eq_placeOrder Γ v ht_ne, WithTop.coe_le_coe] at hord_le
      have hge : D v ≤ poleOrd Γ v t := by unfold poleOrd; omega
      exact le_antisymm hle hge
    · have hDv0 : D v = 0 := Finsupp.notMem_support_iff.mp hv
      omega
  have hpole_t : ∃ v₀ : ProjPlace Γ, 0 < poleOrd Γ v₀ t := by
    rcases hD_nonempty with ⟨v₀, hv₀⟩
    exact ⟨v₀, by rw [ht_pole v₀]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀)⟩
  letI : Algebra (RatFunc ℂ) Γ.FuncField :=
    (IsFractionRing.lift (A := Polynomial ℂ) (K := RatFunc ℂ) (g := (Polynomial.aeval t).toRingHom) (aeval_injective_of_exists_pole Γ hpole_t)).toAlgebra
  obtain ⟨hfinT, hsupp_t, hdeg_le_n⟩ := sum_poleOrd_le_finrank_ratFunc Γ hpole_t
  haveI : Module.Finite (RatFunc ℂ) Γ.FuncField := hfinT
  set n := Module.finrank (RatFunc ℂ) Γ.FuncField
  have hdegD_le_n : (∑ v ∈ D.support, D v) ≤ n := by
    have heq : (∑ v ∈ D.support, D v) = ∑ᶠ v : ProjPlace Γ, poleOrd Γ v t := by
      simp_rw [ht_pole]
      rw [finsum_eq_sum_of_support_subset (fun v => D v) (s := D.support) (fun v hv => by simpa using hv)]
    rwa [heq]
  -- Extract a `RatFunc ℂ`-basis `b : Fin n → Γ.FuncField`, clear denominators into `Algebra.adjoin ℂ (Set.range s)`.
  let b := Module.finBasis (RatFunc ℂ) Γ.FuncField
  have hfrac_b : ∀ j : Fin n, ∃ a q : Γ.FuncField,
      a ∈ Algebra.adjoin ℂ (Set.range s) ∧ q ∈ Algebra.adjoin ℂ (Set.range s) ∧ q ≠ 0 ∧ b j = a / q :=
    fun j => hfrac (b j)
  choose a_b q_b ha_b hq_b hq_ne hb_eq using hfrac_b
  let h_denom : Γ.FuncField := ∏ j : Fin n, q_b j
  have hh_ne : h_denom ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hq_ne j
  have hhb_mem : ∀ j : Fin n, h_denom * b j ∈ Algebra.adjoin ℂ (Set.range s) := by
    intro j
    have hsplit : h_denom = q_b j * ∏ k ∈ Finset.univ.erase j, q_b k :=
      (Finset.mul_prod_erase Finset.univ q_b (Finset.mem_univ j)).symm
    rw [hsplit, hb_eq j]
    have heq : q_b j * (∏ k ∈ Finset.univ.erase j, q_b k) * (a_b j / q_b j) =
        a_b j * ∏ k ∈ Finset.univ.erase j, q_b k := by field_simp [hq_ne j]
    rw [heq]
    exact Subalgebra.mul_mem _ (ha_b j) (Subalgebra.prod_mem _ fun k _ => hq_b k)
  -- Helper: `prodSpan Γ s d₁ ≤ prodSpan Γ s d₂` when `d₁ ≤ d₂` (using `s i₀ = 1`) and `prodSpan` is multiplicative.
  have hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → prodSpan Γ s d₁ ≤ prodSpan Γ s d₂ := by
    intro d₁ d₂ h12
    rw [prodSpan, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    refine Submodule.subset_span ⟨fun k : Fin d₂ => if hk : k.1 < d₁ then f ⟨k.1, hk⟩ else i₀, ?_⟩
    symm
    have hsplit : (∏ k : Fin d₂, s (if hk : k.1 < d₁ then f ⟨k.1, hk⟩ else i₀)) =
        (∏ k ∈ Finset.univ.filter (fun k : Fin d₂ => k.1 < d₁), s (if hk : k.1 < d₁ then f ⟨k.1, hk⟩ else i₀)) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin d₂ => ¬ k.1 < d₁), s (if hk : k.1 < d₁ then f ⟨k.1, hk⟩ else i₀)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin d₂ => k.1 < d₁) _).symm
    rw [hsplit]
    have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin d₂ => ¬ k.1 < d₁),
        s (if hk : k.1 < d₁ then f ⟨k.1, hk⟩ else i₀) = 1 :=
      Finset.prod_eq_one fun k hk => by simp [(Finset.mem_filter.mp hk).2, hs₀]
    rw [h2, mul_one]
    refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin d₁ → ℕ) h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 h12⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
  have hmul_span : ∀ {d₁ d₂ : ℕ} {x y : Γ.FuncField},
      x ∈ prodSpan Γ s d₁ → y ∈ prodSpan Γ s d₂ → x * y ∈ prodSpan Γ s (d₁ + d₂) := by
    intro d₁ d₂ x y hx hy
    refine Submodule.span_induction (p := fun x _ => x * y ∈ prodSpan Γ s (d₁ + d₂)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f₁, rfl⟩
      refine Submodule.span_induction (p := fun y _ => (∏ k : Fin d₁, s (f₁ k)) * y ∈ prodSpan Γ s (d₁ + d₂))
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨f₂, rfl⟩
        refine Submodule.subset_span ⟨fun k : Fin (d₁ + d₂) =>
          if hk : k.1 < d₁ then f₁ ⟨k.1, hk⟩ else f₂ ⟨k.1 - d₁, by omega⟩, ?_⟩
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => by simp [k.2]
        · refine Finset.prod_congr rfl fun k _ => by
            simp only [Fin.val_natAdd, show ¬ (d₁ + k.1 < d₁) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      · simp
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    · simp
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hadjoin_in_span : ∀ x ∈ Algebra.adjoin ℂ (Set.range s), ∃ d : ℕ, x ∈ prodSpan Γ s d := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨1, Submodule.subset_span ⟨fun _ => i, by simp⟩⟩
    · intro c
      refine ⟨0, ?_⟩
      have h1 : (1 : Γ.FuncField) ∈ prodSpan Γ s 0 :=
        Submodule.subset_span ⟨fun k => Fin.elim0 k, by simp⟩
      simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem (prodSpan Γ s 0) c h1
    · rintro a b _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
      exact ⟨max d₁ d₂, Submodule.add_mem _ (hmono (le_max_left _ _) hd₁) (hmono (le_max_right _ _) hd₂)⟩
    · rintro a b _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
      exact ⟨d₁ + d₂, hmul_span hd₁ hd₂⟩
  have hex_d : ∀ j : Fin n, ∃ d : ℕ, h_denom * b j ∈ prodSpan Γ s d :=
    fun j => hadjoin_in_span _ (hhb_mem j)
  choose d_b hd_b using hex_d
  let d₁ : ℕ := Finset.univ.sup d_b
  have hhb_d1 : ∀ j : Fin n, h_denom * b j ∈ prodSpan Γ s d₁ :=
    fun j => hmono (Finset.le_sup (f := d_b) (Finset.mem_univ j)) (hd_b j)
  have ht_pow : ∀ k : ℕ, t ^ k ∈ prodSpan Γ s k := by
    intro k
    induction k with
    | zero => exact Submodule.subset_span ⟨fun i => Fin.elim0 i, by simp⟩
    | succ k ihk =>
      rw [pow_succ]
      exact hmul_span ihk ht_mem_V1
  refine ⟨d₁ * n, fun d => ?_⟩
  by_cases hd : d < d₁
  · calc d * (∑ v ∈ D.support, D v)
        ≤ d * n := Nat.mul_le_mul_left d hdegD_le_n
      _ ≤ d₁ * n := Nat.mul_le_mul_right n (le_of_lt hd)
      _ ≤ Module.finrank ℂ (prodSpan Γ s d) + d₁ * n := Nat.le_add_left _ _
  · push Not at hd
    let K := d - d₁ + 1
    let fam : Fin K × Fin n → prodSpan Γ s d := fun p =>
      ⟨t ^ p.1.1 * (h_denom * b p.2),
        hmono (show p.1.1 + d₁ ≤ d by have := p.1.2; omega) (hmul_span (ht_pow p.1.1) (hhb_d1 p.2))⟩
    have hli : LinearIndependent ℂ fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have hsum0 : ∑ q : Fin K × Fin n, c q • (t ^ q.1.1 * (h_denom * b q.2)) = 0 := by
        have := congrArg Subtype.val hc
        simpa [fam] using this
      let P_j : Fin n → Polynomial ℂ := fun j =>
        ∑ k : Fin K, Polynomial.C (c (k, j)) * Polynomial.X ^ k.1
      have hcomb0 : ∑ j : Fin n, (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_j j)) • b j = 0 := by
        apply mul_left_cancel₀ hh_ne
        rw [mul_zero, Finset.mul_sum, ← hsum0]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hP_eval : algebraMap (RatFunc ℂ) Γ.FuncField (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_j j)) =
            ∑ k : Fin K, c (k, j) • t ^ k.1 := by
          change IsFractionRing.lift (A := Polynomial ℂ) (K := RatFunc ℂ) (g := (Polynomial.aeval t).toRingHom) (aeval_injective_of_exists_pole Γ hpole_t)
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_j j)) = _
          rw [IsFractionRing.lift_algebraMap]
          dsimp only [P_j]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by
            change Polynomial.aeval t (Polynomial.C (c (k, j)) * (Polynomial.X : Polynomial ℂ) ^ k.1) = _
            rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
        rw [Algebra.smul_def, hP_eval, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      have hP0 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_j p.2) = 0 :=
        (Fintype.linearIndependent_iff.mp b.linearIndependent)
          (fun j => algebraMap (Polynomial ℂ) (RatFunc ℂ) (P_j j)) hcomb0 p.2
      have hPj0 : P_j p.2 = 0 := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by simpa using hP0)
      have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff p.1.1) hPj0
      rw [Polynomial.coeff_zero] at hcoeff
      dsimp only [P_j] at hcoeff
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single p.1] at hcoeff
      · rw [Polynomial.coeff_C_mul_X_pow] at hcoeff
        simpa using hcoeff
      · intro k _ hk
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [show p.1.1 ≠ k.1 from fun h => hk (Fin.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ p.1) hnot
    have : Module.Finite ℂ (riemannRochSpace Γ (d • D)) := (riemannRochSpace_finrank_le Γ (d • D)).1
    have hfin_V : Module.Finite ℂ (prodSpan Γ s d) :=
      Module.Finite.of_injective (Submodule.inclusion (prodSpan_le_riemannRochSpace Γ s d))
        (Submodule.inclusion_injective _)
    have hcard_le : Fintype.card (Fin K × Fin n) ≤ Module.finrank ℂ (prodSpan Γ s d) :=
      hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard_le
    calc d * (∑ v ∈ D.support, D v)
        ≤ d * n := Nat.mul_le_mul_left d hdegD_le_n
      _ ≤ K * n + d₁ * n := by
          have : d ≤ K + d₁ := by dsimp [K]; omega
          calc d * n ≤ (K + d₁) * n := Nat.mul_le_mul_right n this
            _ = K * n + d₁ * n := Nat.add_mul K d₁ n
      _ ≤ Module.finrank ℂ (prodSpan Γ s d) + d₁ * n := Nat.add_le_add_right hcard_le _

end GradedSpanLowerBound

/-! ### Section 3: Curve Evaluation on `BihomRing ⧸ I_bihom` and Čech `H^0` Injection -/

section CurveEvalAndCechH0

variable {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

private lemma weightedSegreEmb_X_eq' {N k_seg : ℕ}
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
      xMonomial ℂ (weightedSegreEquiv N M_gen k_seg ν).1.1 *
        MvPolynomial.X (Sum.inr (weightedSegreEquiv N M_gen k_seg ν).2) := by
  simp [weightedSegreEmb, weightedSegreHom]

/-- Curve evaluation homomorphism `BihomRing M.N M_gen →ₐ[ℂ] Γ.FuncField` sending
`X_i ↦ Γ.toFuncField (M.basisSec i)` and `Y_r ↦ Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))`. -/
def evalCurve
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (l₀ : Fin (M_gen + 1)) (Γ : ConcreteCurveModel A_c B_c m) :
    BihomRing M.N M_gen →ₐ[ℂ] Γ.FuncField :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin (M.N + 1) => Γ.toFuncField (M.basisSec i))
    (fun r : Fin (M_gen + 1) =>
      Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))

lemma evalCurve_xEmbed
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (l₀ : Fin (M_gen + 1)) (Γ : ConcreteCurveModel A_c B_c m)
    (f : PolyRing ℂ M.N) :
    evalCurve M gens l₀ Γ (xEmbed M.N M_gen f) = Γ.toFuncField (M.phi f) := by
  have hcomp : (evalCurve M gens l₀ Γ).comp (xEmbed M.N M_gen) =
      (Γ.toFuncField).comp M.phi := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evalCurve, xEmbed, ConcreteProjectiveModel.phi]
  exact AlgHom.congr_fun hcomp f

/-- Substitution `BihomRing M.N M_gen →ₐ[ℂ] PolyRing ℂ M.N` sending `X_i ↦ X_i`, `Y_r ↦ gens r`. -/
def substGens (N : ℕ) (gens : Fin (M_gen + 1) → PolyRing ℂ N) :
    BihomRing N M_gen →ₐ[ℂ] PolyRing ℂ N :=
  MvPolynomial.aeval (Sum.elim (fun i : Fin (N + 1) => MvPolynomial.X i) gens)

lemma substGens_isHomogeneous {N k₀_gen d₁ d₂ : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    {F : BihomRing N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    (substGens N gens F).IsHomogeneous (d₁ + k₀_gen * d₂) := by
  rw [F.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  have hxy := hF (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hC : (substGens N gens (MvPolynomial.C (F.coeff e))).IsHomogeneous 0 := by
    simp [substGens]; exact MvPolynomial.isHomogeneous_C _ _
  have hsplit : (∏ x : Fin (N + 1) ⊕ Fin (M_gen + 1), substGens N gens (MvPolynomial.X x ^ e x)) =
      (∏ i : Fin (N + 1), MvPolynomial.X i ^ e (Sum.inl i)) *
      (∏ r : Fin (M_gen + 1), gens r ^ e (Sum.inr r)) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [substGens]
    · refine Finset.prod_congr rfl fun r _ => by simp [substGens]
  rw [hsplit]
  have hX : (∏ i : Fin (N + 1), (MvPolynomial.X i : PolyRing ℂ N) ^ e (Sum.inl i)).IsHomogeneous (xDeg e) := by
    have hgen : ∀ S : Finset (Fin (N + 1)),
        (∏ i ∈ S, (MvPolynomial.X i : PolyRing ℂ N) ^ e (Sum.inl i)).IsHomogeneous
          (∑ i ∈ S, e (Sum.inl i)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_h : ((MvPolynomial.X a : PolyRing ℂ N) ^ e (Sum.inl a)).IsHomogeneous (e (Sum.inl a)) := by
          simpa using (MvPolynomial.isHomogeneous_X ℂ a).pow (e (Sum.inl a))
        exact ha_h.mul ih
    exact hgen Finset.univ
  have hY : (∏ r : Fin (M_gen + 1), gens r ^ e (Sum.inr r)).IsHomogeneous (k₀_gen * yDeg e) := by
    have hgen : ∀ S : Finset (Fin (M_gen + 1)),
        (∏ r ∈ S, gens r ^ e (Sum.inr r)).IsHomogeneous
          (∑ r ∈ S, k₀_gen * e (Sum.inr r)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_h : (gens a ^ e (Sum.inr a)).IsHomogeneous (k₀_gen * e (Sum.inr a)) := by
          simpa [mul_comm] using (hgens_hom a).pow (e (Sum.inr a))
        exact ha_h.mul ih
    have h1 := hgen Finset.univ
    rwa [← Finset.mul_sum] at h1
  rw [hxy.1] at hX
  rw [hxy.2] at hY
  simpa [zero_add] using hC.mul (hX.mul hY)

lemma reesEvalHom_of_isBihomogeneous {N d₁ d₂ : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    {F : BihomRing N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    reesEvalHom gens F = Polynomial.C (substGens N gens F) * Polynomial.X ^ d₂ := by
  rw [F.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hxy := hF (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod]
  have hC1 : reesEvalHom gens (MvPolynomial.C (F.coeff e)) = Polynomial.C (MvPolynomial.C (F.coeff e)) := by
    simp [reesEvalHom]
  have hC2 : substGens N gens (MvPolynomial.C (F.coeff e)) = MvPolynomial.C (F.coeff e) := by
    simp [substGens]
  rw [hC1, hC2, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hX : (∏ i : Fin (N + 1), reesEvalHom gens (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i))) =
      Polynomial.C (∏ i : Fin (N + 1), substGens N gens (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp [reesEvalHom, substGens]
  have hY : (∏ r : Fin (M_gen + 1), reesEvalHom gens (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r))) =
      Polynomial.C (∏ r : Fin (M_gen + 1), substGens N gens (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r))) *
        Polynomial.X ^ yDeg e := by
    have h1 : ∀ r : Fin (M_gen + 1),
        reesEvalHom gens (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)) =
          Polynomial.C (gens r ^ e (Sum.inr r)) * Polynomial.X ^ e (Sum.inr r) := fun r => by
      rw [map_pow, reesEvalHom_X_inr, mul_pow, ← map_pow]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    refine Finset.prod_congr rfl fun r _ => by simp [substGens]
  rw [hX, hY, hxy.2, map_prod, map_prod]; ring

lemma sub_substGens_mem_reesBlowupIdeal {N d₁ d₂ : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (l₀ : Fin (M_gen + 1))
    {F : BihomRing N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    xEmbed N M_gen (gens l₀) ^ d₂ * F -
      xEmbed N M_gen (substGens N gens F) * (MvPolynomial.X (Sum.inr l₀) : BihomRing N M_gen) ^ d₂ ∈
        reesBlowupIdeal gens := by
  change reesEvalHom gens _ = 0
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, reesEvalHom_xEmbed, reesEvalHom_xEmbed,
    reesEvalHom_of_isBihomogeneous gens hF, reesEvalHom_X_inr, mul_pow]
  ring

lemma evalCurve_of_isBihomogeneous
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (l₀ : Fin (M_gen + 1)) (Γ : ConcreteCurveModel A_c B_c m)
    (hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0)
    {d₁ d₂ : ℕ} {F : BihomRing M.N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    evalCurve M gens l₀ Γ F =
      Γ.toFuncField (M.phi (substGens M.N gens F)) /
        (Γ.toFuncField (M.phi (gens l₀))) ^ d₂ := by
  have hmul : (Γ.toFuncField (M.phi (gens l₀))) ^ d₂ * evalCurve M gens l₀ Γ F =
      Γ.toFuncField (M.phi (substGens M.N gens F)) := by
    rw [F.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hxy := hF (MvPolynomial.mem_support_iff.mp he)
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod, map_prod]
    have hC1 : evalCurve M gens l₀ Γ (MvPolynomial.C (F.coeff e)) = algebraMap ℂ Γ.FuncField (F.coeff e) := by
      simp [evalCurve]
    have hC2 : Γ.toFuncField (M.phi (substGens M.N gens (MvPolynomial.C (F.coeff e)))) =
        algebraMap ℂ Γ.FuncField (F.coeff e) := by
      change (Γ.toFuncField.comp (M.phi.comp (substGens M.N gens))) (algebraMap ℂ (BihomRing M.N M_gen) (F.coeff e)) = _
      exact AlgHom.commutes _ (F.coeff e)
    rw [hC1, hC2, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hX : (∏ i : Fin (M.N + 1), evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i))) =
        ∏ i : Fin (M.N + 1), Γ.toFuncField (M.phi (substGens M.N gens (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i)))) := by
      refine Finset.prod_congr rfl fun i _ => by simp [evalCurve, substGens, ConcreteProjectiveModel.phi]
    have hY : (Γ.toFuncField (M.phi (gens l₀))) ^ d₂ *
        (∏ r : Fin (M_gen + 1), evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r))) =
        ∏ r : Fin (M_gen + 1), Γ.toFuncField (M.phi (substGens M.N gens (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)))) := by
      have h1 : ∀ r : Fin (M_gen + 1),
          evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)) =
            (Γ.toFuncField (M.phi (gens r))) ^ e (Sum.inr r) /
              (Γ.toFuncField (M.phi (gens l₀))) ^ e (Sum.inr r) := fun r => by
        simp [evalCurve, div_pow]
      simp_rw [h1]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      change (Γ.toFuncField (M.phi (gens l₀))) ^ d₂ *
        ((∏ r : Fin (M_gen + 1), Γ.toFuncField (M.phi (gens r)) ^ e (Sum.inr r)) /
          (Γ.toFuncField (M.phi (gens l₀))) ^ yDeg e) = _
      rw [hxy.2, mul_div_cancel₀ _ (pow_ne_zero d₂ hgl₀)]
      refine Finset.prod_congr rfl fun r _ => by simp [substGens]
    rw [hX]
    calc (Γ.toFuncField (M.phi (gens l₀))) ^ d₂ *
            (algebraMap ℂ Γ.FuncField (F.coeff e) *
              ((∏ i, Γ.toFuncField (M.phi (substGens M.N gens (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i))))) *
               (∏ r, evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)))))
        = algebraMap ℂ Γ.FuncField (F.coeff e) *
            ((∏ i, Γ.toFuncField (M.phi (substGens M.N gens (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i))))) *
             ((Γ.toFuncField (M.phi (gens l₀))) ^ d₂ *
               (∏ r, evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r))))) := by ring
      _ = _ := by rw [hY]
  exact eq_div_of_mul_eq (pow_ne_zero d₂ hgl₀) (by rw [mul_comm]; exact hmul)

/-- For any homogeneous `f : PolyRing ℂ M.N`, `Γ.toFuncField (M.phi f) = 0 ↔ f ∈ comap xEmbed I_bihom`
when `Γ.p = baseProjIdeal M I_bihom` and `X 0 ∉ comap xEmbed I_bihom`. -/
lemma toFuncField_phi_eq_zero_iff_mem_base
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (I_bihom : Ideal (BihomRing M.N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hI_X : baseModelIdeal M ≤ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    {d : ℕ} {f : PolyRing ℂ M.N} (hf : f.IsHomogeneous d) :
    Γ.toFuncField (M.phi f) = 0 ↔ f ∈ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom := by
  let I_base := Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  have hI_base_hom := comap_xEmbed_isGradedSubmodule I_bihom hI
  have hI_base_prime : I_base.IsPrime := Ideal.IsPrime.comap _
  have hzero_iff : Γ.toFuncField (M.phi f) = 0 ↔ M.phi f ∈ baseProjIdeal M I_bihom := by
    rw [← hΓp]
    change algebraMap (EllipticAffineRing ℂ A_c B_c m ⧸ Γ.p) Γ.FuncField (Ideal.Quotient.mk Γ.p (M.phi f)) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (EllipticAffineRing ℂ A_c B_c m ⧸ Γ.p) Γ.FuncField),
      Ideal.Quotient.eq_zero_iff_mem]
  rw [hzero_iff]
  constructor
  · intro hmem
    have hcomap : Ideal.comap M.phi.toRingHom (baseProjIdeal M I_bihom) =
        I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
      unfold baseProjIdeal
      rw [Ideal.comap_map_of_surjective M.phi.toRingHom hphi]
      change I_base ⊔ RingHom.ker M.phi.toRingHom = _
      rw [ker_phi_eq_sup M, ← sup_assoc, sup_eq_left.mpr hI_X]
    have hsup : f ∈ I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
      rw [← hcomap]; exact hmem
    rcases Submodule.mem_sup.mp hsup with ⟨a, ha, u, hu, hau⟩
    rcases Ideal.mem_span_singleton.mp hu with ⟨b, rfl⟩
    let D := max d (b.totalDegree + 1)
    have h1 := congrArg (homogAtX0 D) hau
    rw [homogAtX0_add, mul_comm (MvPolynomial.X 0 - 1) b,
      homogAtX0_mul_X0_sub_one_eq_zero (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
      add_zero] at h1
    have h2 : homogAtX0 D f = MvPolynomial.X (0 : Fin (M.N + 1)) ^ (D - d) * f := by
      unfold homogAtX0
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.homogeneousComponent_of_mem hf]; simp
      · intro k _ hk; rw [MvPolynomial.homogeneousComponent_of_mem hf]; simp [hk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have ha_hom : homogAtX0 D a ∈ I_base := by
      unfold homogAtX0; apply Submodule.sum_mem; intro k _
      have h3 := hI_base_hom (k : ℤ) ha
      simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h3
      exact I_base.mul_mem_left _ h3
    rw [h2] at h1
    exact (hI_base_prime.mem_or_mem (h1 ▸ ha_hom)).resolve_left
      (fun hx => hX0 (hI_base_prime.mem_of_pow_mem _ hx))
  · intro hf_in
    exact Ideal.mem_map_of_mem M.phi.toRingHom hf_in

/-- Exact vanishing equivalence on bihomogeneous polynomials:
`evalCurve M gens l₀ Γ F = 0 ↔ F ∈ I_bihom`. -/
lemma evalCurve_eq_zero_iff_mem_of_isBihomogeneous
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (l₀ : Fin (M_gen + 1))
    (hl₀ : gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    {d₁ d₂ : ℕ} {F : BihomRing M.N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    evalCurve M gens l₀ Γ F = 0 ↔ F ∈ I_bihom := by
  have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
  have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := fun h0 =>
    hl₀ ((toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp (hgens_hom l₀)).mp h0)
  obtain ⟨_, ⟨r₀, hr₀⟩⟩ :=
    exists_X_notMem_comap_xEmbed_and_exists_Y_notMem hk_seg I_bihom hMem.2.1 hMem.2.2.2
  have hYl₀ : (MvPolynomial.X (Sum.inr l₀) : BihomRing M.N M_gen) ∉ I_bihom := by
    intro hmem
    have hcross : xEmbed M.N M_gen (gens l₀) * MvPolynomial.X (Sum.inr r₀) -
        xEmbed M.N M_gen (gens r₀) * MvPolynomial.X (Sum.inr l₀) ∈ I_bihom := by
      apply hMem.2.2.1
      change reesEvalHom gens _ = 0
      rw [map_sub, map_mul, map_mul, reesEvalHom_xEmbed, reesEvalHom_xEmbed, reesEvalHom_X_inr, reesEvalHom_X_inr]
      ring
    have hprod : xEmbed M.N M_gen (gens l₀) * MvPolynomial.X (Sum.inr r₀) ∈ I_bihom := by
      have := I_bihom.add_mem hcross (I_bihom.mul_mem_left (xEmbed M.N M_gen (gens r₀)) hmem)
      simpa using this
    exact (hPrime.mem_or_mem hprod).elim hl₀ hr₀
  rw [evalCurve_of_isBihomogeneous M gens l₀ Γ hgl₀ hF,
    div_eq_zero_iff, or_iff_left (pow_ne_zero d₂ hgl₀),
    toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp
      (substGens_isHomogeneous gens hgens_hom hF)]
  have hrel : xEmbed M.N M_gen (gens l₀) ^ d₂ * F -
      xEmbed M.N M_gen (substGens M.N gens F) * (MvPolynomial.X (Sum.inr l₀) : BihomRing M.N M_gen) ^ d₂ ∈ I_bihom :=
    hMem.2.2.1 (sub_substGens_mem_reesBlowupIdeal gens l₀ hF)
  constructor
  · intro hsub_in
    have hprod : xEmbed M.N M_gen (gens l₀) ^ d₂ * F ∈ I_bihom := by
      have h1 : xEmbed M.N M_gen (substGens M.N gens F) * (MvPolynomial.X (Sum.inr l₀) : BihomRing M.N M_gen) ^ d₂ ∈ I_bihom :=
        I_bihom.mul_mem_right _ hsub_in
      have := I_bihom.add_mem hrel h1
      simpa using this
    exact (hPrime.mem_or_mem hprod).resolve_left (fun hp => hl₀ (hPrime.mem_of_pow_mem d₂ hp))
  · intro hF_in
    have hprod : xEmbed M.N M_gen (substGens M.N gens F) * (MvPolynomial.X (Sum.inr l₀) : BihomRing M.N M_gen) ^ d₂ ∈ I_bihom := by
      have h1 : xEmbed M.N M_gen (gens l₀) ^ d₂ * F ∈ I_bihom := I_bihom.mul_mem_left _ hF_in
      have := I_bihom.sub_mem h1 hrel
      simpa using this
    exact (hPrime.mem_or_mem hprod).resolve_right (fun hp => hYl₀ (hPrime.mem_of_pow_mem d₂ hp))

/-- `I_bihom ≤ ker (evalCurve M gens l₀ Γ)`. -/
lemma le_ker_evalCurve
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (l₀ : Fin (M_gen + 1))
    (hl₀ : gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom) :
    ∀ F ∈ I_bihom, evalCurve M gens l₀ Γ F = 0 := by
  intro F hF
  rw [← sum_bihomComponent F, map_sum]
  refine Finset.sum_eq_zero fun d₁ _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun d₂ _ => ?_
  exact (evalCurve_eq_zero_iff_mem_of_isBihomogeneous hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp (bihomComponent_isBihomogeneous d₁ d₂ F)).mpr
    (hMem.1 F hF d₁ d₂)

/-- Pole bound on `evalCurve` of any `(d₁, d₂)`-bihomogeneous polynomial. -/
lemma evalCurve_mem_riemannRochSpace
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (l₀ : Fin (M_gen + 1)) (Γ : ConcreteCurveModel A_c B_c m)
    {d₁ d₂ : ℕ} {F : BihomRing M.N M_gen} (hF : IsBihomogeneous F d₁ d₂) :
    evalCurve M gens l₀ Γ F ∈
      riemannRochSpace Γ
        (d₁ • tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i)) +
         d₂ • tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))) := by
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  rw [F.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  have hxy := hF (MvPolynomial.mem_support_iff.mp he)
  intro v
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  have hC : evalCurve M gens l₀ Γ (MvPolynomial.C (F.coeff e)) = algebraMap ℂ Γ.FuncField (F.coeff e) := by
    simp [evalCurve]
  rw [hC, map_mul, AlgHom.commutes, algebraMap_C_laurent_eq, SmoothCurveModel.orderTop_mul_eq]
  by_cases hc : F.coeff e = 0
  · simp [hc]
  · rw [orderTop_C_eq hc, zero_add, map_prod, Fintype.prod_sum_type, SmoothCurveModel.orderTop_mul_eq]
    have hX : ((-( (d₁ * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (∏ i : Fin (M.N + 1), projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i)))).orderTop := by
      rw [← hxy.1]
      have hgen : ∀ S : Finset (Fin (M.N + 1)),
          ((-( ((∑ i ∈ S, e (Sum.inl i)) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
            (∏ i ∈ S, projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inl i) ^ e (Sum.inl i)))).orderTop := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, SmoothCurveModel.orderTop_mul_eq]
          have ha_le : ((-( (e (Sum.inl a) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
              (projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inl a) ^ e (Sum.inl a)))).orderTop := by
            simp only [evalCurve, map_pow, MvPolynomial.aeval_X, Sum.elim_inl, SmoothCurveModel.orderTop_pow_eq]
            have h1 := neg_poleOrd_le_orderTop Γ v (Γ.toFuncField (M.basisSec a))
            have h2 : poleOrd Γ v (Γ.toFuncField (M.basisSec a)) ≤ D_X v :=
              Finset.le_sup (f := fun i => poleOrd Γ v (Γ.toFuncField (M.basisSec i))) (Finset.mem_univ a)
            have h3 : ((-(D_X v : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (M.basisSec a))).orderTop :=
              le_trans (WithTop.coe_le_coe.mpr (by omega)) h1
            have h4 : ((-( (e (Sum.inl a) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
                e (Sum.inl a) • ((-(D_X v : ℤ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_nsmul]; congr 1; simp [nsmul_eq_mul]
            rw [h4]
            exact nsmul_le_nsmul_right h3 (e (Sum.inl a))
          have hadd : ((-( ((e (Sum.inl a) + ∑ i ∈ S, e (Sum.inl i)) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
              ((-( (e (Sum.inl a) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
              ((-( ((∑ i ∈ S, e (Sum.inl i)) * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; push_cast; ring
          rw [hadd]
          exact add_le_add ha_le ih
      exact hgen Finset.univ
    have hY : ((-( (d₂ * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (∏ r : Fin (M_gen + 1), projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)))).orderTop := by
      rw [← hxy.2]
      have hgen : ∀ S : Finset (Fin (M_gen + 1)),
          ((-( ((∑ r ∈ S, e (Sum.inr r)) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
            (∏ r ∈ S, projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr r) ^ e (Sum.inr r)))).orderTop := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, SmoothCurveModel.orderTop_mul_eq]
          have ha_le : ((-( (e (Sum.inr a) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
              (projEmbed Γ v (evalCurve M gens l₀ Γ (MvPolynomial.X (Sum.inr a) ^ e (Sum.inr a)))).orderTop := by
            simp only [evalCurve, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, SmoothCurveModel.orderTop_pow_eq]
            have h1 := neg_poleOrd_le_orderTop Γ v (Γ.toFuncField (M.phi (gens a)) / Γ.toFuncField (M.phi (gens l₀)))
            have h2 : poleOrd Γ v (Γ.toFuncField (M.phi (gens a)) / Γ.toFuncField (M.phi (gens l₀))) ≤ D_Y v :=
              Finset.le_sup (f := fun r => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))
                (Finset.mem_univ a)
            have h3 : ((-(D_Y v : ℤ) : ℤ) : WithTop ℤ) ≤
                (projEmbed Γ v (Γ.toFuncField (M.phi (gens a)) / Γ.toFuncField (M.phi (gens l₀)))).orderTop :=
              le_trans (WithTop.coe_le_coe.mpr (by omega)) h1
            have h4 : ((-( (e (Sum.inr a) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
                e (Sum.inr a) • ((-(D_Y v : ℤ) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_nsmul]; congr 1; simp [nsmul_eq_mul]
            rw [h4]
            exact nsmul_le_nsmul_right h3 (e (Sum.inr a))
          have hadd : ((-( ((e (Sum.inr a) + ∑ r ∈ S, e (Sum.inr r)) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
              ((-( (e (Sum.inr a) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
              ((-( ((∑ r ∈ S, e (Sum.inr r)) * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; push_cast; ring
          rw [hadd]
          exact add_le_add ha_le ih
      exact hgen Finset.univ
    have hsum : ((-( ((d₁ • D_X + d₂ • D_Y) v : ℕ) : ℤ) : ℤ) : WithTop ℤ) =
        ((-( (d₁ * D_X v : ℕ) : ℤ) : ℤ) : WithTop ℤ) + ((-( (d₂ * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; congr 1; simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsum]
    exact add_le_add hX hY

/-- **Eventual Euler Characteristic = `h⁰` via Serre Vanishing (`bihomEulerChar_eq_finrank_cechH0_eventually`):**
For any fixed `(p, q) : ℤ × ℤ`, there exists `m₀ : ℤ` such that for all `m' ≥ m₀`,
`bihomEulerChar hk_seg I_bihom hI (p + m' * k_seg) (q + m') = Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hI k_seg p q).twist m'))`. -/
theorem bihomEulerChar_eq_finrank_cechH0_eventually
    {N k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (p q : ℤ) :
    ∃ m₀ : ℤ, ∀ m' ≥ m₀,
      bihomEulerChar hk_seg I_bihom hI (p + m' * (k_seg : ℤ)) (q + m') =
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hI k_seg p q).twist m')) : ℤ) := by
  let M_base := bihomSliceModule I_bihom hI k_seg p q
  have _ : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_base.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI p q
  rcases CechSerre.serre_vanishing M_base with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m' hm' => ?_⟩
  let M_sh := bihomSliceModule I_bihom hI k_seg (p + m' * (k_seg : ℤ)) (q + m')
  have _ : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_sh.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI (p + m' * (k_seg : ℤ)) (q + m')
  let f1 : GradedSHom M_sh (M_base.twist m') := {
    toLinearMap := {
      toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
        rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
        exact ⟨m' + n, by rw [h1]; ring, by rw [h2]; ring⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    map_piece := fun n {x} hx => by
      change x.1 ∈ bihomQuotPiece I_bihom hI (p + m' * (k_seg : ℤ) + n * (k_seg : ℤ)) (q + m' + n) at hx
      change x.1 ∈ bihomQuotPiece I_bihom hI (p + (n + m') * (k_seg : ℤ)) (q + (n + m'))
      have h1 : p + m' * (k_seg : ℤ) + n * (k_seg : ℤ) = p + (n + m') * (k_seg : ℤ) := by ring
      have h2 : q + m' + n = q + (n + m') := by ring
      rwa [h1, h2] at hx
  }
  let g1 : GradedSHom (M_base.twist m') M_sh := {
    toLinearMap := {
      toFun := fun x => ⟨x.1, fun d₁ d₂ hne => by
        rcases x.2 d₁ d₂ hne with ⟨n, h1, h2⟩
        exact ⟨n - m', by rw [h1]; ring, by rw [h2]; ring⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    map_piece := fun n {x} hx => by
      change x.1 ∈ bihomQuotPiece I_bihom hI (p + (n + m') * (k_seg : ℤ)) (q + (n + m')) at hx
      change x.1 ∈ bihomQuotPiece I_bihom hI (p + m' * (k_seg : ℤ) + n * (k_seg : ℤ)) (q + m' + n)
      have h1 : p + (n + m') * (k_seg : ℤ) = p + m' * (k_seg : ℤ) + n * (k_seg : ℤ) := by ring
      have h2 : q + (n + m') = q + m' + n := by ring
      rwa [h1, h2] at hx
  }
  have heq_cohom : ∀ i : Fin (weightedSegreDim N M_gen k_seg + 1),
      CechH i.1 M_sh ≃ₗ[ℂ] CechH i.1 (M_base.twist m') :=
    fun i => cechHEquivOfIso f1 g1 (fun _ => rfl) (fun _ => rfl) i.1
  unfold bihomEulerChar
  rw [eulerChar_eq_cohom_sum]
  rw [Finset.sum_eq_single (0 : Fin (weightedSegreDim N M_gen k_seg + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    rw [(projSubschemeComplex_cohom_equiv M_sh 0).finrank_eq, (heq_cohom 0).finrank_eq]; rfl
  · intro i _ hi
    have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
    have hsub1 : Subsingleton (CechH i.1 (M_base.twist m')) := hm₀ m' hm' i.1 hi_pos
    have hsub2 : Subsingleton (CechH i.1 M_sh) := (heq_cohom i).toEquiv.subsingleton
    have hsub3 : Subsingleton (cohom (projSubschemeComplex M_sh) i) :=
      (projSubschemeComplex_cohom_equiv M_sh i).toEquiv.subsingleton
    rw [Module.finrank_zero_of_subsingleton]; simp
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Čech `H^0` Upper Bound via Riemann–Roch (`cechH0_finrank_le_riemannRoch`):**
For any `p q m' : ℤ` with `0 ≤ p + m' * k_seg` and `0 ≤ q + m'`, `CechH 0 ((bihomSliceModule ... p q).twist m')`
embeds `ℂ`-linearly and injectively into `riemannRochSpace Γ ((p + m' * k_seg).toNat • D_X + (q + m').toNat • D_Y)`,
yielding `finrank ≤ (p + m' * k_seg).toNat * deg(D_X) + (q + m').toNat * deg(D_Y) + 1`. -/
theorem cechH0_finrank_le_riemannRoch
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (l₀ : Fin (M_gen + 1))
    (hl₀ : gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (p q m' : ℤ) (hp_nn : 0 ≤ p + m' * (k_seg : ℤ)) (hq_nn : 0 ≤ q + m') :
    let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
    let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
    Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg p q).twist m')) ≤
      (p + m' * (k_seg : ℤ)).toNat * (∑ v ∈ D_X.support, D_X v) +
      (q + m').toNat * (∑ v ∈ D_Y.support, D_Y v) + 1 := by
  let N' := weightedSegreDim M.N M_gen k_seg
  let φ := weightedSegreEmb M.N M_gen k_seg
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  let M_sl := (bihomSliceModule I_bihom hMem.1 k_seg p q).twist m'
  let evQ : (BihomRing M.N M_gen ⧸ I_bihom) →ₐ[ℂ] Γ.FuncField :=
    Ideal.Quotient.liftₐ I_bihom (evalCurve M gens l₀ Γ)
      (le_ker_evalCurve hk_seg M hphi gens hgens_hom I_bihom hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp)
  have hevQ_mk : ∀ F : BihomRing M.N M_gen, evQ (Ideal.Quotient.mk I_bihom F) = evalCurve M gens l₀ Γ F :=
    fun _ => rfl
  have hevQ_inj_piece : ∀ {d₁ d₂ : ℕ} {x : BihomRing M.N M_gen ⧸ I_bihom},
      x ∈ bihomQuotPiece I_bihom hMem.1 (d₁ : ℤ) (d₂ : ℤ) → evQ x = 0 → x = 0 := by
    intro d₁ d₂ x hx h0
    rcases Ideal.Quotient.mk_surjective x with ⟨F, rfl⟩
    have hcomp : Ideal.Quotient.mk I_bihom (bihomComponent d₁ d₂ F) = Ideal.Quotient.mk I_bihom F := by
      have h1 := hx.1 ⟨Int.natCast_nonneg d₁, Int.natCast_nonneg d₂⟩
      simpa [bihomQuotProj_mk] using h1
    rw [← hcomp] at h0 ⊢
    rw [hevQ_mk, evalCurve_eq_zero_iff_mem_of_isBihomogeneous hk_seg M hphi gens hgens_hom I_bihom
      hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp (bihomComponent_isBihomogeneous d₁ d₂ F)] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
  have hevQ_smul : ∀ (P : PolyRing ℂ N') (x : M_sl.carrier),
      evQ (P • x).1 = evalCurve M gens l₀ Γ (φ P) * evQ x.1 := by
    intro P x
    change evQ (Ideal.Quotient.mk I_bihom (φ P) * x.1) = _
    rw [map_mul, hevQ_mk]
  -- General localized evaluation on any simplex `σ` with `evalCurve (φ (simplexProd ℂ σ)) ≠ 0`.
  let locEvalSimp : ∀ {q_s : ℕ} (σ : Simplex N' q_s),
      evalCurve M gens l₀ Γ (φ (simplexProd ℂ σ)) ≠ 0 →
      LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M_sl.carrier → Γ.FuncField :=
    fun {q_s} σ hσ u =>
      Quotient.liftOn u
        (fun p => evQ p.1.1 / evalCurve M gens l₀ Γ (φ p.2.1))
        (by
          rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ heq
          rcases heq with ⟨c, v, h1, h2⟩
          dsimp only at h1 h2 ⊢
          have hne : ∀ s : Submonoid.powers (simplexProd ℂ σ), evalCurve M gens l₀ Γ (φ s.1) ≠ 0 := fun s => by
            rcases s.2 with ⟨k, hk⟩; rw [← hk, map_pow, map_pow]; exact pow_ne_zero k hσ
          have h1' := congrArg (fun y : M_sl.carrier => evQ y.1) h1
          have h2' := congrArg (fun P => evalCurve M gens l₀ Γ (φ P)) h2
          rw [Submonoid.smul_def, hevQ_smul, hevQ_smul] at h1'
          rw [map_mul, map_mul, map_mul, map_mul] at h2'
          rw [div_eq_div_iff (hne s₁) (hne s₂)]
          apply mul_left_cancel₀ (hne c)
          linear_combination evQ x₁.1 * h2' - evalCurve M gens l₀ Γ (φ s₁.1) * h1')
  have hlocEvalSimp_mk : ∀ {q_s : ℕ} (σ : Simplex N' q_s)
      (hσ : evalCurve M gens l₀ Γ (φ (simplexProd ℂ σ)) ≠ 0)
      (x : M_sl.carrier) (s : Submonoid.powers (simplexProd ℂ σ)),
      locEvalSimp σ hσ (LocalizedModule.mk x s) = evQ x.1 / evalCurve M gens l₀ Γ (φ s.1) :=
    fun _ _ _ _ => rfl
  have hvertex_prod : ∀ ν : Fin (N' + 1), simplexProd ℂ (vertexSimplex ν) = MvPolynomial.X ν := fun ν => by
    unfold simplexProd; simp [vertexSimplex_apply]
  let locEval : ∀ (ν : Fin (N' + 1)), evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν)) ≠ 0 →
      LocDegZero M_sl (vertexSimplex ν) → Γ.FuncField := fun ν hν u =>
    locEvalSimp (vertexSimplex ν) (by rw [hvertex_prod]; exact hν) u.val
  have hlocEval_mk : ∀ (ν : Fin (N' + 1)) (hν : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν)) ≠ 0)
      (x : M_sl.carrier) (k : ℕ) (u : LocDegZero M_sl (vertexSimplex ν)),
      u.val = LocalizedModule.mk x (simplexPow ℂ (vertexSimplex ν) k) →
      locEval ν hν u = evQ x.1 / (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν))) ^ k := by
    intro ν hν x k u hu
    dsimp only [locEval]
    rw [hu, hlocEvalSimp_mk (vertexSimplex ν) (by rw [hvertex_prod]; exact hν),
      coe_simplexPow, hvertex_prod, map_pow, map_pow]
  -- Cocycle agreement: for any `ξ : CechH 0 M_sl` and any two nonzero vertices `ν₁, ν₂`,
  -- `locEval ν₁ (ξ (vertexSimplex ν₁)) = locEval ν₂ (ξ (vertexSimplex ν₂))`.
  have hcocycle_agree : ∀ (ξ : CechH 0 M_sl) (ν₁ ν₂ : Fin (N' + 1))
      (hν₁ : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₁)) ≠ 0)
      (hν₂ : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₂)) ≠ 0),
      locEval ν₁ hν₁ (ξ.1 (vertexSimplex ν₁)) = locEval ν₂ hν₂ (ξ.1 (vertexSimplex ν₂)) := by
    intro ξ ν₁ ν₂ hν₁ hν₂
    have hlt_case : ∀ {a b : Fin (N' + 1)} (hab : a < b)
        (ha : evalCurve M gens l₀ Γ (φ (MvPolynomial.X a)) ≠ 0)
        (hb : evalCurve M gens l₀ Γ (φ (MvPolynomial.X b)) ≠ 0),
        locEval a ha (ξ.1 (vertexSimplex a)) = locEval b hb (ξ.1 (vertexSimplex b)) := by
      intro a b hab ha hb
      let τ := pairSimplex hab
      have h0 : cechDiff M_sl 0 ξ.1 τ = 0 := congrFun ξ.2 τ
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) • LocDegZero.resMap M_sl τ j (ξ.1 (face τ j))) = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul] at h0
      have hres_eq0 : LocDegZero.resMap M_sl τ 0 (ξ.1 (face τ 0)) =
          LocDegZero.resMap M_sl τ 1 (ξ.1 (face τ 1)) :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
      have hτ0 : τ 0 = a := rfl
      have hτ1 : τ 1 = b := rfl
      have hτ_ne : evalCurve M gens l₀ Γ (φ (simplexProd ℂ τ)) ≠ 0 := by
        have hτ_eq : simplexProd ℂ τ = MvPolynomial.X a * MvPolynomial.X b := by
          unfold simplexProd; rw [Fin.prod_univ_two, hτ0, hτ1]
        rw [hτ_eq, map_mul, map_mul]; exact mul_ne_zero ha hb
      have hev_res : ∀ (j : Fin 2) (u : LocDegZero M_sl (face τ j))
          (hj_ne : evalCurve M gens l₀ Γ (φ (simplexProd ℂ (face τ j))) ≠ 0),
          locEvalSimp τ hτ_ne (LocDegZero.resMap M_sl τ j u).val =
            locEvalSimp (face τ j) hj_ne u.val := by
        intro j u hj_ne
        rcases u.prop with ⟨k, x, _, hu⟩
        change locEvalSimp τ hτ_ne (LocDegZero.resLoc M_sl τ j u.val) = _
        rw [hu, LocDegZero.resLoc_mk, hlocEvalSimp_mk τ hτ_ne, hlocEvalSimp_mk (face τ j) hj_ne,
          hevQ_smul, coe_simplexPow, coe_simplexPow]
        have hXj_ne : evalCurve M gens l₀ Γ (φ (MvPolynomial.X (τ j))) ≠ 0 := by
          fin_cases j
          · exact hτ0.symm ▸ ha
          · exact hτ1.symm ▸ hb
        have hpow_eq : φ (simplexProd ℂ τ ^ k) =
            φ (MvPolynomial.X (τ j) ^ k) * φ (simplexProd ℂ (face τ j) ^ k) := by
          rw [simplexProd_eq_X_mul_face ℂ τ j, mul_pow, map_mul]
        rw [hpow_eq, map_mul, mul_div_mul_left _ _ (by rw [map_pow, map_pow]; exact pow_ne_zero k hXj_ne)]
      have h_ev := congrArg (fun u => locEvalSimp τ hτ_ne u.val) hres_eq0
      have hf0_ne : evalCurve M gens l₀ Γ (φ (simplexProd ℂ (face τ 0))) ≠ 0 := by
        rw [face_pairSimplex_zero hab, hvertex_prod]; exact hb
      have hf1_ne : evalCurve M gens l₀ Γ (φ (simplexProd ℂ (face τ 1))) ≠ 0 := by
        rw [face_pairSimplex_one hab, hvertex_prod]; exact ha
      rw [hev_res 0 _ hf0_ne, hev_res 1 _ hf1_ne] at h_ev
      have h_eq0 : locEvalSimp (face τ 0) hf0_ne (ξ.1 (face τ 0)).val =
          locEval b hb (ξ.1 (vertexSimplex b)) := by
        clear h_ev
        have hface : face τ 0 = vertexSimplex b := face_pairSimplex_zero hab
        revert hf0_ne; rw [hface]; intro hf0_ne; rfl
      have h_eq1 : locEvalSimp (face τ 1) hf1_ne (ξ.1 (face τ 1)).val =
          locEval a ha (ξ.1 (vertexSimplex a)) := by
        clear h_ev h_eq0
        have hface : face τ 1 = vertexSimplex a := face_pairSimplex_one hab
        revert hf1_ne; rw [hface]; intro hf1_ne; rfl
      rw [h_eq0, h_eq1] at h_ev
      exact h_ev.symm
    rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
    · exact hlt_case hlt hν₁ hν₂
    · rfl
    · exact (hlt_case hgt hν₂ hν₁).symm
  -- Base vertex `ν₀ = (0^k_seg, l₀)` has `evalCurve (φ (X ν₀)) = 1 ≠ 0`.
  let α₀ : DegIndex M.N k_seg := ⟨Finsupp.single 0 k_seg, by simp⟩
  let ν₀ : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α₀, l₀)
  have hν₀_val : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₀)) = 1 := by
    have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
    have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := fun h0 =>
      hl₀ ((toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp (hgens_hom l₀)).mp h0)
    have hX := weightedSegreEmb_X_eq' (N := M.N) (M_gen := M_gen) (k_seg := k_seg) ν₀
    change evalCurve M gens l₀ Γ (weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν₀)) = 1
    rw [hX, show weightedSegreEquiv M.N M_gen k_seg ν₀ = (α₀, l₀) by simp [ν₀]]
    rw [map_mul]
    have hxmon : xMonomial ℂ α₀.1 = (MvPolynomial.X (Sum.inl (0 : Fin (M.N + 1))) : BihomRing M.N M_gen) ^ k_seg := by
      dsimp only [α₀]; unfold xMonomial
      rw [Finsupp.mapDomain_single, MvPolynomial.X_pow_eq_monomial]
    rw [hxmon, map_pow]
    simp [evalCurve, M.basisSec_zero, div_self hgl₀]
  have hν₀_ne : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₀)) ≠ 0 := by rw [hν₀_val]; exact one_ne_zero
  -- Define `cechH0ToRR : CechH 0 M_sl →ₗ[ℂ] riemannRochSpace Γ (...)`.
  let D_tot : ProjPlace Γ →₀ ℕ := (p + m' * (k_seg : ℤ)).toNat • D_X + (q + m').toNat • D_Y
  have hmem_RR : ∀ ξ : CechH 0 M_sl, locEval ν₀ hν₀_ne (ξ.1 (vertexSimplex ν₀)) ∈ riemannRochSpace Γ D_tot := by
    intro ξ v
    obtain ⟨i_v, _, hi_v⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i : Fin (M.N + 1) => poleOrd Γ v (Γ.toFuncField (M.basisSec i)))
    obtain ⟨r_v, _, hr_v⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun r : Fin (M_gen + 1) => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))
    let α_v : DegIndex M.N k_seg := ⟨Finsupp.single i_v k_seg, by simp⟩
    let ν_v : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α_v, r_v)
    have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
    have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := fun h0 =>
      hl₀ ((toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp (hgens_hom l₀)).mp h0)
    have hDX_eq : D_X v = poleOrd Γ v (Γ.toFuncField (M.basisSec i_v)) := hi_v
    have hDY_eq : D_Y v = poleOrd Γ v (Γ.toFuncField (M.phi (gens r_v)) / Γ.toFuncField (M.phi (gens l₀))) := hr_v
    -- Note: `D_X v = 0` could happen with `basisSec i_v = 0` ONLY if all `basisSec i = 0`, impossible since `basisSec 0 = 1`!
    -- Even better: if `D_X v = 0`, pick `i_v' = 0` (since `basisSec 0 = 1` has `poleOrd = 0` AND `ord_v = 0`!).
    -- Similarly, if `D_Y v = 0`, pick `r_v' = l₀` (since `gens l₀ / gens l₀ = 1` has `poleOrd = 0` AND `ord_v = 0`!).
    let i_v' : Fin (M.N + 1) := if D_X v = 0 then 0 else i_v
    let r_v' : Fin (M_gen + 1) := if D_Y v = 0 then l₀ else r_v
    have hbi'_ne : Γ.toFuncField (M.basisSec i_v') ≠ 0 := by
      dsimp only [i_v']
      split_ifs with h0
      · rw [M.basisSec_zero, map_one]; exact one_ne_zero
      · intro hzero
        rw [hzero, poleOrd, placeOrder, map_zero, HahnSeries.orderTop_zero] at hDX_eq
        exact h0 hDX_eq
    have hgr'_ne : Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := by
      dsimp only [r_v']
      split_ifs with h0
      · rw [div_self hgl₀]; exact one_ne_zero
      · intro hzero
        rw [hzero, poleOrd, placeOrder, map_zero, HahnSeries.orderTop_zero] at hDY_eq
        exact h0 hDY_eq
    have hbi'_ord : (projEmbed Γ v (Γ.toFuncField (M.basisSec i_v'))).orderTop = ((-(D_X v : ℤ) : ℤ) : WithTop ℤ) := by
      rw [projEmbed_orderTop_eq_placeOrder Γ v hbi'_ne]
      congr 1
      dsimp only [i_v']
      split_ifs with h0
      · rw [h0, M.basisSec_zero, map_one]; simp [placeOrder]
      · have hpos : 0 < poleOrd Γ v (Γ.toFuncField (M.basisSec i_v)) := by omega
        unfold poleOrd at hDX_eq hpos; omega
    have hgr'_ord : (projEmbed Γ v (Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀)))).orderTop =
        ((-(D_Y v : ℤ) : ℤ) : WithTop ℤ) := by
      rw [projEmbed_orderTop_eq_placeOrder Γ v hgr'_ne]
      congr 1
      dsimp only [r_v']
      split_ifs with h0
      · rw [h0, div_self hgl₀]; simp [placeOrder]
      · have hpos : 0 < poleOrd Γ v (Γ.toFuncField (M.phi (gens r_v)) / Γ.toFuncField (M.phi (gens l₀))) := by omega
        unfold poleOrd at hDY_eq hpos; omega
    let α_v' : DegIndex M.N k_seg := ⟨Finsupp.single i_v' k_seg, by simp⟩
    let ν_v' : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α_v', r_v')
    have hνv'_val : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v')) =
        (Γ.toFuncField (M.basisSec i_v')) ^ k_seg *
          (Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀))) := by
      have hX := weightedSegreEmb_X_eq' (N := M.N) (M_gen := M_gen) (k_seg := k_seg) ν_v'
      change evalCurve M gens l₀ Γ (weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν_v')) = _
      rw [hX, show weightedSegreEquiv M.N M_gen k_seg ν_v' = (α_v', r_v') by simp [ν_v'], map_mul]
      have hxmon : xMonomial ℂ α_v'.1 = (MvPolynomial.X (Sum.inl i_v') : BihomRing M.N M_gen) ^ k_seg := by
        dsimp only [α_v']; unfold xMonomial
        rw [Finsupp.mapDomain_single, MvPolynomial.X_pow_eq_monomial]
      rw [hxmon, map_pow]
      simp [evalCurve]
    have hνv'_ne : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v')) ≠ 0 := by
      rw [hνv'_val]; exact mul_ne_zero (pow_ne_zero k_seg hbi'_ne) hgr'_ne
    rw [hcocycle_agree ξ ν₀ ν_v' hν₀_ne hνv'_ne]
    rcases (ξ.1 (vertexSimplex ν_v')).prop with ⟨k, x, hx_piece, hxu⟩
    rw [hlocEval_mk ν_v' hνv'_ne x k _ hxu]
    -- `x.1 ∈ bihomQuotPiece I_bihom hMem.1 (p + (k + m') * k_seg) (q + (k + m'))`
    have hx_bihom : x.1 ∈ bihomQuotPiece I_bihom hMem.1
        (p + ((k : ℤ) + m') * (k_seg : ℤ)) (q + ((k : ℤ) + m')) := by
      change x.1 ∈ bihomQuotPiece I_bihom hMem.1
        (p + ((k : ℤ) * (0 + 1) + m') * (k_seg : ℤ)) (q + ((k : ℤ) * (0 + 1) + m')) at hx_piece
      simpa using hx_piece
    let d₁_x : ℕ := (p + m' * (k_seg : ℤ)).toNat + k * k_seg
    let d₂_x : ℕ := (q + m').toNat + k
    have hd₁_eq : (d₁_x : ℤ) = p + ((k : ℤ) + m') * (k_seg : ℤ) := by
      dsimp only [d₁_x]; push_cast; rw [Int.toNat_of_nonneg hp_nn]; ring
    have hd₂_eq : (d₂_x : ℤ) = q + ((k : ℤ) + m') := by
      dsimp only [d₂_x]; push_cast; rw [Int.toNat_of_nonneg hq_nn]; ring
    rcases Ideal.Quotient.mk_surjective x.1 with ⟨F, hF⟩
    have hF_eq : x.1 = Ideal.Quotient.mk I_bihom (bihomComponent d₁_x d₂_x F) := by
      have h1 := hx_bihom.1 ⟨by omega, by omega⟩
      rw [← hF, bihomQuotProj_mk] at h1
      have ht1 : (p + ((k : ℤ) + m') * (k_seg : ℤ)).toNat = d₁_x := by omega
      have ht2 : (q + ((k : ℤ) + m')).toNat = d₂_x := by omega
      rw [ht1, ht2] at h1
      rw [← hF, h1]
    have hnum_ge : ((-( (d₁_x * D_X v + d₂_x * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ v (evQ x.1)).orderTop := by
      rw [hF_eq, hevQ_mk]
      have hmem := evalCurve_mem_riemannRochSpace M gens l₀ Γ (bihomComponent_isBihomogeneous d₁_x d₂_x F) v
      simpa [D_X, D_Y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmem
    have hden_ord : (projEmbed Γ v ((evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v'))) ^ k)).orderTop =
        ((-( (k * k_seg * D_X v + k * D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [hνv'_val, map_pow, map_mul, map_pow, SmoothCurveModel.orderTop_pow_eq,
        SmoothCurveModel.orderTop_mul_eq, SmoothCurveModel.orderTop_pow_eq, hbi'_ord, hgr'_ord,
        ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_nsmul]
      congr 1; simp only [nsmul_eq_mul]; push_cast; ring
    have hden_ne : (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v'))) ^ k ≠ 0 := pow_ne_zero k hνv'_ne
    have hdiv_mul := congrArg (fun z => (projEmbed Γ v z).orderTop) (div_mul_cancel₀ (evQ x.1) hden_ne)
    rw [map_mul, SmoothCurveModel.orderTop_mul_eq, hden_ord] at hdiv_mul
    by_cases hnum0 : evQ x.1 = 0
    · simp [hnum0]
    · have hq_ne : evQ x.1 / (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v'))) ^ k ≠ 0 :=
        div_ne_zero hnum0 hden_ne
      rw [projEmbed_orderTop_eq_placeOrder Γ v hq_ne, projEmbed_orderTop_eq_placeOrder Γ v hnum0,
        ← WithTop.coe_add] at hdiv_mul
      have heq_int : placeOrder Γ v (evQ x.1 / (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν_v'))) ^ k) +
          -( (k * k_seg * D_X v + k * D_Y v : ℕ) : ℤ) = placeOrder Γ v (evQ x.1) :=
        WithTop.coe_injective hdiv_mul
      rw [projEmbed_orderTop_eq_placeOrder Γ v hnum0, WithTop.coe_le_coe] at hnum_ge
      rw [projEmbed_orderTop_eq_placeOrder Γ v hq_ne, WithTop.coe_le_coe]
      have hDtot : (D_tot v : ℤ) = ((p + m' * (k_seg : ℤ)).toNat * D_X v + (q + m').toNat * D_Y v : ℕ) := by
        simp [D_tot, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hDtot]
      have hd12 : ((d₁_x * D_X v + d₂_x * D_Y v : ℕ) : ℤ) =
          (((p + m' * (k_seg : ℤ)).toNat * D_X v + (q + m').toNat * D_Y v : ℕ) : ℤ) +
          ((k * k_seg * D_X v + k * D_Y v : ℕ) : ℤ) := by
        dsimp only [d₁_x, d₂_x]; push_cast; ring
      omega
  let cechToRR : CechH 0 M_sl →ₗ[ℂ] riemannRochSpace Γ D_tot := {
    toFun := fun ξ => ⟨locEval ν₀ hν₀_ne (ξ.1 (vertexSimplex ν₀)), hmem_RR ξ⟩
    map_add' := fun ξ₁ ξ₂ => by
      apply Subtype.ext
      rcases (ξ₁.1 (vertexSimplex ν₀)).prop with ⟨k₁, m₁, _, hm₁⟩
      rcases (ξ₂.1 (vertexSimplex ν₀)).prop with ⟨k₂, m₂, _, hm₂⟩
      change locEval ν₀ hν₀_ne (ξ₁.1 (vertexSimplex ν₀) + ξ₂.1 (vertexSimplex ν₀)) =
        locEval ν₀ hν₀_ne (ξ₁.1 (vertexSimplex ν₀)) + locEval ν₀ hν₀_ne (ξ₂.1 (vertexSimplex ν₀))
      have hadd_val : (ξ₁.1 (vertexSimplex ν₀) + ξ₂.1 (vertexSimplex ν₀)).val =
          LocalizedModule.mk ((simplexProd ℂ (vertexSimplex ν₀) ^ k₂) • m₁ +
            (simplexProd ℂ (vertexSimplex ν₀) ^ k₁) • m₂) (simplexPow ℂ (vertexSimplex ν₀) (k₁ + k₂)) := by
        change (ξ₁.1 (vertexSimplex ν₀)).val + (ξ₂.1 (vertexSimplex ν₀)).val = _
        rw [hm₁, hm₂, LocalizedModule.mk_add_mk]; congr 1; ext; simp [pow_add]
      rw [hlocEval_mk ν₀ hν₀_ne _ (k₁ + k₂) _ hadd_val,
        hlocEval_mk ν₀ hν₀_ne m₁ k₁ _ hm₁, hlocEval_mk ν₀ hν₀_ne m₂ k₂ _ hm₂]
      change evQ ((simplexProd ℂ (vertexSimplex ν₀) ^ k₂) • m₁ +
        (simplexProd ℂ (vertexSimplex ν₀) ^ k₁) • m₂).1 / _ = _
      have h1 : evQ ((simplexProd ℂ (vertexSimplex ν₀) ^ k₂) • m₁ +
        (simplexProd ℂ (vertexSimplex ν₀) ^ k₁) • m₂).1 =
        (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₀))) ^ k₂ * evQ m₁.1 +
        (evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν₀))) ^ k₁ * evQ m₂.1 := by
        change evQ (((simplexProd ℂ (vertexSimplex ν₀) ^ k₂) • m₁).1 +
          ((simplexProd ℂ (vertexSimplex ν₀) ^ k₁) • m₂).1) = _
        rw [map_add, hevQ_smul, hevQ_smul]
        rw [hvertex_prod, map_pow, map_pow, map_pow, map_pow]
      rw [h1, hν₀_val]; simp
    map_smul' := fun c ξ => by
      apply Subtype.ext
      rcases (ξ.1 (vertexSimplex ν₀)).prop with ⟨k, x, _, hx⟩
      change locEval ν₀ hν₀_ne (c • ξ.1 (vertexSimplex ν₀)) =
        c • locEval ν₀ hν₀_ne (ξ.1 (vertexSimplex ν₀))
      have hsm_val : (c • ξ.1 (vertexSimplex ν₀)).val =
          LocalizedModule.mk (c • x) (simplexPow ℂ (vertexSimplex ν₀) k) := by
        rw [LocDegZero.val_smul, hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
      rw [hlocEval_mk ν₀ hν₀_ne (c • x) k _ hsm_val, hlocEval_mk ν₀ hν₀_ne x k _ hx]
      have h1 : evQ (c • x).1 = c • evQ x.1 := map_smul evQ c x.1
      rw [h1, hν₀_val]; simp
  }
  have hcechToRR_inj : Function.Injective cechToRR := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h0 : locEval ν₀ hν₀_ne (ξ.1 (vertexSimplex ν₀)) = 0 := congrArg Subtype.val hξ
    apply Subtype.ext
    funext σ
    rw [simplex_zero_eq_vertexSimplex σ]
    set ν := σ 0
    by_cases hν : evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν)) = 0
    · -- Then `φ (X ν) ∈ I_bihom`, so `LocDegZero` at `vertexSimplex ν` is `0`!
      have hmemI : φ (MvPolynomial.X ν) ∈ I_bihom :=
        (evalCurve_eq_zero_iff_mem_of_isBihomogeneous hk_seg M hphi gens hgens_hom I_bihom
          hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp
          (weightedSegreEmb_isBihomogeneous (MvPolynomial.isHomogeneous_X ℂ ν))).mp hν
      rcases (ξ.1 (vertexSimplex ν)).prop with ⟨k, x, _, hx⟩
      apply LocDegZero.ext
      have h0_val : ((0 : CechH 0 M_sl).1 (vertexSimplex ν)).val = LocalizedModule.mk 0 1 :=
        (LocalizedModule.zero_mk 1).symm
      rw [hx, h0_val]
      rw [LocalizedModule.mk_eq]
      refine ⟨simplexPow ℂ (vertexSimplex ν) 1, ?_⟩
      apply Subtype.ext
      simp only [smul_zero]
      change Ideal.Quotient.mk I_bihom (φ (simplexProd ℂ (vertexSimplex ν) ^ 1)) * (1 • x).1 = 0
      rw [one_smul, pow_one, hvertex_prod ν]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemI, zero_mul]
    · have hloc_zero : locEval ν hν (ξ.1 (vertexSimplex ν)) = 0 := by
        rw [← hcocycle_agree ξ ν₀ ν hν₀_ne hν]; exact h0
      rcases (ξ.1 (vertexSimplex ν)).prop with ⟨k, x, hx_piece, hx⟩
      rw [hlocEval_mk ν hν x k _ hx, div_eq_zero_iff] at hloc_zero
      have hx_ev0 : evQ x.1 = 0 := hloc_zero.resolve_right (pow_ne_zero k hν)
      have hx_bihom : x.1 ∈ bihomQuotPiece I_bihom hMem.1
          (p + ((k : ℤ) + m') * (k_seg : ℤ)) (q + ((k : ℤ) + m')) := by
        change x.1 ∈ bihomQuotPiece I_bihom hMem.1
          (p + ((k : ℤ) * (0 + 1) + m') * (k_seg : ℤ)) (q + ((k : ℤ) * (0 + 1) + m')) at hx_piece
        simpa using hx_piece
      let d₁_x : ℕ := (p + m' * (k_seg : ℤ)).toNat + k * k_seg
      let d₂_x : ℕ := (q + m').toNat + k
      have hx_bihom' : x.1 ∈ bihomQuotPiece I_bihom hMem.1 (d₁_x : ℤ) (d₂_x : ℤ) := by
        have h1 : (d₁_x : ℤ) = p + ((k : ℤ) + m') * (k_seg : ℤ) := by
          dsimp only [d₁_x]; push_cast; rw [Int.toNat_of_nonneg hp_nn]; ring
        have h2 : (d₂_x : ℤ) = q + ((k : ℤ) + m') := by
          dsimp only [d₂_x]; push_cast; rw [Int.toNat_of_nonneg hq_nn]; ring
        rwa [h1, h2]
      have hx0 : x = 0 := Subtype.ext (hevQ_inj_piece hx_bihom' hx_ev0)
      apply LocDegZero.ext
      rw [hx, hx0]
      exact LocalizedModule.zero_mk _
  obtain ⟨hRR_fin, hRR_rank⟩ := riemannRochSpace_finrank_le Γ D_tot
  have _ : Module.Finite ℂ (riemannRochSpace Γ D_tot) := hRR_fin
  have hle_RR : Module.finrank ℂ (CechH 0 M_sl) ≤ Module.finrank ℂ (riemannRochSpace Γ D_tot) :=
    LinearMap.finrank_le_finrank_of_injective hcechToRR_inj
  have hsum_Dtot : ∑ v ∈ D_tot.support, D_tot v =
      (p + m' * (k_seg : ℤ)).toNat * (∑ v ∈ D_X.support, D_X v) +
      (q + m').toNat * (∑ v ∈ D_Y.support, D_Y v) := by
    let S : Finset (ProjPlace Γ) := D_X.support ∪ D_Y.support
    have hsub1 : D_tot.support ⊆ S := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      by_contra hnot
      rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
      apply hv; simp [D_tot, hnot.1, hnot.2]
    rw [Finset.sum_subset hsub1 (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
    have heq1 : ∑ v ∈ S, D_tot v =
        (p + m' * (k_seg : ℤ)).toNat * (∑ v ∈ S, D_X v) + (q + m').toNat * (∑ v ∈ S, D_Y v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by simp [D_tot]
    rw [heq1,
      ← Finset.sum_subset Finset.subset_union_left (fun v _ hv => Finsupp.notMem_support_iff.mp hv),
      ← Finset.sum_subset Finset.subset_union_right (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
  dsimp only [M_sl, D_X, D_Y] at hle_RR hRR_rank hsum_Dtot ⊢; omega

/-- Canonical `ℂ`-linear map from `M.piece m'` into `CechH 0 (M.twist m')` for any graded module `M`. -/
noncomputable def gradedModule_piece_to_cechH0 {N' : ℕ} (M : GradedSModule ℂ N') (m' : ℤ) :
    M.piece m' →ₗ[ℂ] CechH 0 (M.twist m') := {
  toFun := fun x =>
    ⟨fun σ => LocDegZero.mkFrac (M := M.twist m') (σ := σ) 0 x.1 (by
        change x.1 ∈ M.piece ((0 : ℤ) * (0 + 1) + m')
        simp [x.2]),
     by
       rw [LinearMap.mem_ker]
       funext τ
       simp only [cechDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
       rw [Fin.sum_univ_two]
       simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, one_smul]
       apply LocDegZero.ext
       let x' : (M.twist m').carrier := x.1
       have hres : ∀ j : Fin 2,
           (LocDegZero.resMap (M.twist m') τ j
             (LocDegZero.mkFrac (M := M.twist m') (σ := face τ j) 0 x'
               (by change x.1 ∈ M.piece ((0 : ℤ) * (0 + 1) + m'); simp [x.2]))).val =
           LocalizedModule.mk x' (simplexPow ℂ τ 0) := fun j => by
         change LocDegZero.resLoc (M.twist m') τ j (LocalizedModule.mk x' (simplexPow ℂ (face τ j) 0)) = _
         rw [LocDegZero.resLoc_mk, pow_zero, one_smul]
       change (LocDegZero.resMap _ τ 0 _).val + -((LocDegZero.resMap _ τ 1 _).val) = 0
       rw [hres 0, hres 1, add_neg_cancel]⟩
  map_add' := fun x y => by
    apply Subtype.ext; funext σ; apply LocDegZero.ext
    change LocalizedModule.mk (x.1 + y.1) (simplexPow ℂ σ 0) =
      LocalizedModule.mk x.1 (simplexPow ℂ σ 0) + LocalizedModule.mk y.1 (simplexPow ℂ σ 0)
    rw [LocalizedModule.mk_add_mk]; simp [simplexPow]
  map_smul' := fun c x => by
    apply Subtype.ext; funext σ; apply LocDegZero.ext
    let x' : (M.twist m').carrier := x.1
    change LocalizedModule.mk (c • x') (simplexPow ℂ σ 0) =
      (c • LocDegZero.mkFrac (M := M.twist m') (σ := σ) 0 x' (by
        change x.1 ∈ M.piece ((0 : ℤ) * (0 + 1) + m'); simp [x.2])).val
    rw [LocDegZero.val_smul]
    change LocalizedModule.mk (c • x') (simplexPow ℂ σ 0) =
      (MvPolynomial.C c : PolyRing ℂ N') • LocalizedModule.mk x' (simplexPow ℂ σ 0)
    rw [LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
}

/-- Canonical injection from `(bihomSliceModule I_bihom hI k_seg 0 0).piece m'` into
`CechH 0 ((bihomSliceModule I_bihom hI k_seg 0 0).twist m')` when `I_bihom` is prime and
`φ (X ν₀) ∉ I_bihom`. -/
lemma bihomSlice_piece_finrank_le_cechH0
    {N k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hPrime : I_bihom.IsPrime)
    (ν₀ : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ I_bihom)
    (m' : ℕ) :
    Module.Finite ℂ ((bihomSliceModule I_bihom hI k_seg 0 0).piece (m' : ℤ)) ∧
    Module.finrank ℂ ((bihomSliceModule I_bihom hI k_seg 0 0).piece (m' : ℤ)) ≤
      Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hI k_seg 0 0).twist (m' : ℤ))) := by
  let N' := weightedSegreDim N M_gen k_seg
  let φ := weightedSegreEmb N M_gen k_seg
  let M₀ := bihomSliceModule I_bihom hI k_seg 0 0
  let toCech : M₀.piece (m' : ℤ) →ₗ[ℂ] CechH 0 (M₀.twist (m' : ℤ)) :=
    gradedModule_piece_to_cechH0 M₀ (m' : ℤ)
  have htoCech_inj : Function.Injective toCech := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := congrArg (fun ξ : CechH 0 (M₀.twist (m' : ℤ)) => (ξ.1 (vertexSimplex ν₀)).val) hx
    have h0_val : ((0 : CechH 0 (M₀.twist (m' : ℤ))).1 (vertexSimplex ν₀)).val = LocalizedModule.mk 0 1 :=
      (LocalizedModule.zero_mk 1).symm
    rw [h0_val] at h0
    change LocalizedModule.mk x.1 (simplexPow ℂ (vertexSimplex ν₀) 0) = LocalizedModule.mk 0 1 at h0
    rw [LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨c, hc⟩
    rcases c.2 with ⟨r, hr⟩
    have hc_val : (c : PolyRing ℂ N') = (MvPolynomial.X ν₀) ^ r := by
      rw [← hr]; unfold simplexProd; simp [vertexSimplex_apply]
    have hzero : Ideal.Quotient.mk I_bihom ((φ (MvPolynomial.X ν₀)) ^ r) * x.1.1 = 0 := by
      have h1 := congrArg Subtype.val hc
      simp only [smul_zero, one_smul] at h1
      change Ideal.Quotient.mk I_bihom (φ c.1) * x.1.1 = 0 at h1
      rw [hc_val, map_pow] at h1
      exact h1
    rcases Ideal.Quotient.mk_surjective x.1.1 with ⟨F, hF⟩
    rw [← hF, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hzero
    have hF_in : F ∈ I_bihom :=
      (hPrime.mem_or_mem hzero).resolve_left (fun hp => hν₀ (hPrime.mem_of_pow_mem r hp))
    apply Subtype.ext; apply Subtype.ext
    change x.1.1 = 0
    rw [← hF, Ideal.Quotient.eq_zero_iff_mem]; exact hF_in
  have _ : Module.Finite (PolyRing ℂ N') (M₀.twist (m' : ℤ)).carrier :=
    bihomSliceModule_finite hk_seg I_bihom hI 0 0
  have _ : Module.Finite ℂ (CechH 0 (M₀.twist (m' : ℤ))) :=
    Module.Finite.equiv (projSubschemeComplex_cohom_equiv (M₀.twist (m' : ℤ)) 0)
  exact ⟨Module.Finite.of_injective toCech htoCech_inj,
    LinearMap.finrank_le_finrank_of_injective htoCech_inj⟩

set_option maxHeartbeats 400000 in
/-- **Segre Diagonal `CechH 0` Lower Bound (`cechH0_diag_finrank_ge`):**
There exists `C : ℕ` such that for all `m' : ℕ`,
`m' * (k_seg * deg(D_X) + deg(D_Y)) ≤ Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) + C`. -/
theorem cechH0_diag_finrank_ge
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (l₀ : Fin (M_gen + 1))
    (hl₀ : gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom) :
    let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
    let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
    ∃ C : ℕ, ∀ m' : ℕ,
      m' * (k_seg * (∑ v ∈ D_X.support, D_X v) + (∑ v ∈ D_Y.support, D_Y v)) ≤
        Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) + C := by
  let N' := weightedSegreDim M.N M_gen k_seg
  let φ := weightedSegreEmb M.N M_gen k_seg
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  let s_seg : Fin (N' + 1) → Γ.FuncField := fun ν => evalCurve M gens l₀ Γ (φ (MvPolynomial.X ν))
  have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
  have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := fun h0 =>
    hl₀ ((toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp (hgens_hom l₀)).mp h0)
  let α₀ : DegIndex M.N k_seg := ⟨Finsupp.single 0 k_seg, by simp⟩
  let ν₀ : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α₀, l₀)
  have hs₀ : s_seg ν₀ = 1 := by
    dsimp only [s_seg, φ]
    rw [weightedSegreEmb_X_eq', show weightedSegreEquiv M.N M_gen k_seg ν₀ = (α₀, l₀) by simp [ν₀], map_mul]
    have hxmon : xMonomial ℂ α₀.1 = (MvPolynomial.X (Sum.inl (0 : Fin (M.N + 1))) : BihomRing M.N M_gen) ^ k_seg := by
      dsimp only [α₀]; unfold xMonomial
      rw [Finsupp.mapDomain_single, MvPolynomial.X_pow_eq_monomial]
    rw [hxmon, map_pow]; simp [evalCurve, M.basisSec_zero, div_self hgl₀]
  have hfrac : ∀ f : Γ.FuncField, ∃ a b : Γ.FuncField,
      a ∈ Algebra.adjoin ℂ (Set.range s_seg) ∧ b ∈ Algebra.adjoin ℂ (Set.range s_seg) ∧ b ≠ 0 ∧ f = a / b := by
    -- Every `Γ.toFuncField (M.basisSec i)` is in `Set.range s_seg`.
    have hbasis_in : ∀ i : Fin (M.N + 1), Γ.toFuncField (M.basisSec i) ∈ Algebra.adjoin ℂ (Set.range s_seg) := by
      intro i
      let α_i : DegIndex M.N k_seg :=
        ⟨Finsupp.single 0 (k_seg - 1) + Finsupp.single i 1, by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
      let ν_i : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α_i, l₀)
      apply Algebra.subset_adjoin
      refine ⟨ν_i, ?_⟩
      dsimp only [s_seg, φ]
      rw [weightedSegreEmb_X_eq', show weightedSegreEquiv M.N M_gen k_seg ν_i = (α_i, l₀) by simp [ν_i], map_mul]
      have hxmon : xMonomial ℂ α_i.1 =
          (MvPolynomial.X (Sum.inl (0 : Fin (M.N + 1))) : BihomRing M.N M_gen) ^ (k_seg - 1) *
            MvPolynomial.X (Sum.inl i) := by
        dsimp only [α_i]; unfold xMonomial
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hxmon, map_mul, map_pow]
      simp [evalCurve, M.basisSec_zero, div_self hgl₀]
    have hrange_in : ∀ r : EllipticAffineRing ℂ A_c B_c m, Γ.toFuncField r ∈ Algebra.adjoin ℂ (Set.range s_seg) := by
      intro r
      obtain ⟨P, rfl⟩ := hphi r
      induction P using MvPolynomial.induction_on with
      | C c =>
        have hC : Γ.toFuncField (M.phi (MvPolynomial.C c)) = algebraMap ℂ Γ.FuncField c := by
          change (Γ.toFuncField.comp M.phi) (algebraMap ℂ (PolyRing ℂ M.N) c) = _
          exact AlgHom.commutes _ c
        rw [hC]; exact Subalgebra.algebraMap_mem _ c
      | add p q hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        exact Subalgebra.mul_mem _ hp (by simpa [ConcreteProjectiveModel.phi] using hbasis_in i)
    intro f
    obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := EllipticAffineRing ℂ A_c B_c m ⧸ Γ.p) f
    rcases Ideal.Quotient.mk_surjective a with ⟨ra, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨rb, rfl⟩
    have hrb_ne : Γ.toFuncField rb ≠ 0 := by
      have hb_ne : Ideal.Quotient.mk Γ.p rb ≠ 0 := nonZeroDivisors.ne_zero hb_mem
      exact (map_ne_zero_iff _ (IsFractionRing.injective (EllipticAffineRing ℂ A_c B_c m ⧸ Γ.p) Γ.FuncField)).mpr hb_ne
    exact ⟨Γ.toFuncField ra, Γ.toFuncField rb, hrange_in ra, hrange_in rb, hrb_ne, hab.symm⟩
  -- Compute `tuplePoleDivisor Γ s_seg = k_seg • D_X + D_Y`.
  have hD_seg_eq : ∀ v : ProjPlace Γ, tuplePoleDivisor Γ s_seg v = k_seg * D_X v + D_Y v := by
    intro v
    apply le_antisymm
    · rw [tuplePoleDivisor_apply, Finset.sup_le_iff]
      intro ν _
      have hmem := evalCurve_mem_riemannRochSpace M gens l₀ Γ
        (weightedSegreEmb_isBihomogeneous (N := M.N) (M_gen := M_gen) (k_seg := k_seg)
          (MvPolynomial.isHomogeneous_X ℂ ν)) v
      have h1 : ((-( (k_seg * D_X v + D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (s_seg ν)).orderTop := by
        simpa [s_seg, φ, D_X, D_Y, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmem
      exact poleOrd_le_of_neg_le_orderTop Γ v h1
    · obtain ⟨i_v, _, hi_v⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i : Fin (M.N + 1) => poleOrd Γ v (Γ.toFuncField (M.basisSec i)))
      obtain ⟨r_v, _, hr_v⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun r : Fin (M_gen + 1) => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))
      let i_v' : Fin (M.N + 1) := if D_X v = 0 then 0 else i_v
      let r_v' : Fin (M_gen + 1) := if D_Y v = 0 then l₀ else r_v
      have hbi'_ne : Γ.toFuncField (M.basisSec i_v') ≠ 0 := by
        dsimp only [i_v']; split_ifs with h0
        · rw [M.basisSec_zero, map_one]; exact one_ne_zero
        · intro hzero; rw [hzero, poleOrd, placeOrder, map_zero, HahnSeries.orderTop_zero] at hi_v
          exact h0 (by dsimp only [D_X]; rw [tuplePoleDivisor_apply]; exact hi_v)
      have hgr'_ne : Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := by
        dsimp only [r_v']; split_ifs with h0
        · rw [div_self hgl₀]; exact one_ne_zero
        · intro hzero; rw [hzero, poleOrd, placeOrder, map_zero, HahnSeries.orderTop_zero] at hr_v
          exact h0 (by dsimp only [D_Y]; rw [tuplePoleDivisor_apply]; exact hr_v)
      have hbi'_ord : (projEmbed Γ v (Γ.toFuncField (M.basisSec i_v'))).orderTop = ((-(D_X v : ℤ) : ℤ) : WithTop ℤ) := by
        rw [projEmbed_orderTop_eq_placeOrder Γ v hbi'_ne]; congr 1
        dsimp only [i_v']; split_ifs with h0
        · rw [h0, M.basisSec_zero, map_one]; simp [placeOrder]
        · have hDX_eq : D_X v = poleOrd Γ v (Γ.toFuncField (M.basisSec i_v)) := hi_v
          unfold poleOrd at hDX_eq; omega
      have hgr'_ord : (projEmbed Γ v (Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀)))).orderTop =
          ((-(D_Y v : ℤ) : ℤ) : WithTop ℤ) := by
        rw [projEmbed_orderTop_eq_placeOrder Γ v hgr'_ne]; congr 1
        dsimp only [r_v']; split_ifs with h0
        · rw [h0, div_self hgl₀]; simp [placeOrder]
        · have hDY_eq : D_Y v = poleOrd Γ v (Γ.toFuncField (M.phi (gens r_v)) / Γ.toFuncField (M.phi (gens l₀))) := hr_v
          unfold poleOrd at hDY_eq; omega
      let α_v' : DegIndex M.N k_seg := ⟨Finsupp.single i_v' k_seg, by simp⟩
      let ν_v' : Fin (N' + 1) := (weightedSegreEquiv M.N M_gen k_seg).symm (α_v', r_v')
      have hνv'_val : s_seg ν_v' =
          (Γ.toFuncField (M.basisSec i_v')) ^ k_seg *
            (Γ.toFuncField (M.phi (gens r_v')) / Γ.toFuncField (M.phi (gens l₀))) := by
        dsimp only [s_seg, φ]
        rw [weightedSegreEmb_X_eq', show weightedSegreEquiv M.N M_gen k_seg ν_v' = (α_v', r_v') by simp [ν_v'], map_mul]
        have hxmon : xMonomial ℂ α_v'.1 = (MvPolynomial.X (Sum.inl i_v') : BihomRing M.N M_gen) ^ k_seg := by
          dsimp only [α_v']; unfold xMonomial
          rw [Finsupp.mapDomain_single, MvPolynomial.X_pow_eq_monomial]
        rw [hxmon, map_pow]; simp [evalCurve]
      have hord_ν : (projEmbed Γ v (s_seg ν_v')).orderTop = ((-( (k_seg * D_X v + D_Y v : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
        rw [hνv'_val, map_mul, map_pow, SmoothCurveModel.orderTop_mul_eq, SmoothCurveModel.orderTop_pow_eq,
          hbi'_ord, hgr'_ord, ← WithTop.coe_nsmul, ← WithTop.coe_add]
        congr 1; simp only [nsmul_eq_mul]; push_cast; ring
      have hν_ne : s_seg ν_v' ≠ 0 := by rw [hνv'_val]; exact mul_ne_zero (pow_ne_zero k_seg hbi'_ne) hgr'_ne
      have hpole_ν : poleOrd Γ v (s_seg ν_v') = k_seg * D_X v + D_Y v := by
        rw [projEmbed_orderTop_eq_placeOrder Γ v hν_ne] at hord_ν
        have h1 : placeOrder Γ v (s_seg ν_v') = -( (k_seg * D_X v + D_Y v : ℕ) : ℤ) := WithTop.coe_injective hord_ν
        unfold poleOrd; rw [h1]; omega
      rw [← hpole_ν, tuplePoleDivisor_apply]
      exact Finset.le_sup (f := fun ν => poleOrd Γ v (s_seg ν)) (Finset.mem_univ ν_v')
  have hdeg_seg : ∑ v ∈ (tuplePoleDivisor Γ s_seg).support, tuplePoleDivisor Γ s_seg v =
      k_seg * (∑ v ∈ D_X.support, D_X v) + (∑ v ∈ D_Y.support, D_Y v) := by
    let S : Finset (ProjPlace Γ) := D_X.support ∪ D_Y.support
    have hsub : (tuplePoleDivisor Γ s_seg).support ⊆ S := by
      intro v hv; rw [Finsupp.mem_support_iff, hD_seg_eq v] at hv
      by_contra hnot
      rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
      rw [hnot.1, hnot.2] at hv; simp at hv
    rw [Finset.sum_subset hsub (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
    simp_rw [hD_seg_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_subset Finset.subset_union_left (fun v _ hv => Finsupp.notMem_support_iff.mp hv),
      ← Finset.sum_subset Finset.subset_union_right (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
  obtain ⟨C, hC⟩ := span_prod_finrank_ge Γ s_seg ν₀ hs₀ hfrac
  rw [hdeg_seg] at hC
  refine ⟨C, fun m' => ?_⟩
  refine le_trans (hC m') (Nat.add_le_add_right ?_ C)
  -- Show `finrank ℂ (prodSpan Γ s_seg m') ≤ finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ)))`.
  let M₀ := bihomSliceModule I_bihom hMem.1 k_seg 0 0
  let evQ : (BihomRing M.N M_gen ⧸ I_bihom) →ₐ[ℂ] Γ.FuncField :=
    Ideal.Quotient.liftₐ I_bihom (evalCurve M gens l₀ Γ)
      (le_ker_evalCurve hk_seg M hphi gens hgens_hom I_bihom hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp)
  have hφν₀_not : φ (MvPolynomial.X ν₀) ∉ I_bihom := by
    intro hmem
    have h1 := le_ker_evalCurve hk_seg M hphi gens hgens_hom I_bihom hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp _ hmem
    change s_seg ν₀ = 0 at h1
    rw [hs₀] at h1; exact one_ne_zero h1
  obtain ⟨hM₀_fin, hM₀_le⟩ := bihomSlice_piece_finrank_le_cechH0 hk_seg I_bihom hMem.1 hPrime ν₀ hφν₀_not m'
  have _ : Module.Finite ℂ (M₀.piece (m' : ℤ)) := hM₀_fin
  let pieceToFunc : M₀.piece (m' : ℤ) →ₗ[ℂ] Γ.FuncField := {
    toFun := fun x => evQ x.1.1
    map_add' := fun x y => map_add evQ x.1.1 y.1.1
    map_smul' := fun c x => map_smul evQ c x.1.1
  }
  have hspan_le_range : prodSpan Γ s_seg m' ≤ LinearMap.range pieceToFunc := by
    rw [prodSpan, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    let P : PolyRing ℂ N' := ∏ k : Fin m', MvPolynomial.X (f k)
    have hP_hom : P.IsHomogeneous m' := by
      have hgen : ∀ S : Finset (Fin m'),
          (∏ k ∈ S, (MvPolynomial.X (f k) : PolyRing ℂ N')).IsHomogeneous S.card := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (N' + 1)) ℂ
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℂ (f a)).mul ih
      simpa using hgen Finset.univ
    have hφP_bihom : IsBihomogeneous (φ P) (m' * k_seg) m' :=
      weightedSegreEmb_isBihomogeneous hP_hom
    let x_sub : M₀.carrier := ⟨Ideal.Quotient.mk I_bihom (φ P), fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hφP_bihom] at hne
      split_ifs at hne with heq
      · exact ⟨(m' : ℤ), by push_cast [heq.1]; ring, by push_cast [heq.2]; ring⟩
      · exact absurd (map_zero _) hne⟩
    have hx_mem : x_sub ∈ M₀.piece (m' : ℤ) := by
      change Ideal.Quotient.mk I_bihom (φ P) ∈ bihomQuotPiece I_bihom hMem.1 (0 + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ))
      simpa using mk_mem_bihomQuotPiece (I := I_bihom) (hI := hMem.1) hφP_bihom
    refine ⟨⟨x_sub, hx_mem⟩, ?_⟩
    change evalCurve M gens l₀ Γ (φ (∏ k : Fin m', MvPolynomial.X (f k))) = _
    rw [map_prod, map_prod]
  calc Module.finrank ℂ (prodSpan Γ s_seg m')
      ≤ Module.finrank ℂ (LinearMap.range pieceToFunc) := Submodule.finrank_mono hspan_le_range
    _ ≤ Module.finrank ℂ (M₀.piece (m' : ℤ)) := LinearMap.finrank_range_le pieceToFunc
    _ ≤ Module.finrank ℂ (CechH 0 (M₀.twist (m' : ℤ))) := hM₀_le

end CurveEvalAndCechH0


/-! ### Section 4: Exact Normalization–Euler Comparison (`A_geom` and `E_geom`) -/

section NormalizationEulerComparison

variable {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Elementary linear-growth comparison: if `(n : ℝ) * a ≤ (n : ℝ) * b + K` for all `n ≥ N₀`,
then `a ≤ b`. -/
private lemma le_of_linear_bound {a b K : ℝ} {N₀ : ℕ}
    (h : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) * a ≤ (n : ℝ) * b + K) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < a - b := sub_pos.mpr hlt
  let n : ℕ := max N₀ (Nat.floor (max K 0 / (a - b)) + 1)
  have hn_ge : N₀ ≤ n := le_max_left _ _
  have hn_gt : max K 0 / (a - b) < (n : ℝ) := by
    calc max K 0 / (a - b)
        < ((Nat.floor (max K 0 / (a - b)) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
      _ ≤ (n : ℝ) := by exact_mod_cast le_max_right N₀ _
  have hmul : max K 0 < (n : ℝ) * (a - b) := (div_lt_iff₀ hdiff).mp hn_gt
  have hK : K ≤ max K 0 := le_max_left K 0
  have hstep := h n hn_ge
  linarith

/-- Helper: extract the linear coefficients `c₁, c₀, c_const` of a degree `≤ 1` bivariate Euler
polynomial `Q` on a 1-dimensional curve `I_bihom`. -/
private lemma bivariate_euler_linear_decomp
    {N k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    let c₁ := Q.coeff (Finsupp.single (0 : Fin 2) 1)
    let c₀ := Q.coeff (Finsupp.single (1 : Fin 2) 1)
    let c_const := Q.coeff 0
    (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a b : ℝ) =
      (c₁ : ℝ) * (a : ℝ) - (c₀ : ℝ) * (b : ℝ) + (c_const : ℝ)) ∧
    snapperKleimanCoeffs 1 Q 1 = (c₁ : ℝ) ∧
    snapperKleimanCoeffs 1 Q 0 = (c₀ : ℝ) := by
  have hQ_deg : Q.totalDegree ≤ 1 := by
    rcases exists_bivariate_poly_of_diff_vanish 1
      (fun a b => bihomEulerChar hk_seg I_bihom hI a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hI i j (by rw [hdim1]; exact hij) a b)
      with ⟨Q', hQ'_deg, hQ'_eval⟩
    have hQ_eq : Q = Q' := by
      apply sub_eq_zero.mp; apply mvPoly2_eq_zero_of_eval_int; intro a b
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
    rw [Finset.sum_subset hsupp_sub (fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he])]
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
  refine ⟨fun a b => ?_, by simp [snapperKleimanCoeffs, c₁], by simp [snapperKleimanCoeffs, c₀]⟩
  have h1 := hQ a (-b)
  rw [neg_neg, hQ_lin] at h1
  have h2 := congrArg (Rat.cast (K := ℝ)) h1
  push_cast at h2
  linarith

/-- **Simultaneous Exact Normalization–Euler Identity (`exact_A_geom_and_O01_identities`):**
On any 1-dimensional prime horizontal curve `I_bihom` on the embedded subvariety blow-up with
`X 0 ∉ I_base` and `gens l₀ ∉ I_base`:
1. `A_geom · C = deg(D_X) = modelProjDegree M Γ`, and
2. `O(0, 1) · C = -(snapperKleimanCoeffs 1 Q 0) = deg(D_Y)`. -/
theorem exact_A_geom_and_O01_identities
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (l₀ : Fin (M_gen + 1))
    (hl₀ : gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
    let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
    snapperKleimanCoeffs 1 Q 1 = ((∑ v ∈ D_X.support, D_X v : ℕ) : ℝ) ∧
    -(snapperKleimanCoeffs 1 Q 0) = ((∑ v ∈ D_Y.support, D_Y v : ℕ) : ℝ) := by
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  let degX : ℕ := ∑ v ∈ D_X.support, D_X v
  let degY : ℕ := ∑ v ∈ D_Y.support, D_Y v
  obtain ⟨hchi_lin, hsk1, hsk0⟩ := bivariate_euler_linear_decomp hk_seg I_bihom hMem.1 hdim1 Q hQ
  set c₁ := Q.coeff (Finsupp.single (0 : Fin 2) 1)
  set c₀ := Q.coeff (Finsupp.single (1 : Fin 2) 1)
  set c_const := Q.coeff 0
  -- Fact 1: `(c₁ : ℝ) * k_seg - (c₀ : ℝ) = k_seg * degX + degY` from the `(0, 0)`-diagonal.
  obtain ⟨m₀_diag, hm₀_diag⟩ := bihomEulerChar_eq_finrank_cechH0_eventually hk_seg I_bihom hMem.1 0 0
  obtain ⟨C_diag, hC_diag⟩ := cechH0_diag_finrank_ge hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp
  have hdiag_le : (c₁ : ℝ) * (k_seg : ℝ) - (c₀ : ℝ) ≤ (k_seg : ℝ) * (degX : ℝ) + (degY : ℝ) := by
    apply le_of_linear_bound (K := 1 - (c_const : ℝ)) (N₀ := m₀_diag.toNat)
    intro m' hm'
    have hm'_ge : m₀_diag ≤ (m' : ℤ) := by omega
    have hchi := hm₀_diag (m' : ℤ) hm'_ge
    have hlin := hchi_lin (0 + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ))
    have hub := cechH0_finrank_le_riemannRoch hk_seg M hphi gens hgens_hom I_bihom
      hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp 0 0 (m' : ℤ) (by positivity) (by positivity)
    have hchiR : (bihomEulerChar hk_seg I_bihom hMem.1 (0 + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ)) : ℝ) =
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) : ℝ) := by
      exact_mod_cast hchi
    have hubR : (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) : ℝ) ≤
        ((m' * k_seg : ℕ) : ℝ) * (degX : ℝ) + (m' : ℝ) * (degY : ℝ) + 1 := by
      have h1 : (0 + (m' : ℤ) * (k_seg : ℤ)).toNat = m' * k_seg := by
        have : (0 : ℤ) + (m' : ℤ) * (k_seg : ℤ) = ((m' * k_seg : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      have h2 : (0 + (m' : ℤ)).toNat = m' := by simp
      rw [h1, h2] at hub
      exact_mod_cast hub
    rw [hlin] at hchiR
    push_cast at hchiR hubR
    linarith
  have hdiag_ge : (k_seg : ℝ) * (degX : ℝ) + (degY : ℝ) ≤ (c₁ : ℝ) * (k_seg : ℝ) - (c₀ : ℝ) := by
    apply le_of_linear_bound (K := (C_diag : ℝ) + (c_const : ℝ)) (N₀ := m₀_diag.toNat)
    intro m' hm'
    have hm'_ge : m₀_diag ≤ (m' : ℤ) := by omega
    have hchi := hm₀_diag (m' : ℤ) hm'_ge
    have hlin := hchi_lin (0 + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ))
    have hlb := hC_diag m'
    have hchiR : (bihomEulerChar hk_seg I_bihom hMem.1 (0 + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ)) : ℝ) =
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) : ℝ) := by
      exact_mod_cast hchi
    have hlbR : (m' : ℝ) * ((k_seg : ℝ) * (degX : ℝ) + (degY : ℝ)) ≤
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 0).twist (m' : ℤ))) : ℝ) + (C_diag : ℝ) := by
      exact_mod_cast hlb
    rw [hlin] at hchiR
    push_cast at hchiR
    linarith
  have hdiag_eq : (c₁ : ℝ) * (k_seg : ℝ) - (c₀ : ℝ) = (k_seg : ℝ) * (degX : ℝ) + (degY : ℝ) :=
    le_antisymm hdiag_le hdiag_ge
  -- Fact 2: `(c₁ : ℝ) ≤ (degX : ℝ)` from `(p, 0)` slices.
  have hc1_le : (c₁ : ℝ) ≤ (degX : ℝ) := by
    apply le_of_linear_bound (K := 1 - (c_const : ℝ)) (N₀ := 0)
    intro p _
    obtain ⟨m₀_p, hm₀_p⟩ := bihomEulerChar_eq_finrank_cechH0_eventually hk_seg I_bihom hMem.1 (p : ℤ) 0
    let m' : ℕ := m₀_p.toNat
    have hm'_ge : m₀_p ≤ (m' : ℤ) := by dsimp [m']; omega
    have hchi := hm₀_p (m' : ℤ) hm'_ge
    have hlin := hchi_lin ((p : ℤ) + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ))
    have hub := cechH0_finrank_le_riemannRoch hk_seg M hphi gens hgens_hom I_bihom
      hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp (p : ℤ) 0 (m' : ℤ) (by positivity) (by positivity)
    have hchiR : (bihomEulerChar hk_seg I_bihom hMem.1 ((p : ℤ) + (m' : ℤ) * (k_seg : ℤ)) (0 + (m' : ℤ)) : ℝ) =
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg (p : ℤ) 0).twist (m' : ℤ))) : ℝ) := by
      exact_mod_cast hchi
    have hubR : (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg (p : ℤ) 0).twist (m' : ℤ))) : ℝ) ≤
        ((p + m' * k_seg : ℕ) : ℝ) * (degX : ℝ) + (m' : ℝ) * (degY : ℝ) + 1 := by
      have h1 : ((p : ℤ) + (m' : ℤ) * (k_seg : ℤ)).toNat = p + m' * k_seg := by
        have : (p : ℤ) + (m' : ℤ) * (k_seg : ℤ) = ((p + m' * k_seg : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      have h2 : (0 + (m' : ℤ)).toNat = m' := by simp
      rw [h1, h2] at hub
      exact_mod_cast hub
    rw [hlin] at hchiR
    push_cast at hchiR hubR
    nlinarith
  -- Fact 3: `-(c₀ : ℝ) ≤ (degY : ℝ)` from `(0, q)` slices.
  have hc0_le : -(c₀ : ℝ) ≤ (degY : ℝ) := by
    apply le_of_linear_bound (K := 1 - (c_const : ℝ)) (N₀ := 0)
    intro q _
    obtain ⟨m₀_q, hm₀_q⟩ := bihomEulerChar_eq_finrank_cechH0_eventually hk_seg I_bihom hMem.1 0 (q : ℤ)
    let m' : ℕ := m₀_q.toNat
    have hm'_ge : m₀_q ≤ (m' : ℤ) := by dsimp [m']; omega
    have hchi := hm₀_q (m' : ℤ) hm'_ge
    have hlin := hchi_lin (0 + (m' : ℤ) * (k_seg : ℤ)) ((q : ℤ) + (m' : ℤ))
    have hub := cechH0_finrank_le_riemannRoch hk_seg M hphi gens hgens_hom I_bihom
      hMem hRoot hPrime hX0 l₀ hl₀ Γ hΓp 0 (q : ℤ) (m' : ℤ) (by positivity) (by positivity)
    have hchiR : (bihomEulerChar hk_seg I_bihom hMem.1 (0 + (m' : ℤ) * (k_seg : ℤ)) ((q : ℤ) + (m' : ℤ)) : ℝ) =
        (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 (q : ℤ)).twist (m' : ℤ))) : ℝ) := by
      exact_mod_cast hchi
    have hubR : (Module.finrank ℂ (CechH 0 ((bihomSliceModule I_bihom hMem.1 k_seg 0 (q : ℤ)).twist (m' : ℤ))) : ℝ) ≤
        ((m' * k_seg : ℕ) : ℝ) * (degX : ℝ) + ((q + m' : ℕ) : ℝ) * (degY : ℝ) + 1 := by
      have h1 : (0 + (m' : ℤ) * (k_seg : ℤ)).toNat = m' * k_seg := by
        have : (0 : ℤ) + (m' : ℤ) * (k_seg : ℤ) = ((m' * k_seg : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      have h2 : ((q : ℤ) + (m' : ℤ)).toNat = q + m' := by
        have : (q : ℤ) + (m' : ℤ) = ((q + m' : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      rw [h1, h2] at hub
      exact_mod_cast hub
    rw [hlin] at hchiR
    push_cast at hchiR hubR
    nlinarith
  have hk_pos : (1 : ℝ) ≤ (k_seg : ℝ) := by exact_mod_cast hk_seg
  rw [hsk1, hsk0]
  constructor
  · nlinarith
  · nlinarith

/-- **Exact `A_geom` Identity (`A_geom_eq_modelProjDegree`):**
`snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) = modelProjDegree M Γ`. -/
theorem A_geom_eq_modelProjDegree
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hgens_nz : ∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
      modelProjDegree M Γ := by
  rcases hgens_nz with ⟨l₀, hl₀⟩
  obtain ⟨hA, _⟩ := exact_A_geom_and_O01_identities hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hdim1 hX0 l₀ hl₀ Γ hΓp Q hQ
  have hA_form : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) =
      snapperKleimanCoeffs 1 Q 1 := by
    rw [A_geom, A_div2, snapperKleimanForm_constArg, Fin.sum_univ_two]; simp
  rw [hA_form, hA]
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  unfold modelProjDegree
  have hDX_eq : ∀ v : ProjPlace Γ, (D_X v : ℝ) = (localModelPoleOrd M Γ v : ℝ) := fun v => by
    simp [D_X, tuplePoleDivisor_apply, localModelPoleOrd]
  rw [finsum_eq_sum_of_support_subset _ (s := D_X.support) (fun v hv => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    rw [Function.mem_support, ← hDX_eq v, Nat.cast_ne_zero] at hv; exact hv)]
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => hDX_eq v

/-- **Required Theorem 1 (`modelProjDegree_le_A_geom`):**
`modelProjDegree M Γ ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)`. -/
theorem modelProjDegree_le_A_geom
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hgens_nz : ∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    modelProjDegree M Γ ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) :=
  (A_geom_eq_modelProjDegree hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hdim1 hX0 hgens_nz Γ hΓp Q hQ).ge

/-- Local blow-up vanishing multiplicity of `gens` relative to `O(k₀_gen)` at a place `v : ProjPlace Γ`:
`k₀_gen * localModelPoleOrd M Γ v + min_{r : Γ.toFuncField (M.phi (gens r)) ≠ 0} placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))`. -/
def localGenOrd
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k₀_gen : ℕ)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) : ℕ :=
  let S_nz := Finset.univ.filter (fun r : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens r)) ≠ 0)
  if h : S_nz.Nonempty then
    S_nz.inf' h fun r =>
      ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat
  else 0

/-- Exact integer identity for `localGenOrd` at every place `v : ProjPlace Γ`:
`(localGenOrd M gens k₀_gen Γ v : ℤ) = k₀_gen * D_X v - D_Y v + placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀)))`. -/
lemma localGenOrd_int_eq
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    (l₀ : Fin (M_gen + 1)) (hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0)
    (v : ProjPlace Γ) :
    let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
    let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
    (localGenOrd M gens k₀_gen Γ v : ℤ) =
      (k₀_gen : ℤ) * (D_X v : ℤ) - (D_Y v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) := by
  let S_nz := Finset.univ.filter (fun r : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens r)) ≠ 0)
  have hSnz : S_nz.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hgl₀⟩⟩
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  have hDX_v : localModelPoleOrd M Γ v = D_X v := rfl
  -- For every `r ∈ S_nz`, `0 ≤ k₀_gen * D_X v + placeOrder Γ v (g_r)`.
  have hnn : ∀ r ∈ S_nz,
      0 ≤ (k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) := by
    intro r hr
    have hgr_ne : Γ.toFuncField (M.phi (gens r)) ≠ 0 := (Finset.mem_filter.mp hr).2
    have hmem := evalCurve_mem_riemannRochSpace M gens l₀ Γ
      (xEmbed_isBihomogeneous (M_gen := M_gen) (hgens_hom r)) v
    rw [evalCurve_xEmbed] at hmem
    rw [projEmbed_orderTop_eq_placeOrder Γ v hgr_ne, WithTop.coe_le_coe] at hmem
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero] at hmem
    change -((k₀_gen * D_X v : ℕ) : ℤ) ≤ placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) at hmem
    rw [hDX_v]; push_cast at hmem ⊢; omega
  -- Also `D_Y v` is achieved on `S_nz` and equals `sup'_{r ∈ S_nz} (placeOrder g_{l₀} - placeOrder g_r)`.
  have hord_div : ∀ r ∈ S_nz,
      placeOrder Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))) =
        placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) - placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) := by
    intro r hr
    have hgr_ne : Γ.toFuncField (M.phi (gens r)) ≠ 0 := (Finset.mem_filter.mp hr).2
    have hmul := congrArg (fun z => (projEmbed Γ v z).orderTop)
      (div_mul_cancel₀ (Γ.toFuncField (M.phi (gens r))) hgl₀)
    rw [map_mul, SmoothCurveModel.orderTop_mul_eq,
      projEmbed_orderTop_eq_placeOrder Γ v (div_ne_zero hgr_ne hgl₀),
      projEmbed_orderTop_eq_placeOrder Γ v hgl₀,
      projEmbed_orderTop_eq_placeOrder Γ v hgr_ne, ← WithTop.coe_add] at hmul
    have h1 := WithTop.coe_injective hmul
    omega
  have hDY_eq : (D_Y v : ℤ) =
      placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) -
        S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) := by
    apply le_antisymm
    · have hle : ∀ r : Fin (M_gen + 1),
          (poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))) : ℤ) ≤
            placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) -
              S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) := by
        intro r
        by_cases hr : r ∈ S_nz
        · have h1 := hord_div r hr
          have hinf_le : S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) ≤
              placeOrder Γ v (Γ.toFuncField (M.phi (gens r))) := Finset.inf'_le _ hr
          have hinf_le0 : S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) ≤
              placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) :=
            Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hgl₀⟩)
          unfold poleOrd; rw [h1]; omega
        · have hgr0 : Γ.toFuncField (M.phi (gens r)) = 0 := by
            by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
          have hinf_le0 : S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) ≤
              placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) :=
            Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hgl₀⟩)
          have hp0 : poleOrd Γ v 0 = 0 :=
            poleOrd_eq_zero_of_orderTop_nonneg Γ v (by rw [map_zero]; simp)
          rw [hgr0, zero_div, hp0]; omega
      obtain ⟨r_max, _, hr_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun r : Fin (M_gen + 1) => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))
      have hDY_val : D_Y v = Finset.univ.sup (fun r => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))) := by
        simp [D_Y, tuplePoleDivisor_apply]
      rw [hDY_val, hr_max]
      exact hle r_max
    · obtain ⟨r_min, hr_min, hmin⟩ := Finset.exists_mem_eq_inf' hSnz
        (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r))))
      rw [hmin]
      have h1 : poleOrd Γ v (Γ.toFuncField (M.phi (gens r_min)) / Γ.toFuncField (M.phi (gens l₀))) ≤ D_Y v :=
        Finset.le_sup (f := fun r => poleOrd Γ v (Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀))))
          (Finset.mem_univ r_min)
      have h2 := hord_div r_min hr_min
      have h3 : (poleOrd Γ v (Γ.toFuncField (M.phi (gens r_min)) / Γ.toFuncField (M.phi (gens l₀))) : ℤ) ≤ (D_Y v : ℤ) := by
        exact_mod_cast h1
      unfold poleOrd at h3; rw [h2] at h3; omega
  unfold localGenOrd
  dsimp only
  rw [dif_pos hSnz]
  have hinf_cast : ((S_nz.inf' hSnz fun r =>
        ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat : ℕ) : ℤ) =
      (k₀_gen : ℤ) * (D_X v : ℤ) + S_nz.inf' hSnz (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) := by
    apply le_antisymm
    · obtain ⟨r_min, hr_min, hmin⟩ := Finset.exists_mem_eq_inf' hSnz
        (fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r))))
      rw [hmin]
      have hle := Finset.inf'_le (f := fun r =>
        ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat) hr_min
      have hle' : ((S_nz.inf' hSnz fun r =>
            ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat : ℕ) : ℤ) ≤
          (((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r_min)))).toNat : ℤ) := by
        exact_mod_cast hle
      have hnn' := hnn r_min hr_min
      rw [Int.toNat_of_nonneg hnn', hDX_v] at hle'
      exact hle'
    · obtain ⟨r_min, hr_min, hmin⟩ := Finset.exists_mem_eq_inf' hSnz
        (fun r => ((k₀_gen * localModelPoleOrd M Γ v : ℤ) + placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))).toNat)
      rw [hmin, Int.toNat_of_nonneg (hnn r_min hr_min), hDX_v]
      have hle := Finset.inf'_le (f := fun r => placeOrder Γ v (Γ.toFuncField (M.phi (gens r)))) hr_min
      linarith
  rw [hinf_cast, hDY_eq]; ring

/-- Finiteness of the support of `localGenOrd M gens k₀_gen Γ`. -/
lemma localGenOrd_support_finite
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) :
    (Function.support (fun v : ProjPlace Γ => localGenOrd M gens k₀_gen Γ v)).Finite := by
  let S_nz := Finset.univ.filter (fun r : Fin (M_gen + 1) => Γ.toFuncField (M.phi (gens r)) ≠ 0)
  by_cases hSnz : S_nz.Nonempty
  · rcases hSnz with ⟨l₀, hl₀⟩
    have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := (Finset.mem_filter.mp hl₀).2
    let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
    let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
    obtain ⟨hsupp_l₀, _, _⟩ := projPlace_sum_order_eq_zero Γ hgl₀
    refine ((D_X.support.finite_toSet.union D_Y.support.finite_toSet).union hsupp_l₀).subset fun v hv => ?_
    rw [Function.mem_support] at hv
    by_contra hnot
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Function.mem_support, not_or, not_not] at hnot
    have heq := localGenOrd_int_eq M gens hgens_hom Γ l₀ hgl₀ v
    dsimp only at heq
    rw [hnot.1.1, hnot.1.2, hnot.2] at heq
    simp at heq
    exact hv heq
  · have hall0 : ∀ v : ProjPlace Γ, localGenOrd M gens k₀_gen Γ v = 0 := fun v => by
      unfold localGenOrd; dsimp only; rw [dif_neg hSnz]
    simp [hall0]

/-- Finite support `Finset (ProjPlace Γ)` of `localGenOrd M gens k₀_gen Γ`. -/
def localGenSupport
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) : Finset (ProjPlace Γ) :=
  (localGenOrd_support_finite M gens hgens_hom Γ).toFinset

/-- **Exact `E_geom` Identity (`E_geom_eq_sum_local_gen_vanishing`):**
`snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) = ∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℝ)`. -/
theorem E_geom_eq_sum_local_gen_vanishing
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hgens_nz : ∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) =
      ∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℝ) := by
  rcases hgens_nz with ⟨l₀, hl₀⟩
  have hSub := memSubvarietyBlowupBihom_of_root_le M gens k_seg hMem hRoot
  have hgl₀ : Γ.toFuncField (M.phi (gens l₀)) ≠ 0 := fun h0 =>
    hl₀ ((toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hMem.1 hPrime hSub.2 hX0 Γ hΓp (hgens_hom l₀)).mp h0)
  obtain ⟨hA, hO01⟩ := exact_A_geom_and_O01_identities hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hdim1 hX0 l₀ hl₀ Γ hΓp Q hQ
  have hE_form := (curve_geom_coeffs_nonneg (k₀_gen := k₀_gen) (σ := 0) hk_seg I_bihom hMem.1 hMem.2.1 hdim1 Q hQ).2.2.1
  rw [hE_form, hA]
  let D_X := tuplePoleDivisor Γ (fun i => Γ.toFuncField (M.basisSec i))
  let D_Y := tuplePoleDivisor Γ (fun r => Γ.toFuncField (M.phi (gens r)) / Γ.toFuncField (M.phi (gens l₀)))
  have hc0_eq : snapperKleimanCoeffs 1 Q 0 = -((∑ v ∈ D_Y.support, D_Y v : ℕ) : ℝ) := by linarith
  rw [hc0_eq]
  obtain ⟨hsupp_l₀, hsum_l₀, _⟩ := projPlace_sum_order_eq_zero Γ hgl₀
  let S : Finset (ProjPlace Γ) := localGenSupport M gens hgens_hom Γ ∪ D_X.support ∪ D_Y.support ∪ hsupp_l₀.toFinset
  have hsum_int : (∑ v ∈ S, (localGenOrd M gens k₀_gen Γ v : ℤ)) =
      (k₀_gen : ℤ) * (∑ v ∈ S, (D_X v : ℤ)) - (∑ v ∈ S, (D_Y v : ℤ)) +
        ∑ v ∈ S, placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => localGenOrd_int_eq M gens hgens_hom Γ l₀ hgl₀ v
  have hsum_l0_S : (∑ v ∈ S, placeOrder Γ v (Γ.toFuncField (M.phi (gens l₀)))) = 0 := by
    rw [← finsum_eq_sum_of_support_subset _ (s := S) (fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_l₀.mem_toFinset.mpr hv)))]
    exact hsum_l₀
  have hsum_gen_S : (∑ v ∈ S, (localGenOrd M gens k₀_gen Γ v : ℤ)) =
      ∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) ?_
    intro v _ hv
    have h0 : localGenOrd M gens k₀_gen Γ v = 0 := by
      by_contra hne; exact hv ((localGenOrd_support_finite M gens hgens_hom Γ).mem_toFinset.mpr hne)
    simp [h0]
  have hsum_DX_S : (∑ v ∈ S, (D_X v : ℤ)) = ∑ v ∈ D_X.support, (D_X v : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) ?_
    intro v _ hv; simp [Finsupp.notMem_support_iff.mp hv]
  have hsum_DY_S : (∑ v ∈ S, (D_Y v : ℤ)) = ∑ v ∈ D_Y.support, (D_Y v : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left) ?_
    intro v _ hv; simp [Finsupp.notMem_support_iff.mp hv]
  rw [hsum_gen_S, hsum_DX_S, hsum_DY_S, hsum_l0_S, add_zero] at hsum_int
  have hsum_R := congrArg (Int.cast (R := ℝ)) hsum_int
  push_cast at hsum_R
  rw [Nat.cast_sum, Nat.cast_sum]
  dsimp only [D_X, D_Y] at hsum_R ⊢
  linarith

/-- **Required Theorem 2 (`E_geom_le_sum_local_gen_vanishing`):**
`snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤ ∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℝ)`. -/
theorem E_geom_le_sum_local_gen_vanishing
    {k_seg k₀_gen : ℕ} (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hRoot : subvarietyBlowupRoot M gens k_seg ≤ I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hdim1 : projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hgens_nz : ∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : ∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) :
    snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      ∑ v ∈ localGenSupport M gens hgens_hom Γ, (localGenOrd M gens k₀_gen Γ v : ℝ) :=
  (E_geom_eq_sum_local_gen_vanishing hk_seg M hphi gens hgens_hom I_bihom
    hMem hRoot hPrime hdim1 hX0 hgens_nz Γ hΓp Q hQ).le

set_option maxHeartbeats 600000 in
/-- **Automatic Non-Vanishing of `gens` on Horizontal Curves (`exists_gen_notMem_base_of_centreIdeal`):**
Whenever `gens` spans `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen` with
`∑ lam, (2 * d₀ lam + (∑ i, d_aff lam i) + 1) ≤ k₀_gen` and `Γ` is a 1-dimensional curve with
`Γ.p = baseProjIdeal M I_bihom`, `gens` cannot vanish identically on `Γ`:
`∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom`. -/
theorem exists_gen_notMem_base_of_centreIdeal
    {k₀_gen : ℕ}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hk₀_ge : (∑ lam : Λ, (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)) ≤ k₀_gen)
    (I_bihom : Ideal (BihomRing M.N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hPrime : I_bihom.IsPrime)
    (hI_X : baseModelIdeal M ≤ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (Γ : ConcreteCurveModel A_c B_c m) (hΓp : Γ.p = baseProjIdeal M I_bihom) :
    ∃ l₀ : Fin (M_gen + 1), gens l₀ ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom := by
  let I_base := Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  have hI_base_prime : I_base.IsPrime := Ideal.IsPrime.comap _
  -- Some `M.basisSec j` is nonconstant on `Γ` (otherwise all of `Γ.FuncField` is constant, contradicting `Γ.t`!).
  have hex_nonconst : ∃ j : Fin (M.N + 1), ∀ c : ℂ,
      MvPolynomial.X j - MvPolynomial.C c * MvPolynomial.X (0 : Fin (M.N + 1)) ∉ I_base := by
    by_contra hall
    push Not at hall
    choose c_j hc_j using hall
    have hbasis_const : ∀ j : Fin (M.N + 1), Γ.toFuncField (M.basisSec j) = algebraMap ℂ Γ.FuncField (c_j j) := by
      intro j
      have hhom : (MvPolynomial.X j - MvPolynomial.C (c_j j) * MvPolynomial.X (0 : Fin (M.N + 1)) :
          PolyRing ℂ M.N).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X ℂ j).sub
          (by simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))))
      have h0 := (toFuncField_phi_eq_zero_iff_mem_base M hphi I_bihom hI hPrime hI_X hX0 Γ hΓp hhom).mpr (hc_j j)
      rw [map_sub, map_mul, map_sub, map_mul] at h0
      have hX0_phi : Γ.toFuncField (M.phi (MvPolynomial.X (0 : Fin (M.N + 1)))) = 1 := by
        simp [ConcreteProjectiveModel.phi, M.basisSec_zero]
      have hC_phi : Γ.toFuncField (M.phi (MvPolynomial.C (c_j j))) = algebraMap ℂ Γ.FuncField (c_j j) := by
        change (Γ.toFuncField.comp M.phi) (algebraMap ℂ (PolyRing ℂ M.N) (c_j j)) = _
        exact AlgHom.commutes _ (c_j j)
      rw [hX0_phi, hC_phi, mul_one] at h0
      exact sub_eq_zero.mp (by simpa [ConcreteProjectiveModel.phi] using h0)
    have hall_const : ∀ r : EllipticAffineRing ℂ A_c B_c m, ∃ c : ℂ, Γ.toFuncField r = algebraMap ℂ Γ.FuncField c := by
      intro r
      obtain ⟨P_r, rfl⟩ := hphi r
      induction P_r using MvPolynomial.induction_on with
      | C c =>
        refine ⟨c, ?_⟩
        change (Γ.toFuncField.comp M.phi) (algebraMap ℂ (PolyRing ℂ M.N) c) = _
        exact AlgHom.commutes _ c
      | add p q hp hq =>
        rcases hp with ⟨c₁, hc₁⟩; rcases hq with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂, map_add]⟩
      | mul_X p j hp =>
        rcases hp with ⟨c₁, hc₁⟩
        exact ⟨c₁ * c_j j, by rw [map_mul, map_mul, hc₁, map_mul]; simp [ConcreteProjectiveModel.phi, hbasis_const j]⟩
    have hfunc_const : ∀ f : Γ.FuncField, ∃ c : ℂ, f = algebraMap ℂ Γ.FuncField c := by
      intro f
      obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := EllipticAffineRing ℂ A_c B_c m ⧸ Γ.p) f
      rcases Ideal.Quotient.mk_surjective a with ⟨ra, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨rb, rfl⟩
      obtain ⟨ca, hca⟩ := hall_const ra
      obtain ⟨cb, hcb⟩ := hall_const rb
      exact ⟨ca / cb, by rw [← hab, map_div₀]; exact congrArg₂ (· / ·) hca hcb⟩
    obtain ⟨c, hc⟩ := hfunc_const (Γ.ratFuncToFuncField RatFunc.X)
    have hX_eq : Γ.ratFuncToFuncField (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) = 0 := by
      rw [map_sub, hc]
      let _ := Γ.instAlgebraRatFuncFuncField
      have _ := ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
      have h1 : Γ.ratFuncToFuncField (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ Γ.FuncField c :=
        (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Γ.FuncField c).symm
      rw [h1, sub_self]
    have hXc0 : (RatFunc.X : RatFunc ℂ) - algebraMap ℂ (RatFunc ℂ) c = 0 :=
      RingHom.injective Γ.ratFuncToFuncField (by simpa using hX_eq)
    have hpoly0 : (Polynomial.X : Polynomial ℂ) - Polynomial.C c = 0 := by
      apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      rw [map_sub, RatFunc.algebraMap_X, map_zero]
      have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) = algebraMap ℂ (RatFunc ℂ) c := by
        rw [RatFunc.algebraMap_eq_C]; rfl
      rw [hC]; exact hXc0
    have hdeg := congrArg Polynomial.natDegree hpoly0
    simp at hdeg
  obtain ⟨j, hj⟩ := hex_nonconst
  let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1
  let D_tot : ℕ := ∑ lam : Λ, D lam
  let L : Λ → PolyRing ℂ M.N := fun lam =>
    MvPolynomial.X j - MvPolynomial.C (modelPoint M (P lam) j) * MvPolynomial.X 0
  let G : PolyRing ℂ M.N := MvPolynomial.X j ^ (k₀_gen - D_tot) * ∏ lam : Λ, L lam ^ D lam
  have hG_mem : G ∈ Ideal.span (Set.range gens) := by
    have hL_hom : ∀ lam, (L lam).IsHomogeneous 1 := fun lam =>
      (MvPolynomial.isHomogeneous_X ℂ j).sub
        (by simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))))
    have hL_max : ∀ lam, M.phi (L lam) ∈ maxIdeal (P lam) := fun lam => by
      rw [mem_maxIdeal_iff, ← eval_modelPoint_eq_evalPoint_phi]
      simp [L, modelPoint_zero]
    have hprod_hom : (∏ lam : Λ, L lam ^ D lam).IsHomogeneous D_tot := by
      have hgen : ∀ s : Finset Λ, (∏ lam ∈ s, L lam ^ D lam).IsHomogeneous (∑ lam ∈ s, D lam) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (M.N + 1)) ℂ
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have ha_h : (L a ^ D a).IsHomogeneous (D a) := by simpa using (hL_hom a).pow (D a)
          exact ha_h.mul ih
      exact hgen Finset.univ
    have hG_hom : G.IsHomogeneous k₀_gen := by
      have h1 : (MvPolynomial.X j ^ (k₀_gen - D_tot) : PolyRing ℂ M.N).IsHomogeneous (k₀_gen - D_tot) := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow (k₀_gen - D_tot)
      have h2 := h1.mul hprod_hom
      rwa [Nat.sub_add_cancel hk₀_ge] at h2
    rw [hspan]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hG_hom, Ideal.mem_iInf]
      intro lam; rw [pow_one]
      have hL_pow : M.phi (L lam ^ D lam) ∈ centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) := by
        rw [map_pow]
        exact maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
          (Ideal.pow_mem_pow (hL_max lam) (D lam))
      rcases dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun lam' => L lam' ^ D lam') (Finset.mem_univ lam))
        (MvPolynomial.X j ^ (k₀_gen - D_tot)) with ⟨q, hq⟩
      change M.phi G ∈ _
      dsimp only [G]
      rw [hq, map_mul]; exact Ideal.mul_mem_right _ _ hL_pow
    · rw [MvPolynomial.homogeneousComponent_of_mem hG_hom]; simp [show d ≠ k₀_gen by omega]
  have hG_not : G ∉ I_base := by
    intro hG_in
    have hXj_not : (MvPolynomial.X j : PolyRing ℂ M.N) ∉ I_base := by
      simpa using hj 0
    rcases hI_base_prime.mem_or_mem hG_in with hpow | hprod
    · exact hXj_not (hI_base_prime.mem_of_pow_mem _ hpow)
    · have hprod_mem : ∀ s : Finset Λ, (∏ lam ∈ s, L lam ^ D lam) ∈ I_base → ∃ lam ∈ s, L lam ^ D lam ∈ I_base := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          intro h1; exfalso; exact hI_base_prime.ne_top (Ideal.eq_top_of_isUnit_mem I_base h1 isUnit_one)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases hI_base_prime.mem_or_mem hmul with h | h
          · exact ⟨a, Finset.mem_insert_self a s, h⟩
          · rcases ih h with ⟨b, hb, hbm⟩
            exact ⟨b, Finset.mem_insert_of_mem hb, hbm⟩
      rcases hprod_mem Finset.univ hprod with ⟨lam, _, hlam⟩
      have hL_in : L lam ∈ I_base := hI_base_prime.mem_of_pow_mem (D lam) hlam
      exact hj (modelPoint M (P lam) j) hL_in
  by_contra hall
  push Not at hall
  have hle : Ideal.span (Set.range gens) ≤ I_base := by
    rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact hall l
  exact hG_not (hle hG_mem)

end NormalizationEulerComparison

end EllipticLog.NormalizationEulerBridge
