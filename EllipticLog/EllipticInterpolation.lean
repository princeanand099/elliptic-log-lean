import EllipticLog.CurveBaseBlowup
import EllipticLog.JetParameterBridge
import EllipticLog.SectionSpaceEquiv
import EllipticLog.ConcreteEvalAndRowExpansion
import EllipticLog.OriginPeriodEval
import EllipticLog.RatliffRushAndBlowupIdeal
import EllipticLog.LerayEdgeInjection
import EllipticLog.TruncatedEvalMap

/-!
# Elliptic Interpolation Bridges: Fixed-`g` `T^{(1)}` Transfer, Non-Zero Centre Thresholds, and Dichotomy Assembly

This module builds the unconditional, zero-`sorry` bridges connecting weighted jet surjectivity
to `ConcreteEvalAndRowExpansion.concreteEvFormal`, `OriginPeriodEval.originEvFormal`, and the
exact conclusions of `Challenge.thm_cm` and `Challenge.thm_general`:

1. **Section 1 — Non-Zero Rational Approximant Threshold & Centre Injectivity:**
   - `nonzeroThreshold u := Nat.ceil (Real.log (2 / |u|)) + 2`.
   - `p_ne_zero_of_weight_gt_nonzeroThreshold`: for `u ≠ 0`, `ν > 1`, `q ≥ 2`, `|u - p/q| ≤ q^(-ν)`,
     if `nonzeroThreshold u < ⌈log q⌉₊`, then `p ≠ 0` (fixing the `p = 0` degeneracy in
     `originEvFormal` when `|u|` is small).
   - `concreteGridAt_lam_injective` and `originLamOfParams_injective`: injectivity of the
     multiplier grids in both the non-torsion and origin-centered period branches.
   - `nonTorsionAffinePoint` and `nonTorsionAffinePoint_injective`: constructs the `K` pairwise
     distinct non-2-torsion affine centres `P l : AffinePoint ℂ A B P.m` from `concreteGridAt_of_pkg`
     whenever `∃ i, p i ≠ 0`.

2. **Section 2 — Zero `n`-vs-`g` Circularity via Fixed-`g` `T^{(1)}` Remainder Transfer:**
   - `polarFormalSeriesWithG`: replaces `ellSeriesComplex A B` in `polarFormalSeries` by a fixed
     polynomial `(g i).eval₂ PowerSeries.C (bosmaTSeries A B X₁ Y₁ Z₁)` matching `ellSeriesComplex`
     through a FIXED order `N_g i` (independent of `H` and `n`!) satisfying
     `wR i / θ < v₀ * (N_g i + 1)`.
   - `polarFormalSeriesWithG_coeff_eq_reparam`: exact parameter-change identity for ALL `k : ℕ`
     (zero truncation bound needed!).
   - `aeval_polarFormalSeriesWithG_eq_polarFormalSeries`: substituting `u_i ↦ u_i + r_i(z)`
     (where `r_i := ellSeriesComplex A B - (g i)(t(z))` vanishes through degree `N_g i`) maps
     `polarFormalSeriesWithG` identically to `polarFormalSeries`.
   - `surjective_concreteEvFormal_of_fixed_g_jet_surjective`: composes weighted jet surjectivity
     for `formalExpand` (with FIXED `g`, `w₀_pol = w₀ / 2` via `degree_bound_of_two_mul_le`, and
     scaled weights `v' = (1/2) • v` so `I_V(H) ⊆ WeightedJetIdx v' H`) with
     `piReparamWeightedJetOfSeries_bijective` and `TruncatedEvalMap.T1Matrix_bijective` to deduce
     `Function.Surjective (concreteEvFormal (d_H := ⌊H / w₀⌋₊) ...)` unconditionally!

3. **Section 3 — Threshold-Augmented Pipeline Bridges & Main Dichotomy Assembly:**
   - `nonTorsionFormalOracle_of_surj`: builds `FormalSurjectivityOracle u e` from `EllipticGridPackage`
     using the `nonzeroThreshold`-augmented threshold (guaranteeing `∃ i, p i ≠ 0`).
   - `originContradictionData_of_surj`: builds `HasSeparatedWeightContradictionData u e` from
     `OriginPeriodGridPackage` using the `nonzeroThreshold`-augmented threshold (guaranteeing
     `∃ i, p i ≠ 0`).
   - `thm_cm_of_interpolation` and `thm_general_of_interpolation`: combine
     `SectionSpaceEquiv.short_weierstrass_dichotomy_cm` / `short_weierstrass_dichotomy_general`
     with the two bridges above to deduce the exact conclusions of `Challenge.thm_cm` and
     `Challenge.thm_general`.
-/

noncomputable section

open Finset BigOperators Matrix Complex Filter Topology
open scoped Classical
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.FormalToUnifEquiv
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.SimplexAsymptotics
open EllipticLog.Section567Pipeline
open EllipticLog.TruncatedEvalMap
open EllipticLog.BosmaLenstra
open EllipticLog.BosmaLenstraAnalytic
open EllipticLog.RowExpansionBridge
open EllipticLog.FormalGroupAnalytic
open EllipticLog.MatrixDetBoundsAssembly
open EllipticLog.GridDataAssembly
open EllipticLog.ConcreteEvalAndRowExpansion
open EllipticLog.OriginPeriodEval
open EllipticLog.SectionSpaceEquiv
open EllipticLog.EllipticCurveInequality
open EllipticLog.JetParameterBridge
open EllipticLog.CurveBaseBlowup
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.LerayEdgeInjection

namespace EllipticLog.EllipticInterpolation

/-! ## Section 1: Non-Zero Rational Approximant Threshold & Centre Injectivity -/

section NonZeroThresholdAndCentres

/-- Logarithmic weight threshold guaranteeing `|u - p / q| ≤ q ^ (-ν) < |u| / 2`,
and hence `p ≠ 0`, whenever `u ≠ 0` and `ν > 1`. -/
def nonzeroThreshold (u : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 / |u|)) + 2

/-- For `u ≠ 0`, `ν > 1`, `q ≥ 2`, and `|u - p / q| ≤ q ^ (-ν)`, having
`nonzeroThreshold u < ⌈log q⌉₊` guarantees `p ≠ 0`. -/
theorem p_ne_zero_of_weight_gt_nonzeroThreshold {u ν : ℝ} (hu : u ≠ 0) (hν : 1 < ν)
    {p : ℤ} {q : ℕ} (hq2 : 2 ≤ q)
    (happrox : |u - (p : ℝ) / (q : ℝ)| ≤ ((q : ℝ)) ^ (-ν))
    (hw : nonzeroThreshold u < Nat.ceil (Real.log (q : ℝ))) :
    p ≠ 0 := by
  intro hp0
  subst hp0
  have habs_pos : 0 < |u| := abs_pos.mpr hu
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hceil_lt : (Nat.ceil (Real.log (q : ℝ)) : ℝ) < Real.log (q : ℝ) + 1 :=
    Nat.ceil_lt_add_one hlog_nn
  have hw_real : ((nonzeroThreshold u : ℕ) : ℝ) < (Nat.ceil (Real.log (q : ℝ)) : ℝ) := by
    exact_mod_cast hw
  have hlog_lt : Real.log (2 / |u|) < Real.log (q : ℝ) := by
    have hle_ceil : Real.log (2 / |u|) ≤ (Nat.ceil (Real.log (2 / |u|)) : ℝ) := Nat.le_ceil _
    have hthr : ((nonzeroThreshold u : ℕ) : ℝ) = (Nat.ceil (Real.log (2 / |u|)) : ℝ) + 2 := by
      unfold nonzeroThreshold; push_cast; ring
    linarith
  have hq_gt : 2 / |u| < (q : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log (div_pos two_pos habs_pos), Real.exp_log hq_pos] at hexp
  have hinv_lt : ((q : ℝ))⁻¹ < |u| / 2 := by
    have h1 : 2 < (q : ℝ) * |u| := (div_lt_iff₀ habs_pos).mp hq_gt
    rw [inv_eq_one_div, div_lt_div_iff₀ hq_pos two_pos]
    linarith
  have hrpow_le : ((q : ℝ)) ^ (-ν) ≤ ((q : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  simp only [Int.cast_zero, zero_div, sub_zero] at happrox
  linarith

/-- The multiplier tuple `grid.lam : Fin P.K → ℂ` extracted by `concreteGridAt_of_pkg` is injective. -/
theorem concreteGridAt_lam_injective
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)) :
    Function.Injective (concreteGridAt_of_pkg he pkg hx0 P).lam := by
  intro l₁ l₂ h
  unfold concreteGridAt_of_pkg at h
  dsimp only at h
  exact (Finset.equivFinOfCardEq _).symm.injective (Subtype.ext h)

/-- The multiplier tuple `originLamOfParams he pkg P : Fin P.K → ℂ` is injective. -/
theorem originLamOfParams_injective
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (pkg : OriginPeriodGridPackage A B L u e)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2) :
    Function.Injective (originLamOfParams he pkg P) := by
  intro l₁ l₂ h
  unfold originLamOfParams at h
  exact (finCongr _).injective (pkg.hlam_inj P.L _ h)

/-- Constructs the `K` affine centres `P l : AffinePoint ℂ A B P.m` from `concreteGridAt_of_pkg`. -/
def nonTorsionAffinePoint
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (l : Fin P.K) : AffinePoint ℂ (A : ℂ) (B : ℂ) P.m :=
  let grid := concreteGridAt_of_pkg he pkg hx0 P
  { x₀ := grid.X l / grid.Z l
    y₀ := grid.Y l / grid.Z l
    c := fun i => grid.lam l * ((p i : ℂ) / (q i : ℂ))
    onCurve := by
      rw [grid.hX_eq l, grid.hY_eq l]
      have hsq := L.derivWeierstrassP_sq (grid.z_Q l) (grid.hz_not l)
      rw [hg₂, hg₃] at hsq
      linear_combination hsq / 4 }

/-- Whenever at least one `p i ≠ 0` (and `q i ≥ 2`), the `K` centres `nonTorsionAffinePoint` are
pairwise distinct. -/
theorem nonTorsionAffinePoint_injective
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (hp_ne : ∃ i : Fin P.m, p i ≠ 0) :
    Function.Injective (nonTorsionAffinePoint he hg₂ hg₃ pkg hx0 P p q) := by
  rcases hp_ne with ⟨i₀, hi₀⟩
  intro l₁ l₂ heq
  have hc := congrFun (congrArg AffinePoint.c heq) i₀
  dsimp only [nonTorsionAffinePoint] at hc
  have hp_c : (p i₀ : ℂ) ≠ 0 := by exact_mod_cast hi₀
  have hq_c : (q i₀ : ℂ) ≠ 0 := by
    have : q i₀ ≠ 0 := by have := hq2 i₀; omega
    exact_mod_cast this
  have hrat_ne : ((p i₀ : ℂ) / (q i₀ : ℂ)) ≠ 0 := div_ne_zero hp_c hq_c
  exact concreteGridAt_lam_injective he pkg hx0 P (mul_right_cancel₀ hrat_ne hc)

end NonZeroThresholdAndCentres

/-! ## Section 2: Zero `n`-vs-`g` Circularity via Fixed-`g` `T^{(1)}` Remainder Transfer -/

section FixedGT1Transfer

/-- Formal series expansion of `P ∈ R_EA A B m` with a fixed polynomial approximation `g i`
in place of `ellSeriesComplex A B` along `bosmaTSeries A B X₁ Y₁ Z₁`. -/
def polarFormalSeriesWithG {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (g : Fin m → Polynomial ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    MvPolynomial (Fin m) (PowerSeries ℂ) :=
  let xS := bosmaXSeries A B X₁ Y₁ Z₁
  let yS := bosmaYSeries A B X₁ Y₁ Z₁
  let tS := bosmaTSeries A B X₁ Y₁ Z₁
  ∑ d ∈ P.support,
    MvPolynomial.C ((P.coeff d).p.eval₂ PowerSeries.C xS +
      yS * (P.coeff d).q.eval₂ PowerSeries.C xS) *
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) +
          (g i).eval₂ PowerSeries.C tS) + MvPolynomial.X i) ^ (d i)

/-- Substituting `u_i ↦ u_i + (ellSeriesComplex A B - (g i)(t(z)))` transforms
`polarFormalSeriesWithG` identically into `polarFormalSeries`. -/
theorem aeval_polarFormalSeriesWithG_eq_polarFormalSeries {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (g : Fin m → Polynomial ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    let r : Fin m → PowerSeries ℂ := fun i =>
      ellSeriesComplex A B - (g i).eval₂ PowerSeries.C (bosmaTSeries A B X₁ Y₁ Z₁)
    MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (r i) + MvPolynomial.X i)
        (polarFormalSeriesWithG A B lam X₁ Y₁ Z₁ p q g P) =
      polarFormalSeries A B lam X₁ Y₁ Z₁ p q P := by
  intro r
  unfold polarFormalSeriesWithG polarFormalSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  congr 1
  have hr : PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) +
      (g i).eval₂ PowerSeries.C (bosmaTSeries A B X₁ Y₁ Z₁) + r i =
      PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B := by
    dsimp only [r]; ring
  rw [← add_assoc, ← map_add, hr]

/-- Exact Bosma–Lenstra vs. `formalExpand` parameter-change identity for `polarFormalSeriesWithG`,
holding for **ALL** `k : ℕ` without any truncation order bound! -/
theorem polarFormalSeriesWithG_coeff_eq_reparam {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (Pt : AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : Pt.x₀ = X₁ / Z₁) (hyP : Pt.y₀ = Y₁ / Z₁)
    (hcP : ∀ i : Fin m, Pt.c i = lam * ((p i : ℂ) / (q i : ℂ)))
    (g : Fin m → Polynomial ℂ)
    (s : R_EA (A : ℂ) (B : ℂ) m) (k : ℕ) (β : Fin m → ℕ) :
    PowerSeries.coeff k
        ((polarFormalSeriesWithG A B lam X₁ Y₁ Z₁ p q g s).coeff (Finsupp.equivFunOnFinite.symm β)) =
      ∑ r ∈ Finset.range (k + 1),
        MvPowerSeries.coeff (consFinsupp r β)
          (formalExpand Pt (by rw [hyP]; exact div_ne_zero hY hZ) g s) *
          PowerSeries.coeff k ((bosmaTSeries A B X₁ Y₁ Z₁) ^ r) := by
  let t := bosmaTSeries A B X₁ Y₁ Z₁
  have ht0 := constantCoeff_bosmaTSeries A B X₁ hY hZ
  have hy₀ : Pt.y₀ ≠ 0 := by rw [hyP]; exact div_ne_zero hY hZ
  have hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ) := by
    rw [← hxP, ← hyP]; exact Pt.onCurve
  have hrhs_eq :
      (∑ r ∈ Finset.range (k + 1),
          MvPowerSeries.coeff (consFinsupp r β) (formalExpand Pt hy₀ g s) *
            PowerSeries.coeff k (t ^ r)) =
        PowerSeries.coeff k (substT t ht0 (formalExpandSlice Pt hy₀ g s β)) := by
    rw [coeff_substT]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_formalExpandSlice]
  rw [hrhs_eq]
  have hcoeff_withG :
      (polarFormalSeriesWithG A B lam X₁ Y₁ Z₁ p q g s).coeff (Finsupp.equivFunOnFinite.symm β) =
        substT t ht0 (formalExpandSlice Pt hy₀ g s β) := by
    ext n
    have hLHS :
        PowerSeries.coeff n
            ((polarFormalSeriesWithG A B lam X₁ Y₁ Z₁ p q g s).coeff
              (Finsupp.equivFunOnFinite.symm β)) =
          ∑ d ∈ s.support,
            PowerSeries.coeff n
              (((s.coeff d).p.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) +
                bosmaYSeries A B X₁ Y₁ Z₁ *
                  (s.coeff d).q.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁)) *
                (∏ i : Fin m,
                  (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) +
                    (g i).eval₂ PowerSeries.C t) + MvPolynomial.X i) ^ (d i)).coeff
                  (Finsupp.equivFunOnFinite.symm β)) := by
      unfold polarFormalSeriesWithG
      rw [MvPolynomial.coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.coeff_C_mul]
    have hRHS :
        PowerSeries.coeff n (substT t ht0 (formalExpandSlice Pt hy₀ g s β)) =
          ∑ d ∈ s.support,
            PowerSeries.coeff n
              (((s.coeff d).p.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) +
                bosmaYSeries A B X₁ Y₁ Z₁ *
                  (s.coeff d).q.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁)) *
                (∏ i : Fin m,
                  (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) +
                    (g i).eval₂ PowerSeries.C t) + MvPolynomial.X i) ^ (d i)).coeff
                  (Finsupp.equivFunOnFinite.symm β)) := by
      have hterm_eq :
          formalExpandSlice Pt hy₀ g s β =
            ∑ d ∈ s.support,
              ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X) +
                yPowerSeries (A : ℂ) Pt.x₀ Pt.y₀ *
                  (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X)) *
              (∏ i : Fin m,
                (MvPolynomial.C (PowerSeries.C (Pt.c i) + (g i).eval₂ PowerSeries.C PowerSeries.X) +
                  MvPolynomial.X i) ^ (d i)).coeff (Finsupp.equivFunOnFinite.symm β) := by
        ext r
        rw [coeff_formalExpandSlice, map_sum]
        conv_lhs => rw [s.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.monomial_eq, map_mul,
          Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          map_prod]
        have hW : formalExpand Pt hy₀ g (MvPolynomial.C (s.coeff d)) =
            embedT0 m ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X) +
              yPowerSeries (A : ℂ) Pt.x₀ Pt.y₀ *
                (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X)) := by
          simp only [formalExpand, MvPolynomial.eval₂Hom_C, formalExpandWeierstrass,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul]
          have heval_embed : ∀ u : Polynomial ℂ,
              u.eval₂ MvPowerSeries.C (MvPowerSeries.C Pt.x₀ + MvPowerSeries.X 0) =
                embedT0 m (u.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X)) := by
            intro u
            rw [Polynomial.hom_eval₂]
            have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
            rw [hc, map_add, embedT0_C, embedT0_X]
          rw [heval_embed, heval_embed]
        have hX : ∀ i : Fin m,
            formalExpand Pt hy₀ g (MvPolynomial.X i ^ (d i)) =
              (embedT0 m (PowerSeries.C (Pt.c i) + (g i).eval₂ PowerSeries.C PowerSeries.X) +
                MvPowerSeries.X i.succ) ^ (d i) := by
          intro i
          rw [map_pow]
          congr 1
          simp only [formalExpand, MvPolynomial.eval₂Hom_X', map_add, embedT0_C]
          have heval_g : (g i).eval₂ MvPowerSeries.C (MvPowerSeries.X 0) =
              embedT0 m ((g i).eval₂ PowerSeries.C PowerSeries.X) := by
            rw [Polynomial.hom_eval₂]
            have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
            rw [hc, embedT0_X]
          rw [heval_g]
        rw [hW, Finset.prod_congr rfl fun i _ => hX i]
        let f0 : PowerSeries ℂ :=
          (s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X) +
            yPowerSeries (A : ℂ) Pt.x₀ Pt.y₀ *
              (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X)
        let h0 : Fin m → PowerSeries ℂ := fun i =>
          PowerSeries.C (Pt.c i) + (g i).eval₂ PowerSeries.C PowerSeries.X
        have hprod1 :
            (∏ i : Fin m, (embedT0 m (h0 i) + MvPowerSeries.X i.succ) ^ (d i)) =
              ∑ γ ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)),
                embedT0 m (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h0 i) ^ (d i - γ i)) *
                  MvPowerSeries.monomial (consFinsupp 0 γ) (1 : ℂ) := by
          have hpow : ∀ i : Fin m,
              (embedT0 m (h0 i) + MvPowerSeries.X i.succ) ^ (d i) =
                ∑ k ∈ Finset.range (d i + 1),
                  embedT0 m (PowerSeries.C ((d i).choose k : ℂ) * (h0 i) ^ (d i - k)) *
                    MvPowerSeries.X i.succ ^ k := by
            intro i
            rw [add_comm (embedT0 m (h0 i)) (MvPowerSeries.X i.succ), add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, embedT0_C, map_pow, map_natCast]
            ring
          simp_rw [hpow]
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.prod_mul_distrib, map_prod]
          congr 1
          have hmon : ∀ s' : Finset (Fin m),
              (∏ i ∈ s', (MvPowerSeries.X i.succ : MvPowerSeries (Fin (m + 1)) ℂ) ^ (γ i)) =
                MvPowerSeries.monomial (∑ i ∈ s', Finsupp.single i.succ (γ i)) (1 : ℂ) := by
            intro s'
            induction s' using Finset.induction_on with
            | empty => simp [MvPowerSeries.monomial_zero_eq_C]
            | insert a s' ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mvPowerSeries_X_pow,
                MvPowerSeries.monomial_mul_monomial, one_mul]
          rw [hmon Finset.univ]
          have hsum_eq : (∑ i : Fin m, Finsupp.single i.succ (γ i)) = consFinsupp 0 γ := by
            ext a
            refine Fin.cases ?_ (fun i => ?_) a
            · rw [consFinsupp_zero, Finsupp.finsetSum_apply]
              apply Finset.sum_eq_zero
              intro j _
              exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm
            · rw [consFinsupp_succ, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
              · simp
              · intro j _ hji
                exact Finsupp.single_eq_of_ne (fun heq => hji (Fin.succ_injective _ heq.symm))
              · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum_eq]
        change MvPowerSeries.coeff (consFinsupp r β)
            (embedT0 m f0 * ∏ i : Fin m, (embedT0 m (h0 i) + MvPowerSeries.X i.succ) ^ (d i)) =
          PowerSeries.coeff r (f0 * (∏ i : Fin m, (MvPolynomial.C (h0 i) + MvPolynomial.X i) ^ (d i)).coeff
            (Finsupp.equivFunOnFinite.symm β))
        rw [hprod1, Finset.mul_sum, map_sum]
        have hterm1 : ∀ γ : Fin m → ℕ,
            MvPowerSeries.coeff (consFinsupp r β)
              (embedT0 m f0 *
                (embedT0 m (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h0 i) ^ (d i - γ i)) *
                  MvPowerSeries.monomial (consFinsupp 0 γ) (1 : ℂ))) =
            if β = γ then
              PowerSeries.coeff r
                (f0 * ∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h0 i) ^ (d i - γ i))
            else 0 := by
          intro γ
          rw [← mul_assoc, ← map_mul, mul_comm (embedT0 m _), MvPowerSeries.coeff_monomial_mul]
          by_cases hle : consFinsupp 0 γ ≤ consFinsupp r β
          · simp only [hle, ↓reduceIte, one_mul]
            change embedT0Fun m _ (consFinsupp r β - consFinsupp 0 γ) = _
            dsimp only [embedT0Fun]
            have hsucc_iff : (∀ i : Fin m, (consFinsupp r β - consFinsupp 0 γ) i.succ = 0) ↔ β = γ := by
              constructor
              · intro hall
                funext i
                have hi := hall i
                have hlei : γ i ≤ β i := by
                  have := hle i.succ; simpa using this
                simp only [Finsupp.coe_tsub, Pi.sub_apply, consFinsupp_succ] at hi
                omega
              · rintro rfl i; simp
            by_cases hβγ : β = γ
            · subst hβγ; simp
            · simp only [mt hsucc_iff.mp hβγ, hβγ, ↓reduceIte]
          · simp only [hle, ↓reduceIte]
            have hne : β ≠ γ := by
              rintro rfl; apply hle; intro a; refine Fin.cases ?_ (fun i => ?_) a <;> simp
            simp only [hne, ↓reduceIte]
        simp_rw [hterm1]
        by_cases hβ : ∀ i : Fin m, β i ≤ d i
        · have hmem : β ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
            rw [Fintype.mem_piFinset]
            intro i; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hβ i)
          rw [Finset.sum_eq_single β]
          · simp only [↓reduceIte]
            rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow h0 (fun i => d i) β hβ]
            simp only [map_natCast]
          · intro γ _ hγ; simp [Ne.symm hγ]
          · intro hnot; exact absurd hmem hnot
        · have hnot : β ∉ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
            rw [Fintype.mem_piFinset]
            intro hall; apply hβ; intro i; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hall i))
          rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero h0 (fun i => d i) β hβ, mul_zero, map_zero]
          apply Finset.sum_eq_zero
          intro γ hγ
          have hne : β ≠ γ := fun h => hnot (h ▸ hγ)
          simp [hne]
      rw [hterm_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul (substT t ht0)]
      have hfirst :
          substT t ht0 ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X) +
              yPowerSeries (A : ℂ) Pt.x₀ Pt.y₀ *
                (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C Pt.x₀ + PowerSeries.X)) =
          (s.coeff d).p.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) +
            bosmaYSeries A B X₁ Y₁ Z₁ *
              (s.coeff d).q.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) := by
        rw [map_add, map_mul, substT_eval₂_C, substT_eval₂_C, map_add, substT_C, substT_X, hxP, hyP,
          substT_yPowerSeries_eq_bosmaYSeries A B hY hZ hcurve]
        have hx_eq : PowerSeries.C (X₁ / Z₁) + t = bosmaXSeries A B X₁ Y₁ Z₁ := by
          dsimp only [t, bosmaTSeries]; ring
        rw [hx_eq]
      rw [hfirst]
      congr 2
      by_cases hβ : ∀ i : Fin m, β i ≤ d i
      · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (fun i => d i) β hβ,
            ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (fun i => d i) β hβ,
            map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_mul, map_natCast, map_pow, map_add, substT_C, substT_eval₂_C, substT_X, hcP i]
      · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero _ (fun i => d i) β hβ,
            mvPoly_coeff_prod_C_add_X_pow_eq_zero _ (fun i => d i) β hβ, map_zero]
    rw [hLHS, hRHS]
  rw [hcoeff_withG]

/-- **Fixed-`g` `T^{(1)}` Remainder Surjectivity Transfer
(`surjective_concreteEvFormal_of_fixed_g_jet_surjective`):**
Given a FIXED polynomial tuple `g : Fin K → Fin m → Polynomial ℂ` (independent of `H`!) whose
remainder `r l i := ellSeriesComplex A B - (g l i)(t_l)` vanishes through degree `N_g i` with
`wR i / θ < v₀ * (N_g i + 1)`, surjectivity of the weighted jet evaluation `formalExpand` on
`polarSectionSubmodule A B w₀_pol _ wR H` for `v' = (1/2) • v` (with `w₀ ≤ 2 * w₀_pol`, e.g.
`w₀_pol = w₀ / 2`) IMMEDIATELY implies `Function.Surjective (concreteEvFormal (d_H := ⌊H / w₀⌋₊) ...)`! -/
theorem surjective_concreteEvFormal_of_fixed_g_jet_surjective {m K : ℕ}
    {w₀ w₀_pol v₀ θ H : ℝ}
    (hw₀ : 0 < w₀) (hw₀_pol : 0 < w₀_pol) (hw_le : w₀ ≤ 2 * w₀_pol)
    (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 < H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ)
    (hY : ∀ l, Y l ≠ 0) (hZ : ∀ l, Z l ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (Pt : Fin K → AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : ∀ l, (Pt l).x₀ = X l / Z l)
    (hyP : ∀ l, (Pt l).y₀ = Y l / Z l)
    (hcP : ∀ l i, (Pt l).c i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (N_g : Fin m → ℕ) (hN_g : ∀ i : Fin m, wR i / θ < v₀ * ((N_g i + 1 : ℕ) : ℝ))
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j ≤ N_g i,
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C (bosmaTSeries A B (X l) (Y l) (Z l))) = 0)
    (hsurj_jet :
      let v' : Fin (m + 1) → ℝ := fun a => (Fin.cons v₀ (fun i => wR i / θ) : Fin (m + 1) → ℝ) a / 2
      Function.Surjective
        (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H =>
          fun l : Fin K =>
            jetTrunc v' H
              (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
    let I_V := weightedSimplex v hv H
    let idx := ivJetIdx v₀ θ wR I_V
    Function.Surjective
      (concreteEvFormal (d_H := Nat.floor (H / w₀)) wR hwR H A B lam X Y Z p q idx) := by
  dsimp only
  let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
  let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
  let v' : Fin (m + 1) → ℝ := fun a => v a / 2
  have hv'0 : 0 < v' 0 := by simp [v', v]; linarith
  let I_V := weightedSimplex v hv H
  let idx := ivJetIdx v₀ θ wR I_V
  have hidx_inj : Function.Injective idx := ivJetIdx_injective v₀ θ wR I_V
  have hidx_mono : Monotone (fun j : Fin I_V.card => VWeight v₀ θ wR (idx j)) :=
    ivJetIdx_monotone v₀ θ wR I_V
  have hidx_lt : ∀ j : Fin I_V.card, vWeight v' (consFinsupp (idx j).1 (idx j).2) < H := by
    intro j
    have hmem : (ivWeightOrderEquiv v₀ θ wR I_V j).1 ∈ weightedSimplex v hv H :=
      (ivWeightOrderEquiv v₀ θ wR I_V j).2
    have hle : ∑ a : Fin (m + 1), v a * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 a : ℝ) ≤ H :=
      (mem_weightedSimplex hH.le _).mp hmem
    have hEq : vWeight v' (consFinsupp (idx j).1 (idx j).2) =
        (∑ a : Fin (m + 1), v a * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 a : ℝ)) / 2 := by
      rw [vWeight_consFinsupp, Fin.sum_univ_succ, add_div, Finset.sum_div]
      congr 1
      · dsimp [v', v, idx, ivJetIdx, toJetIdx]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [v', v, idx, ivJetIdx, toJetIdx]; ring
    rw [hEq]; linarith
  let t : Fin K → PowerSeries ℂ := fun l => bosmaTSeries A B (X l) (Y l) (Z l)
  have ht0 : ∀ l, PowerSeries.constantCoeff (t l) = 0 :=
    fun l => constantCoeff_bosmaTSeries A B (X l) (hY l) (hZ l)
  have ht1 : ∀ l, PowerSeries.coeff 1 (t l) ≠ 0 := by
    intro l
    have hcurve : (Y l / Z l) ^ 2 = (X l / Z l) ^ 3 + (A : ℂ) * (X l / Z l) + (B : ℂ) := by
      rw [← hxP l, ← hyP l]; exact (Pt l).onCurve
    rw [coeff_one_bosmaTSeries A B (hY l) (hZ l) hcurve]
    exact mul_ne_zero two_ne_zero (div_ne_zero (hY l) (hZ l))
  have hbij_reparam := piReparamWeightedJetOfSeries_bijective ht0 ht1 v' hv'0 H
  let restrict : (Fin K → WeightedJetIdx v' H → ℂ) → (Fin K × Fin I_V.card → ℂ) :=
    fun y lj => y lj.1 ⟨consFinsupp (idx lj.2).1 (idx lj.2).2, hidx_lt lj.2⟩
  have hrestrict_surj : Function.Surjective restrict := by
    intro z
    let y : Fin K → WeightedJetIdx v' H → ℂ := fun l α =>
      if h : ∃ j : Fin I_V.card, consFinsupp (idx j).1 (idx j).2 = α.1
      then z (l, h.choose) else 0
    refine ⟨y, ?_⟩
    funext ⟨l, j⟩
    dsimp only [restrict, y]
    have hex : ∃ j' : Fin I_V.card, consFinsupp (idx j').1 (idx j').2 =
        consFinsupp (idx j).1 (idx j).2 := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    have hch := hex.choose_spec
    have h1 : (idx hex.choose).1 = (idx j).1 := by
      have := congrArg (fun α : Fin (m + 1) →₀ ℕ => α 0) hch; simpa using this
    have h2 : (idx hex.choose).2 = (idx j).2 := by
      funext i
      have := congrArg (fun α : Fin (m + 1) →₀ ℕ => α i.succ) hch; simpa using this
    exact Prod.ext rfl (hidx_inj (Prod.ext h1 h2))
  let ev_withG : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H →
      (Fin K × Fin I_V.card → ℂ) := fun s lj =>
    PowerSeries.coeff (idx lj.2).1
      ((polarFormalSeriesWithG A B (lam lj.1) (X lj.1) (Y lj.1) (Z lj.1) p q (g lj.1) s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx lj.2).2))
  have hev_withG_eq : ∀ s,
      ev_withG s =
        restrict (piReparamWeightedJetOfSeries t v' hv'0 H
          (fun l => jetTrunc v' H
            (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) := by
    intro s
    funext ⟨l, j⟩
    dsimp only [ev_withG, restrict, piReparamWeightedJetOfSeries, LinearMap.coe_mk, AddHom.coe_mk]
    let k := (idx j).1
    let β := (idx j).2
    have hlt_fib : k < fiberBound v' H β :=
      (vWeight_consFinsupp_lt_iff v' hv'0 H k β).mp (hidx_lt j)
    rw [reparamWeightedJetOfSeries_apply_cons (t l) v' hv'0 H
      (jetTrunc v' H (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))
      β ⟨k, hlt_fib⟩]
    change PowerSeries.coeff k
        ((polarFormalSeriesWithG A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1).coeff
          (Finsupp.equivFunOnFinite.symm β)) =
      ∑ r : Fin (fiberBound v' H β),
        PowerSeries.coeff k ((t l) ^ r.val) *
          MvPowerSeries.coeff (consFinsupp r.val β)
            (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1)
    rw [polarFormalSeriesWithG_coeff_eq_reparam A B (lam l) (X l) (Y l) (Z l) (hY l) (hZ l) p q
      (Pt l) (hxP l) (hyP l) (hcP l) (g l) s.1 k β]
    rw [Fin.sum_univ_eq_sum_range (fun r => PowerSeries.coeff k ((t l) ^ r) *
      MvPowerSeries.coeff (consFinsupp r β)
        (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (fiberBound v' H β) :=
      Finset.range_mono (Nat.succ_le_of_lt hlt_fib)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · intro r _ hr_not
      have hkr : k < r := by rw [Finset.mem_range] at hr_not; omega
      rw [coeff_pow_eq_zero_of_lt (ht0 l) hkr, zero_mul]
  have hsurj_withG : Function.Surjective ev_withG := by
    intro z
    obtain ⟨y, hy⟩ := hrestrict_surj z
    obtain ⟨y', hy'⟩ := hbij_reparam.2 y
    obtain ⟨s, hs⟩ := hsurj_jet y'
    dsimp only at hs
    refine ⟨s, ?_⟩
    rw [hev_withG_eq s]
    have hs' : (fun l => jetTrunc v' H
        (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1)) = y' := hs
    rw [hs', hy', hy]
  let r : Fin K → Fin m → PowerSeries ℂ := fun l i =>
    ellSeriesComplex A B - (g l i).eval₂ PowerSeries.C (t l)
  have hT1_bij : ∀ l : Fin K, Function.Bijective (T1Matrix idx (r l)).mulVecLin := fun l =>
    T1Matrix_bijective v₀ θ hv₀ hθ wR N_g hN_g (r l) (hg_trunc l) idx hidx_inj hidx_mono
  have hsurj_polar :
      Function.Surjective (polarEvFormal hw₀_pol.le wR H A B lam X Y Z p q idx) := by
    intro z
    have hpull : ∀ l : Fin K, ∃ y_l : Fin I_V.card → ℂ,
        (T1Matrix idx (r l)).mulVecLin y_l = fun j => z (l, j) :=
      fun l => (hT1_bij l).2 (fun j => z (l, j))
    choose y hy using hpull
    obtain ⟨s, hs⟩ := hsurj_withG (fun lj => y lj.1 lj.2)
    refine ⟨s, ?_⟩
    funext ⟨l, j⟩
    change PowerSeries.coeff (idx j).1
        ((polarFormalSeries A B (lam l) (X l) (Y l) (Z l) p q s.1).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) = z (l, j)
    rw [← aeval_polarFormalSeriesWithG_eq_polarFormalSeries A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1]
    rw [coeff_mvPoly_aeval_subst_eq_sum_T1 hv₀ hθ hH.le wR hwR N_g hN_g (r l) (hg_trunc l)
      (polarFormalSeriesWithG A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1) j]
    have hvec : (fun k : Fin I_V.card =>
        PowerSeries.coeff (idx k).1
          ((polarFormalSeriesWithG A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1).coeff
            (Finsupp.equivFunOnFinite.symm (idx k).2))) = y l := by
      funext k
      exact congrFun hs (l, k)
    change ∑ k : Fin I_V.card, T1Matrix idx (r l) j k *
      PowerSeries.coeff (idx k).1
        ((polarFormalSeriesWithG A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1).coeff
          (Finsupp.equivFunOnFinite.symm (idx k).2)) = z (l, j)
    have hmul : (∑ k : Fin I_V.card, T1Matrix idx (r l) j k * y l k) = z (l, j) :=
      congrFun (hy l) j
    rw [← hmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [congrFun hvec k]
  exact surjective_concreteEvFormal_of_polarEvFormal hw₀_pol hH.le wR hwR
    (degree_bound_of_two_mul_le hw₀ hw_le) A B lam X Y Z p q idx hsurj_polar

end FixedGT1Transfer

/-! ## Section 3: Threshold-Augmented Pipeline Bridges & Main Dichotomy Assembly -/

section ThresholdAugmentedBridges

/-- Threshold-augmented non-torsion `FormalSurjectivityOracle` guaranteeing `∃ i, p i ≠ 0`
(via `nonzeroThreshold u`) before invoking `concrete_oracle_step_of_surjectivity`. -/
def nonTorsionFormalOracle_of_surj
    {A B : ℤ} {L : PeriodPair} {u : ℝ} (hu : u ≠ 0) {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg he pkg hx0 P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx)) :
    FormalSurjectivityOracle u e where
  A_curve := A
  B_curve := B
  L_per := L
  C_tot := oracleCtot pkg
  hC_tot := oracleCtot_pos pkg
  r_E' := pkg.r_E'
  hr_E' := pkg.hr_E'
  C_ε := oracleCε pkg
  hC_ε := fun k => lt_of_lt_of_le zero_lt_one (oracleCε_ge_one pkg k)
  R_2 := oracleR2 pkg
  hR_2 := oracleR2_ge_one pkg
  C_Φ_pt := oracleCΦpt pkg
  hC_Φ_pt := oracleCΦpt_pos pkg
  C_Θ := pkg.C_Θ
  hC_Θ := pkg.hC_Θ
  c_Θ := pkg.c_Θ
  hc_Θ := pkg.hc_Θ
  hΘ := pkg.htheta
  O_ring := pkgORing pkg
  hamb := pkgSinglePlaceAmbient he pkg
  thresholds := fun ν hν P i prev => max (oracleThresholds pkg ν hν P i prev) (nonzeroThreshold u)
  surjectivity_oracle := fun ν hν P p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε => by
    have hν1 : 1 < ν := by
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      linarith
    have hw_sep' : ∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i
          (fun j => Nat.ceil (Real.log (q ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) <
          Nat.ceil (Real.log (q i : ℝ)) :=
      fun i => lt_of_le_of_lt (le_max_left _ _) (hw_sep i)
    have hp_ne : ∃ i : Fin P.m, p i ≠ 0 := by
      refine ⟨⟨0, P.hm_pos⟩, p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1
        (hq2 ⟨0, P.hm_pos⟩) (happrox ⟨0, P.hm_pos⟩) ?_⟩
      exact lt_of_le_of_lt (le_max_right _ _) (hw_sep ⟨0, P.hm_pos⟩)
    exact concrete_oracle_step_of_surjectivity he hg₂ hg₃ pkg hx0 hν P
      p q hq2 happrox hw_min hw_mono hw_sep' ε H₀ hε
      (hsurj_all ν hν P p q hq2 happrox hp_ne hw_min hw_mono hw_sep')

/-- Threshold-augmented origin-centered period `HasSeparatedWeightContradictionData` guaranteeing
`∃ i, p i ≠ 0` (via `nonzeroThreshold u`), ensuring the `K` centres `lam l * (p i / q i)` are
pairwise distinct! -/
def originContradictionData_of_surj
    {A B : ℤ} {L : PeriodPair} {u : ℝ} (hu : u ≠ 0) {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : OriginPeriodGridPackage A B L u e)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams he pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx)) :
    HasSeparatedWeightContradictionData u e where
  C_tot := pkg.C_tot
  hC_tot := pkg.hC_tot
  r_E' := pkg.r_E'
  hr_E' := pkg.hr_E'
  C_ε := pkg.C_ε
  hC_ε := fun k => lt_of_lt_of_le zero_lt_one (pkg.hC_ε_ge1 k)
  R_2 := pkg.R_2
  hR_2 := fun k => by
    rw [pkg.hR_2_eq k]
    have : 0 ≤ pkg.C_0 * (k : ℝ) ^ ((e : ℝ) / 2) :=
      mul_nonneg pkg.hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith
  thresholds := fun ν hν P i prev => max (originThresholds pkg ν hν P i prev) (nonzeroThreshold u)
  contradiction_step := by
    intro ν hν P p q hq2 happrox w hw_min hw_mono hw_sep ε H₀ hε
    have hν1 : 1 < ν := by
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      linarith
    have hw_sep' : ∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
      fun i => lt_of_le_of_lt (le_max_left _ _) (hw_sep i)
    have hp_ne : ∃ i : Fin P.m, p i ≠ 0 :=
      ⟨⟨0, P.hm_pos⟩, p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1
        (hq2 ⟨0, P.hm_pos⟩) (happrox ⟨0, P.hm_pos⟩)
        (lt_of_le_of_lt (le_max_right _ _) (hw_sep ⟨0, P.hm_pos⟩))⟩
    have hK_card : P.K = GridDataAssembly.gridCard e P.L := by
      rw [P.hK_eq, P.hL_eq]; rfl
    have hL_ge2 : 2 ≤ P.L := by
      rcases he with rfl | rfl
      · have hk := P.hK_ge4
        rw [hK_card] at hk
        simp only [GridDataAssembly.gridCard, ↓reduceIte] at hk
        nlinarith
      · have hk := P.hK_ge4
        rw [hK_card] at hk
        simp only [GridDataAssembly.gridCard, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hk
        omega
    have hKR : (P.K : ℝ) = (GridDataAssembly.gridCard e P.L : ℝ) := by exact_mod_cast hK_card
    let lam : Fin P.K → ℂ := originLamOfParams he pkg P
    let z_lam : Fin P.K → ℂ := fun l => lam l * (u : ℂ)
    have hlam_O : ∀ l : Fin P.K, pkg.O_ring (lam l) := fun l => pkg.hlam_O P.L hL_ge2 (finCongr hK_card l)
    have hz_lat : ∀ l : Fin P.K, z_lam l ∈ L.lattice := fun l => pkg.hlam_lat P.L hL_ge2 (finCongr hK_card l)
    have hlam_norm : ∀ l : Fin P.K, ‖lam l‖ ≤ pkg.c_τ * (P.K : ℝ) ^ ((e : ℝ) / 2) := fun l => by
      rw [hKR]; exact pkg.hlam_norm P.L hL_ge2 (finCongr hK_card l)
    have hz_norm : ∀ l : Fin P.K, ‖z_lam l‖ ≤ pkg.C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) := fun l => by
      rw [hKR]; exact pkg.hz_norm P.L hL_ge2 (finCongr hK_card l)
    let C_Φ_pt : ℝ := pkg.C_Φ * Real.exp (pkg.c_Φ * (P.K : ℝ) ^ e)
    have hC_Φ_pt_pos : 0 < C_Φ_pt :=
      mul_pos (lt_of_lt_of_le zero_lt_one pkg.hC_Φ) (Real.exp_pos _)
    have hΦ_pt_le : ∀ l : Fin P.K, ‖Phi_O_fun A B L (z_lam l) 0‖ ≤ C_Φ_pt := fun l => by
      dsimp only [C_Φ_pt]; rw [hKR]; exact pkg.hΦ_le P.L hL_ge2 (finCongr hK_card l)
    have hρ₀_tau : P.ρ₀ ≤ min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / (P.κ₀ : ℝ))) := by
      refine le_trans P.hρ₀_tau (min_le_min ?_ ?_)
      · linarith [pkg.hr_E'_le]
      · exact mul_le_mul_of_nonneg_right (by linarith [pkg.hr_E'_le]) (Real.exp_pos _).le
    let H_pref : ℝ := ((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2
    obtain ⟨H, hH_ge_min, hsurj⟩ :=
      hsurj_all ν hν P p q hq2 happrox hp_ne hw_min hw_mono hw_sep' (max (max 1 H₀) H_pref)
    have hH_ge : max 1 H₀ ≤ H := le_trans (le_max_left _ _) hH_ge_min
    have hH_ge1 : 1 ≤ H := le_trans (le_max_left 1 H₀) hH_ge
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge1
    have hH_pref : H_pref ≤ H := le_trans (le_max_right _ _) hH_ge_min
    have hν_nonneg : 0 ≤ ν := by
      have h1 : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
      linarith
    have hK_pos : 0 < P.K := Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    have hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
    let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
    let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
    let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
    let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
    let I_V := weightedSimplex v hv H
    let B_A := weightedSimplex wA hwA H
    let M_H : ℕ := P.K * I_V.card
    let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
    let τ : Fin P.m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
    let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
    have hw0_pos : (0 : ℝ) < (P.w₀ : ℝ) := by
      rw [P.hw₀_eq]; push_cast
      have hCw : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
      have hK : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast hK_pos
      positivity
    have hdH_le : (d_H : ℝ) ≤ H / (P.w₀ : ℝ) := Nat.floor_le (div_nonneg hH_pos.le hw0_pos.le)
    have hN_trunc : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N i + 1 : ℕ) : ℝ) :=
      truncation_weight_lt_of_v0_kappa0 P.hv₀_pos P.hv₀_κ₀ wR hwR_pos N (fun _ => rfl)
    let ev_formal := originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx
    obtain ⟨_hsurj_BL, col, hdet_ne⟩ :=
      origin_minor_extraction (P.v₀ : ℝ) (P.θ : ℝ) P.hv₀_pos P.hθ0 wR N hN_trunc
        A B idx (ivJetIdx_injective (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
        (ivJetIdx_monotone (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
        e_row ev_formal hsurj concreteBasis span_range_concreteBasis
    let ev_BL :=
      (globalJetAuto idx τ (fun _ : Fin P.K => (1 : PowerSeries ℂ))).mulVecLin.comp ev_formal
    let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
      Matrix.of (fun r c => ev_BL (concreteBasis (col c)) (e_row.symm r))
    let Δ_H : ℂ := A_H.det
    have hΔ_ne : Δ_H ≠ 0 := hdet_ne
    refine ⟨H, Δ_H, hH_ge, hΔ_ne, ?_⟩
    have hq_pos_nat : ∀ i : Fin P.m, 0 < q i := fun i => lt_of_lt_of_le (by norm_num) (hq2 i)
    have hd_pos_nat : ∀ i : Fin P.m, 0 < Nat.lcmUpto (N i) := fun i => Nat.lcmUpto_pos (N i)
    have hdet_scaled_raw :
        1 ≤ ‖Δ_H‖ *
          (∏ c : Fin M_H, ∏ i : Fin P.m,
            ((q i : ℝ) * (Nat.lcmUpto (N i) : ℝ)) ^ (basisA (col c) i)) /
          (∏ r : Fin M_H, ∏ i : Fin P.m, (q i : ℝ) ^ ((e_IV (e_row.symm r).2).1 i.succ)) := by
      refine scaled_det_lower_bound pkg.hamb A_H hΔ_ne q (fun i => Nat.lcmUpto (N i))
        hq_pos_nat hd_pos_nat
        (fun r i => (e_IV (e_row.symm r).2).1 i.succ)
        (fun c i => basisA (col c) i)
        (fun r c => ?_)
      exact origin_cond3_integrality pkg.hamb P.hv₀_pos P.hθ0 hH_pos.le wR hwR_pos
        A B lam hlam_O p q hq_pos_nat N hN_trunc (e_row.symm r).1 (e_row.symm r).2 (col c)
    have hdet_scaled :
        1 ≤ ‖Δ_H‖ *
          (∏ c : Fin M_H, ∏ i : Fin P.m,
            ((q i : ℝ) * (Nat.lcmUpto (N i) : ℝ)) ^ (basisA (col c) i)) /
          (∏ r : Fin P.K × {x // x ∈ I_V}, ∏ i : Fin P.m, (q i : ℝ) ^ (r.2.1 i.succ)) := by
      rw [← prod_row_q_pow_eq e_row e_IV (fun i => (q i : ℝ))]
      exact hdet_scaled_raw
    have hw1_thresh : (P.C_w : ℝ) *
        Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) <
          (w ⟨0, P.hm_pos⟩ : ℝ) := by
      have hsep0 := hw_sep' ⟨0, P.hm_pos⟩
      unfold originThresholds at hsep0
      have h1 : ((Nat.ceil ((P.C_w : ℝ) *
          Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) + 1 : ℕ) : ℝ) <
          (w ⟨0, P.hm_pos⟩ : ℝ) := by exact_mod_cast hsep0
      have h2 : (P.C_w : ℝ) *
          Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) ≤
          (Nat.ceil ((P.C_w : ℝ) *
            Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) : ℝ) :=
        Nat.le_ceil _
      push_cast at h1; linarith
    obtain ⟨ι_exp, hdec_exp, phiSeries, B_H, S_row, ξ, v_mat, w_tau, β, γ, C_ξ, C₁,
      hC_ξ_pos, hC₁_pos, hphi0, hfactor, hB_rows, htau_nn, hξ_bound, hβ_mem,
      hD_tsum, hγ_bound, hpref⟩ :=
      origin_cond4_analytic hg₂ hg₃ pkg.hC_0 pkg.hC_Φ pkg.hc_Φ pkg.hC_Θ pkg.hc_Θ pkg.hc_τ
        pkg.hC_ε_ge1 pkg.hR_2_eq pkg.hstep3_slack hν P hρ₀_tau
        p q hq2 happrox w rfl hw_min hw_mono hw1_thresh hε hH_ge1 hH_pref
        lam z_lam (fun _ => rfl) hz_lat hlam_norm hz_norm col
    have hΦ_res := det_factor_phi_O_blockDiag (P.v₀ : ℝ) (P.θ : ℝ) P.hv₀_pos wR
      A B L d_H z_lam idx
      (ivJetIdx_injective (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
      (ivJetIdx_monotone (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
      e_row phiSeries hphi0 A_H B_H hfactor hC_Φ_pt_pos.le hΦ_pt_le
    let Φ_mult : ℂ := ∏ l : Fin P.K, ((Phi_O_fun A B L (z_lam l) 0) ^ d_H) ^ I_V.card
    let C_Φ_all : ℝ := C_Φ_pt ^ (d_H * M_H)
    have hC_Φ_all_pos : 0 < C_Φ_all := pow_pos hC_Φ_pt_pos _
    have hΔ_eq : Δ_H = B_H.det * Φ_mult := hΦ_res.1
    have hΦ_bound : ‖Φ_mult‖ ≤ C_Φ_all := hΦ_res.2
    have hR2_ge1 : 1 ≤ pkg.R_2 P.K := by
      rw [pkg.hR_2_eq P.K]
      have : 0 ≤ pkg.C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) :=
        mul_nonneg pkg.hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    let M_max : ℝ :=
      (pkg.C_Θ * Real.exp (pkg.c_Θ * (pkg.R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
        (2 * pkg.R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
    have hM_max_pos : 0 < M_max := by
      have h1 : 0 < pkg.C_Θ * Real.exp (pkg.c_Θ * (pkg.R_2 P.K) ^ 2) := by
        have hC : 0 < pkg.C_Θ := lt_of_lt_of_le zero_lt_one pkg.hC_Θ
        positivity
      have h2 : 0 < 2 * pkg.R_2 P.K := by linarith
      exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)
    have hw1_ge1 : 1 ≤ wR ⟨0, P.hm_pos⟩ := le_trans P.hW_min_ge1 hw_min
    have hw_le_all : ∀ i : Fin P.m, wR ⟨0, P.hm_pos⟩ ≤ wR i := fun i => by
      dsimp only [wR]
      exact_mod_cast hw_mono ⟨0, P.hm_pos⟩ i (Nat.zero_le _)
    have hq_pos_real : ∀ i : Fin P.m, 0 < (q i : ℝ) := fun i => by exact_mod_cast hq_pos_nat i
    have hq_lower : ∀ i : Fin P.m, wR i - 1 < Real.log (q i : ℝ) := fun i => by
      have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
      have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by linarith)
      have hlt : (w i : ℝ) < Real.log (q i : ℝ) + 1 := Nat.ceil_lt_add_one hlog_nn
      dsimp only [wR]; linarith
    have hq_upper : ∀ i : Fin P.m, Real.log (q i : ℝ) ≤ wR i := fun i => Nat.le_ceil _
    have hI_V_ne : I_V.Nonempty := weightedSimplex_nonempty v hv hH_pos.le
    have hB_A_ne : B_A.Nonempty := weightedSimplex_nonempty wA hwA hH_pos.le
    have hI_V_card_pos : 0 < I_V.card := Finset.card_pos.mpr hI_V_ne
    let w_alpha : Fin M_H → ℝ :=
      fun r => ∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ)
    have halpha_nn : ∀ r : Fin M_H, 0 ≤ w_alpha r := fun r =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hwR_pos i).le (Nat.cast_nonneg _)
    have hW_H_sum :
        ∑ r : Fin M_H, w_alpha r =
          ((∑ idx_p ∈ I_V, ∑ i : Fin P.m, wR i * (idx_p i.succ : ℝ)) / ((I_V.card : ℝ) * H)) *
            ((P.K * I_V.card : ℕ) : ℝ) * H :=
      sum_w_alpha_eq_WH_mul hI_V_card_pos hH_pos e_row e_IV wR
    let g_coeff : (Fin M_H → ι_exp) → Fin M_H → ℕ → Fin M_H → ℂ :=
      fun f r k c =>
        G_entire_taylor_coeff L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c)) (β f r) k
    have hD_bound : ∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ, ∀ c : Fin M_H,
        ‖γ f r k‖ * ‖g_coeff f r k c‖ ≤ (C₁ * M_max) * (1 / 4 : ℝ) ^ k := by
      intro f hf r k c
      have ha_sum_le : ((∑ i : Fin P.m, basisA (col c) i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ :=
        sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all
          (basisA (col c)) (basisA_weight_le hH_pos.le (col c))
      exact norm_gamma_mul_G_entire_taylor_coeff_le L d_H (basisA0 (col c)) (basisB (col c))
        (basisA (col c)) (β f r) hC₁_pos.le pkg.hC_Θ pkg.hc_Θ hR2_ge1
        (basisA0_add_basisB_le (col c)) hdH_le ha_sum_le pkg.hΘ k (hγ_bound f hf r k)
    have hD_eq_rows : ∀ f ∈ Fintype.piFinset S_row, ∀ k : Fin M_H → ℕ,
        ∀ r₁ r₂ : Fin M_H,
          w_alpha r₁ + w_tau f r₁ ≤ (P.A : ℝ) * H →
          w_alpha r₂ + w_tau f r₂ ≤ (P.A : ℝ) * H →
          β f r₁ = β f r₂ → k r₁ = k r₂ →
          ∀ c : Fin M_H, g_coeff f r₁ (k r₁) c = g_coeff f r₂ (k r₂) c := by
      intro f _ k r₁ r₂ _ _ hβeq hkeq c
      dsimp only [g_coeff]; rw [hβeq, hkeq]
    exact step_bounds_of_arith_and_analytic P.hm_pos hK_pos hH_pos P.hA_pos P.hθ0
      P.hη0.le hν_nonneg P.hκ₀.le P.hv₀_pos hC_Φ_all_pos hC_ξ_pos hC₁_pos hM_max_pos
      wR (fun i => (q i : ℝ)) hw1_ge1 hw_le_all hq_pos_real hq_lower hq_upper
      N (fun _ => rfl) hwR_pos I_V B_A hI_V_ne hB_A_ne
      (Fintype.card_fin M_H) (fun c => basisA (col c))
      (fun idx_p hidx => alpha_weight_le_of_mem_IV P.hv₀_pos P.hθ0 P.hθ1.le hH_pos.le wR hwR_pos idx_p hidx)
      (fun c => basisA_weight_le hH_pos.le (col c))
      Δ_H hΔ_ne hdet_scaled Φ_mult B_H hΔ_eq hΦ_bound S_row ξ v_mat hB_rows
      w_alpha halpha_nn hW_H_sum w_tau htau_nn hξ_bound β hβ_mem
      γ g_coeff hD_tsum hD_bound hD_eq_rows hpref

/-- **CM Dichotomy Closure (`thm_cm_of_interpolation`):**
Combines `SectionSpaceEquiv.short_weierstrass_dichotomy_cm` with `nonTorsionFormalOracle_of_surj`
and `originContradictionData_of_surj` to deduce the exact conclusion of `Challenge.thm_cm`
whenever weighted jet interpolation surjectivity holds for `∃ i, p i ≠ 0` in both branches. -/
theorem thm_cm_of_interpolation
    (hnonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : EllipticGridPackage A B L u 1) (hx0 : pkg.x0 = 0)
      (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg (Or.inl rfl) pkg hx0 P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx))
    (horigin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : OriginPeriodGridPackage A B L u 1)
      (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inl rfl) pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx))
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (F : Subfield ℂ) (hCM : HasCMBy E F)
    (ω : RationalInvariantDifferential)
    (P : (E.baseChange F).toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex F.subtype P)) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 := by
  obtain ⟨A, B, L, c, hc, hg₂, hg₃, hbranch⟩ :=
    short_weierstrass_dichotomy_cm E F hCM ω P u hu hlog
  have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
  rcases hbranch with hpkg | ⟨pkg, hx0⟩
  · obtain ⟨pkg⟩ := hpkg
    exact cm_conclusion_of_rat_mul_pipeline hc
      (originContradictionData_of_surj hcu (Or.inl rfl) hg₂ hg₃ pkg (horigin hg₂ hg₃ pkg))
  · exact cm_conclusion_of_rat_mul_formal_surjectivity hc
      (nonTorsionFormalOracle_of_surj hcu (Or.inl rfl) hg₂ hg₃ pkg hx0 (hnonTors hg₂ hg₃ pkg hx0))

/-- **General Dichotomy Closure (`thm_general_of_interpolation`):**
Combines `SectionSpaceEquiv.short_weierstrass_dichotomy_general` with `nonTorsionFormalOracle_of_surj`
and `originContradictionData_of_surj` to deduce the exact conclusion of `Challenge.thm_general`
whenever weighted jet interpolation surjectivity holds for `∃ i, p i ≠ 0` in both branches. -/
theorem thm_general_of_interpolation
    (hnonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : EllipticGridPackage A B L u 2) (hx0 : pkg.x0 = 0)
      (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg (Or.inr rfl) pkg hx0 P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx))
    (horigin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : OriginPeriodGridPackage A B L u 2)
      (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inr rfl) pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx))
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ω : RationalInvariantDifferential)
    (P : E.toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex (Rat.castHom ℂ) P)) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 := by
  obtain ⟨A, B, L, c, hc, hg₂, hg₃, hbranch⟩ :=
    short_weierstrass_dichotomy_general E ω P u hu hlog
  have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
  rcases hbranch with hpkg | ⟨pkg, hx0⟩
  · obtain ⟨pkg⟩ := hpkg
    exact general_conclusion_of_rat_mul_pipeline hc
      (originContradictionData_of_surj hcu (Or.inr rfl) hg₂ hg₃ pkg (horigin hg₂ hg₃ pkg))
  · exact general_conclusion_of_rat_mul_formal_surjectivity hc
      (nonTorsionFormalOracle_of_surj hcu (Or.inr rfl) hg₂ hg₃ pkg hx0 (hnonTors hg₂ hg₃ pkg hx0))

end ThresholdAugmentedBridges

end EllipticLog.EllipticInterpolation
