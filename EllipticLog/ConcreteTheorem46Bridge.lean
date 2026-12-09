import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.EllipticCurveInequality
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.RelativeBlowupVanishing
import EllipticLog.WeightedBezout
import EllipticLog.PeriodInterpolationBridge

/-!
# Concrete Theorem 4.6 Bridge: Curve Inequality & Blow-up Surjectivity

This module builds the concrete bridge connecting:
- `EllipticLog.ConcreteCurveNormalization`
- `EllipticLog.EllipticCurveInequality`
- `EllipticLog.ConcreteBlowupAmpleness`
- `EllipticLog.BlowupAmplenessBridge`
- `EllipticLog.RelativeBlowupVanishing`
- `EllipticLog.WeightedBezout`
- `EllipticLog.PeriodInterpolationBridge`

## Main results
1. **`concrete_curve_inequality`** (and its period/torsion-case counterpart
   **`concrete_period_curve_inequality`**):
   Instantiates Proposition 4.5 (`EllipticCurveInequality` Steps 1–4) directly for a concrete
   irreducible affine curve `Γ : ConcreteCurveNormalization.ConcreteCurveModel A B m` using:
   - `Γ.concreteCurve_functionField` (`FunctionField ℂ Γ.FuncField`),
   - `Γ.d_ext` (`KaehlerDifferential.D ℂ Γ.FuncField`),
   - `Γ.omegaE_pullback` and `Γ.omegaE_pullback_ne_zero_of_nonconst`,
   - `Γ.concrete_conormal_rref_dichotomy`,
   - `Γ.concrete_single_fiber_bound`,
   proving `(1 + σ) * H_sum ≤ d_W` directly from the concrete curve model's zero–pole and
   place-embedding data.
2. **`concrete_surjectivity_of_blowup_system`** and **`canonical_surjectivity_of_blowup_system`**:
   Connects `BlowupAmplenessBridge.blowup_divisor_nakai_moishezon_vanishing`,
   `RelativeBlowupVanishing.cechH1_subsingleton_of_blowup_complex`, and
   `ConcreteBlowupAmpleness.concrete_jet_surjectivity_of_H1_zero` /
   `ConcreteBlowupAmpleness.canonical_jet_surjectivity_of_H1_zero`:
   given a `ConcreteProjectiveModel` `M` of `E° × 𝔸^m` at scale `R`, distinct non-2-torsion
   centres `P : Λ → AffinePoint ℂ A B m`, and a `BlowupAmplenessBridge.NakaiMoishezonSystem ℂ N hN`
   containing the blow-up `V_blowup` whose degree-`n` cochain complex compares to
   `CechCochain (twist (gradedSubmodule J_n) n)` via `(f0 n, f1 n, f2 n)`, proves that there
   exists `n₀ : ℕ` such that for all `n ≥ n₀`, BOTH `ev_unif n` and `ev_formal n` are
   **surjective** on `polarSectionSubmodule A B w₀ hw₀.le w ((n : ℝ) * R)`.
-/

noncomputable section

namespace EllipticLog.ConcreteTheorem46Bridge

open scoped BigOperators Classical
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.CurveInequalityCore
open EllipticLog.EllipticCurveInequality
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ProjectiveEmbedding
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.PeriodInterpolationBridge

/-! ### Part 1: Concrete Curve Inequality Assembly (`concrete_curve_inequality`) -/

section ConcreteCurveInequality

/-- Regularity of a function `f ∈ L_Γ` at all finite and infinite places over `ℂ[t]`:
`f` is integral over both `Polynomial ℂ` and `(RatFunc.inftyValuation ℂ).integer` with respect to
the `ConcreteCurveModel` Noether normalization embedding `ℂ(t) ↪ L_Γ`. -/
def IsRegularOnCurve {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m) (f : Γ.FuncField) : Prop :=
  let _ : Algebra (Polynomial ℂ) Γ.FuncField := Γ.instAlgebraPolyFuncField
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  IsIntegral (Polynomial ℂ) f ∧ IsIntegral (RatFunc.inftyValuation ℂ).integer f

/-- Concrete non-exactness of `Γ.omegaE_pullback` whenever `π_E` is nonconstant on `Γ`
(i.e. `Γ.xCoord` is not a complex constant), proved directly from `Γ.concreteCurve_functionField`,
`Γ.d_ext`, `Γ.omegaE_pullback_ne_zero_of_nonconst`, and
`FunctionFieldZeroPole.not_exact_of_holomorphic_nonzero`. -/
theorem concrete_omegaE_not_exact_of_nonconst
    {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)
    {Place : Type*}
    (embed : Place → (Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ))
    (expand : Place → (Γ.DiffModule →ₗ[ℂ] LaurentSeries ℂ))
    (hcompat : ∀ (p : Place) (f : Γ.FuncField),
      expand p (Γ.d_ext f) = LaurentSeries.derivative ℂ (embed p f))
    (hregular : ∀ (f : Γ.FuncField),
      (∀ p : Place, (0 : WithTop ℤ) ≤ (embed p f).orderTop) → IsRegularOnCurve Γ f)
    (hω_hol : ∀ p : Place, (0 : WithTop ℤ) ≤ (expand p Γ.omegaE_pullback).orderTop)
    (hnonconst : ¬ ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c) :
    ¬ ∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback := by
  let _ : Algebra (Polynomial ℂ) Γ.FuncField := Γ.instAlgebraPolyFuncField
  let _ : Algebra (RatFunc ℂ) Γ.FuncField := Γ.instAlgebraRatFuncFuncField
  have _ : IsScalarTower ℂ (Polynomial ℂ) Γ.FuncField :=
    ConcreteCurveModel.isScalarTower_C_poly_func Γ
  have _ : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) Γ.FuncField :=
    ConcreteCurveModel.isScalarTower_poly_ratFunc_func Γ
  have _ : IsScalarTower ℂ (RatFunc ℂ) Γ.FuncField :=
    ConcreteCurveModel.isScalarTower_C_ratFunc_func Γ
  have _ : FunctionField ℂ Γ.FuncField := Γ.concreteCurve_functionField
  have hx_trans : Transcendental ℂ Γ.xCoord :=
    (transcendental_iff_not_const_complex Γ.xCoord).mpr (fun c hc => hnonconst ⟨c, hc⟩)
  have hω_ne : Γ.omegaE_pullback ≠ 0 := Γ.omegaE_pullback_ne_zero_of_nonconst hx_trans
  exact not_exact_of_holomorphic_nonzero Γ.d_ext embed expand hcompat hregular hω_ne hω_hol

/-- **Concrete Curve Inequality Assembly (`concrete_curve_inequality`):**
Instantiates Proposition 4.5 (`EllipticCurveInequality` Steps 1–4) for a concrete irreducible
affine curve `Γ : ConcreteCurveModel A B m` using:
- `Γ.concreteCurve_functionField` (`FunctionField ℂ Γ.FuncField`),
- `Γ.d_ext` (`KaehlerDifferential.D ℂ Γ.FuncField`),
- `Γ.omegaE_pullback` and `Γ.omegaE_pullback_ne_zero_of_nonconst`,
- `Γ.concrete_conormal_rref_dichotomy`,
- `Γ.concrete_single_fiber_bound`,
proving `(1 + σ) * H_sum ≤ d_W` directly from the concrete curve model's zero–pole and
place-embedding data. -/
theorem concrete_curve_inequality
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star d_W H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hd_nn : 0 ≤ d_W)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    -- Step 1–2 data: jet evaluation map and curve zero–pole bound for `Γ = V(Γ.p)`.
    (ev : ∀ N : ℝ, polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hzero_pole : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
      ∀ (M_pole M_zero : ℝ),
        InPolarSectionSpace w₀ w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * H_sum →
        M_zero ≤ M_pole * d_W)
    -- Step 3 data: place-embedding data on the smooth model `Γ̄` and descending chain of
    -- persistent components containing `Γ`, with concrete Jacobian generators `g` in `Γ.p`.
    {Place : Type*}
    (embed : Place → (Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ))
    (expand : Place → (Γ.DiffModule →ₗ[ℂ] LaurentSeries ℂ))
    (hcompat : ∀ (p : Place) (f : Γ.FuncField),
      expand p (Γ.d_ext f) = LaurentSeries.derivative ℂ (embed p f))
    (hregular : ∀ (f : Γ.FuncField),
      (∀ p : Place, (0 : WithTop ℤ) ≤ (embed p f).orderTop) → IsRegularOnCurve Γ f)
    (hω_hol : ∀ p : Place, (0 : WithTop ℤ) ≤ (expand p Γ.omegaE_pullback).orderTop)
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
    -- Step 4 data: concrete single-fiber zero–pole comparison on nonconstant affine coordinates.
    (hzero_pole_coord : 0 < H_sum →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
        (∀ c : ℂ, InPolarSectionSpace w₀ w (w l)
          (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
            EllipticAffineRing ℂ A B m)) →
        (w l / θ) * H_sum ≤ w l * d_W) :
    (1 + σ) * H_sum ≤ d_W := by
  by_contra hlt
  push Not at hlt
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith
    nlinarith
  -- Step 1: existence of a nonzero auxiliary section `F_N ∈ S_W(N₀)` in `ker (ev N₀)`.
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A B hm hK hw₀ hv₀ hθ0 hθ1 hσ hw hvol
  obtain ⟨_, hex⟩ := hstep1 N₀ le_rfl
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex (ev N₀)
  -- Step 2: every derivative `D^γ F_N` with `cost_V(γ) ≤ τ * N₀` lies in `Γ.p`.
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hv0 : 0 < vFull 0 := hv₀
  have hv_nn : ∀ i : Fin m, 0 ≤ vFull i.succ := fun i => (div_pos (hw i) hθ0).le
  have hderiv_van : ∀ γ : Fin (m + 1) → ℕ,
      jetCost vFull γ ≤ (σ / (1 + (1 + σ) * (w₀ / v₀))) * N₀ →
      frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    have hstep2 := deriv_vanishes_on_curve hw₀ hσ hN₀_pos hH_pos hlt
      (fun i => (hw i).le) hv0 hv_nn F_N.2 γ hγ (fun f => f ∈ Γ.p)
      (hzero_pole N₀ F_N hF_ev γ hγ)
    exact hstep2.2.2
  -- Step 3: pigeonhole persistence + concrete conormal RREF dichotomy + non-exactness of `ω_E`.
  obtain ⟨Z, hZ_desc, hZ_bounds, hZ_persist⟩ := hchain N₀ F_N hN₀_pos hF_ne hderiv_van
  obtain ⟨r, hr_eq⟩ := exists_persistent_dimension Z dim hmono hZ_desc hZ_bounds
  obtain ⟨n, g, hg, hW_ne, htrans⟩ := hZ_persist r hr_eq
  obtain ⟨k, M, piv, hRREF, hspan, _, hcase1, hcase2⟩ := Γ.concrete_conormal_rref_dichotomy g hg
  have hk : 1 ≤ k := by
    by_contra hlt_k
    have hk0 : k = 0 := by omega
    subst hk0
    apply hW_ne
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨row, _⟩
      exact Fin.elim0 row
    · exact bot_le
  have hx_const : ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c := by
    rcases normalBasis_dichotomy hsep hRREF (htrans k M piv hRREF hspan) with hc1 | hc2
    · exact (hcase1 hc1).2
    · by_contra hnonconst
      have hexact : ∃ f : Γ.FuncField, Γ.d_ext f = Γ.omegaE_pullback :=
        (hcase2 ⟨hk, hc2.1, hc2.2⟩).2
      exact concrete_omegaE_not_exact_of_nonconst Γ embed expand hcompat hregular hω_hol
        hnonconst hexact
  -- Step 4: concrete single-fiber zero–pole bound + contradiction.
  obtain ⟨l, _, hl_bound⟩ := Γ.concrete_single_fiber_bound hw₀.le hw hx_const (hzero_pole_coord hH_pos)
  have hgt : (1 + σ) * H_sum < d_W :=
    step4_single_fiber_contradiction (hw l) hθ0 hmargin hH_pos hl_bound
  linarith

/-- **Period/Torsion-Case Concrete Curve Inequality (`concrete_period_curve_inequality`):**
Combines Steps 1–3 of `concrete_curve_inequality` (using `Γ.concreteCurve_functionField`,
`Γ.d_ext`, `Γ.omegaE_pullback`, `Γ.omegaE_pullback_ne_zero_of_nonconst`, and
`Γ.concrete_conormal_rref_dichotomy`) with `PeriodInterpolationBridge.single_fiber_curve_bound_period`
for the period/torsion case where `Γ` may either miss a coordinate hyperplane containing `L_line`
or coincide with `L_line`. -/
theorem concrete_period_curve_inequality
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star d_W H_sum w₁ wₘ : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hd_nn : 0 ≤ d_W) (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep_line : (1 + σ) * (K : ℝ) * θ * w₁ < wₘ)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    (ev : ∀ N : ℝ, polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hzero_pole : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
      ∀ (M_pole M_zero : ℝ),
        InPolarSectionSpace w₀ w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * H_sum →
        M_zero ≤ M_pole * d_W)
    {Place : Type*}
    (embed : Place → (Γ.FuncField →ₐ[ℂ] LaurentSeries ℂ))
    (expand : Place → (Γ.DiffModule →ₗ[ℂ] LaurentSeries ℂ))
    (hcompat : ∀ (p : Place) (f : Γ.FuncField),
      expand p (Γ.d_ext f) = LaurentSeries.derivative ℂ (embed p f))
    (hregular : ∀ (f : Γ.FuncField),
      (∀ p : Place, (0 : WithTop ℤ) ≤ (embed p f).orderTop) → IsRegularOnCurve Γ f)
    (hω_hol : ∀ p : Place, (0 : WithTop ℤ) ≤ (expand p Γ.omegaE_pullback).orderTop)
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
    (hperiod_fiber : (∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c) → 0 < H_sum →
      ∃ j : Fin m, ((w j / θ) * H_sum ≤ w j * d_W) ∨
        (1 / w₁ ≤ d_W ∧ H_sum ≤ (K : ℝ) * θ / wₘ)) :
    (1 + σ) * H_sum ≤ d_W := by
  by_contra hlt
  push Not at hlt
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith
    nlinarith
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A B hm hK hw₀ hv₀ hθ0 hθ1 hσ hw hvol
  obtain ⟨_, hex⟩ := hstep1 N₀ le_rfl
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex (ev N₀)
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hv0 : 0 < vFull 0 := hv₀
  have hv_nn : ∀ i : Fin m, 0 ≤ vFull i.succ := fun i => (div_pos (hw i) hθ0).le
  have hderiv_van : ∀ γ : Fin (m + 1) → ℕ,
      jetCost vFull γ ≤ (σ / (1 + (1 + σ) * (w₀ / v₀))) * N₀ →
      frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    exact (deriv_vanishes_on_curve hw₀ hσ hN₀_pos hH_pos hlt
      (fun i => (hw i).le) hv0 hv_nn F_N.2 γ hγ (fun f => f ∈ Γ.p)
      (hzero_pole N₀ F_N hF_ev γ hγ)).2.2
  obtain ⟨Z, hZ_desc, hZ_bounds, hZ_persist⟩ := hchain N₀ F_N hN₀_pos hF_ne hderiv_van
  obtain ⟨r, hr_eq⟩ := exists_persistent_dimension Z dim hmono hZ_desc hZ_bounds
  obtain ⟨n, g, hg, hW_ne, htrans⟩ := hZ_persist r hr_eq
  obtain ⟨k, M, piv, hRREF, hspan, _, hcase1, hcase2⟩ := Γ.concrete_conormal_rref_dichotomy g hg
  have hk : 1 ≤ k := by
    by_contra hlt_k
    have hk0 : k = 0 := by omega
    subst hk0
    apply hW_ne
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨row, _⟩
      exact Fin.elim0 row
    · exact bot_le
  have hx_const : ∃ c : ℂ, Γ.xCoord = algebraMap ℂ Γ.FuncField c := by
    rcases normalBasis_dichotomy hsep hRREF (htrans k M piv hRREF hspan) with hc1 | hc2
    · exact (hcase1 hc1).2
    · by_contra hnonconst
      exact concrete_omegaE_not_exact_of_nonconst Γ embed expand hcompat hregular hω_hol
        hnonconst (hcase2 ⟨hk, hc2.1, hc2.2⟩).2
  obtain ⟨j, hj⟩ := hperiod_fiber hx_const hH_pos
  have hgt : (1 + σ) * H_sum < d_W :=
    single_fiber_curve_bound_period hw₁ hwₘ (hw j) hθ0 hσ.le hmargin hH_pos hsep_line hj
  linarith

end ConcreteCurveInequality

/-! ### Part 2: Blow-up Cohomology Vanishing to Concrete Jet Surjectivity -/

section ConcreteBlowupSurjectivity

/-- Degree-2 index `(⟨1, hN2⟩ : Fin N).succ : Fin (N + 1)` when `2 ≤ N`. -/
abbrev finTwo {N : ℕ} (hN2 : 2 ≤ N) : Fin (N + 1) :=
  (⟨1, hN2⟩ : Fin N).succ

/-- Bridge between `NefAmpleCore.cohom C (finOne hN)` and
`RelativeBlowupVanishing.Cohom1 (C.diff ⟨0, hN⟩) (C.diff ⟨1, hN2⟩)` for any
`C : BoundedFDComplex K N` with `2 ≤ N`. -/
lemma subsingleton_cohom1_of_boundedFDComplex {K : Type*} [Field K] {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N)
    (C : BoundedFDComplex K N)
    (hsub : Subsingleton (cohom C (finOne hN))) :
    Subsingleton (Cohom1 (C.diff ⟨0, hN⟩) (C.diff ⟨1, hN2⟩)) := by
  have hcoc : cocycles C (finOne hN) = LinearMap.ker (C.diff ⟨1, hN2⟩) :=
    cocycles_castSucc C ⟨1, hN2⟩
  have hcob : coboundaries C (finOne hN) = LinearMap.range (C.diff ⟨0, hN⟩) :=
    coboundaries_succ C ⟨0, hN⟩
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H zx =>
    induction y using Submodule.Quotient.induction_on with
    | H zy =>
      rw [Submodule.Quotient.eq]
      have hzx : zx.1 ∈ cocycles C (finOne hN) := hcoc.symm ▸ zx.2
      have hzy : zy.1 ∈ cocycles C (finOne hN) := hcoc.symm ▸ zy.2
      have heq :
          (Submodule.Quotient.mk ⟨zx.1, hzx⟩ : cohom C (finOne hN)) =
            (Submodule.Quotient.mk ⟨zy.1, hzy⟩ : cohom C (finOne hN)) :=
        @Subsingleton.elim (cohom C (finOne hN)) hsub _ _
      rw [Submodule.Quotient.eq] at heq
      have hmem : zx.1 - zy.1 ∈ coboundaries C (finOne hN) := heq
      rw [hcob] at hmem
      exact hmem

/-- Combining `subsingleton_cohom1_of_boundedFDComplex` and
`RelativeBlowupVanishing.cechH1_subsingleton_of_blowup_complex`: vanishing of `H^1(C)` on a
`BoundedFDComplex ℂ N` (`2 ≤ N`) pulls back along a cochain comparison `(f0, f1, f2)` with
`f0` surjective and `f1` injective to `Subsingleton (CechH 1 M)`. -/
theorem cechH1_subsingleton_of_boundedFDComplex {N_proj N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N)
    (M : GradedSModule ℂ N_proj)
    (C : BoundedFDComplex ℂ N)
    (f0 : CechCochain M 0 →ₗ[ℂ] C.obj (finZero hN))
    (f1 : CechCochain M 1 →ₗ[ℂ] C.obj (finOne hN))
    (f2 : CechCochain M 2 →ₗ[ℂ] C.obj (finTwo hN2))
    (hcomm0 : f1.comp (cechDiff M 0) = (C.diff ⟨0, hN⟩).comp f0)
    (hcomm1 : f2.comp (cechDiff M 1) = (C.diff ⟨1, hN2⟩).comp f1)
    (hf0 : Function.Surjective f0)
    (hf1 : Function.Injective f1)
    (hH1 : Subsingleton (cohom C (finOne hN))) :
    Subsingleton (CechH 1 M) :=
  cechH1_subsingleton_of_blowup_complex M f0 f1 f2 hcomm0 hcomm1 hf0 hf1
    (subsingleton_cohom1_of_boundedFDComplex hN hN2 C hH1)

/-- **Concrete Blow-up Cohomology Vanishing to Concrete Surjectivity
(`concrete_surjectivity_of_blowup_system`):**
Connects:
1. `BlowupAmplenessBridge.blowup_divisor_nakai_moishezon_vanishing` (Nakai–Moishezon vanishing
   for `D = A_div - E_div` on `V_blowup` inside `sys : NakaiMoishezonSystem ℂ N hN`),
2. `RelativeBlowupVanishing.cechH1_subsingleton_of_blowup_complex` (injective Čech edge map
   pulling back `H^1(V_blowup, n D) = 0` to `CechH 1 (twist (gradedSubmodule J_n) n) = 0`), and
3. `ConcreteBlowupAmpleness.concrete_jet_surjectivity_of_H1_zero` (concrete projective model,
   CRT `globalQuotToLocal_surjective`, concrete formal expansion `concrete_localToFormal_surjective`,
   and unitriangular formal-to-uniformizing equivalence `piReparamWeightedJet_bijective`).

Proves that there exists `n₀ : ℕ` such that for all `n ≥ n₀`, BOTH `ev_unif n` and
`ev_formal n` are **surjective** on `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`. -/
theorem concrete_surjectivity_of_blowup_system
    {m N d : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    -- Nakai–Moishezon blow-up system and nef+ample divisor data for `D = A_div - E_div`.
    (hN : 1 ≤ N) (hN2 : 2 ≤ N)
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    (sys : NakaiMoishezonSystem ℂ N hN)
    (V_blowup : PolarizedCohomVariety ℂ N) (hV : sys.Mem V_blowup)
    (hd : 1 ≤ d) (hdim : V_blowup.dim = d)
    (I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I_V)
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A_div E_div : Div)
    (hnef : ∀ r ≤ d, 0 ≤ I_V (mixedArg d r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div)))
    (hample : 0 < I_V (constArg d (k₀ • A_div - E_div)))
    -- Degree-`n` cochain comparison between `CechCochain (twist (gradedSubmodule J_n) n)` and
    -- `V_blowup.complex (n : ℤ)`.
    (f0 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 0 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finZero hN))
    (f1 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 1 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finOne hN))
    (f2 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 2 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finTwo hN2))
    (hcomm0 : ∀ n : ℕ,
      (f1 n).comp (cechDiff _ 0) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN⟩).comp (f0 n))
    (hcomm1 : ∀ n : ℕ,
      (f2 n).comp (cechDiff _ 1) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN2⟩).comp (f1 n))
    (hf0 : ∀ n : ℕ, Function.Surjective (f0 n))
    (hf1 : ∀ n : ℕ, Function.Injective (f1 n))
    -- Concrete uniformizing and formal jet evaluation maps at scale `n * R`.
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
  -- Step 1: Nakai–Moishezon vanishing on `V_blowup` for `D = A_div - E_div`.
  have hvan_all :=
    blowup_divisor_nakai_moishezon_vanishing sys V_blowup hV hd hdim I_V hI
      hk₀ hσ A_div E_div hnef hample
  rcases hvan_all.2.1 with ⟨n_van, hn_van⟩
  refine ⟨n_van.toNat, fun n hn => ?_⟩
  -- Step 2: Vanishing of `H^1(V_blowup, n D)` for `n ≥ n_van.toNat`.
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hH1_blowup : Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN)) :=
    hn_van (n : ℤ) hnZ (finOne hN) (by simp [finOne])
  -- Step 3: Pull back `H^1 = 0` to `CechH 1 (twist (gradedSubmodule J_n) n)` via `(f0 n, f1 n, f2 n)`.
  have hH1_cech :
      Subsingleton
        (CechH 1 (GradedSModule.twist
          (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g n)
            (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n))
          (n : ℤ))) :=
    cechH1_subsingleton_of_boundedFDComplex hN hN2 _ (V_blowup.complex (n : ℤ))
      (f0 n) (f1 n) (f2 n) (hcomm0 n) (hcomm1 n) (hf0 n) (hf1 n) hH1_blowup
  -- Step 4: Concrete jet surjectivity on `polarSectionSubmodule` for both `ev_unif` and `ev_formal`.
  exact concrete_jet_surjectivity_of_H1_zero hw₀ hw hR M hphi P hP hy₀
    d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all n hH1_cech
    (ev_unif n) (ev_formal n) (hev_formal n) (hintertwine n)

/-- **Canonical-Model Specialization (`canonical_surjectivity_of_blowup_system`):**
Directly connects `BlowupAmplenessBridge.blowup_divisor_nakai_moishezon_vanishing`,
`RelativeBlowupVanishing.cechH1_subsingleton_of_blowup_complex`, and
`ConcreteBlowupAmpleness.canonical_jet_surjectivity_of_H1_zero` for the canonical projective
model `ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR` whenever `3 * w₀ ≤ R` and
`∀ i, w i ≤ R`. -/
theorem canonical_surjectivity_of_blowup_system
    {m N d : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (hN : 1 ≤ N) (hN2 : 2 ≤ N)
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    (sys : NakaiMoishezonSystem ℂ N hN)
    (V_blowup : PolarizedCohomVariety ℂ N) (hV : sys.Mem V_blowup)
    (hd : 1 ≤ d) (hdim : V_blowup.dim = d)
    (I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I_V)
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A_div E_div : Div)
    (hnef : ∀ r ≤ d, 0 ≤ I_V (mixedArg d r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div)))
    (hample : 0 < I_V (constArg d (k₀ • A_div - E_div)))
    (f0 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule
          (GradedSModule.polyModule ℂ
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
          (concreteCentreIdeal
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n))
        (n : ℤ)) 0 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finZero hN))
    (f1 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule
          (GradedSModule.polyModule ℂ
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
          (concreteCentreIdeal
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n))
        (n : ℤ)) 1 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finOne hN))
    (f2 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (gradedSubmodule
          (GradedSModule.polyModule ℂ
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
          (concreteCentreIdeal
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n))
        (n : ℤ)) 2 →ₗ[ℂ]
      (V_blowup.complex (n : ℤ)).obj (finTwo hN2))
    (hcomm0 : ∀ n : ℕ,
      (f1 n).comp (cechDiff _ 0) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN⟩).comp (f0 n))
    (hcomm1 : ∀ n : ℕ,
      (f2 n).comp (cechDiff _ 1) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN2⟩).comp (f1 n))
    (hf0 : ∀ n : ℕ, Function.Surjective (f0 n))
    (hf1 : ∀ n : ℕ, Function.Injective (f1 n))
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
  have hvan_all :=
    blowup_divisor_nakai_moishezon_vanishing sys V_blowup hV hd hdim I_V hI
      hk₀ hσ A_div E_div hnef hample
  rcases hvan_all.2.1 with ⟨n_van, hn_van⟩
  refine ⟨n_van.toNat, fun n hn => ?_⟩
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hH1_blowup : Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN)) :=
    hn_van (n : ℤ) hnZ (finOne hN) (by simp [finOne])
  have hH1_cech :
      Subsingleton
        (CechH 1 (GradedSModule.twist
          (gradedSubmodule
            (GradedSModule.polyModule ℂ
              (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
            (concreteCentreIdeal
              (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
            (concreteCentreIdeal_isGradedSubmodule
              (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n))
          (n : ℤ))) :=
    cechH1_subsingleton_of_boundedFDComplex hN hN2 _ (V_blowup.complex (n : ℤ))
      (f0 n) (f1 n) (f2 n) (hcomm0 n) (hcomm1 n) (hf0 n) (hf1 n) hH1_blowup
  exact canonical_jet_surjectivity_of_H1_zero hw₀ hw hR hR0 hRw P hP hy₀
    d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all n hH1_cech
    (ev_unif n) (ev_formal n) (hev_formal n) (hintertwine n)

end ConcreteBlowupSurjectivity

end EllipticLog.ConcreteTheorem46Bridge
