import EllipticLog.BivariateCurveNefBridge
import EllipticLog.ConcreteCurveChain
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.PeriodInterpolationBridge
import EllipticLog.EllipticInterpolation
import EllipticLog.BivariateLerayEdge
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Concrete Horizontal Curve Bridge for Non-Torsion and Origin-Period Blow-Ups

This module establishes the concrete horizontal curve bridge connecting the `NonCircularParams`
and `ConcreteProjectiveModel.mkCanonical` setup of `EllipticInterpolation` to the `hcurve_horiz`
hypothesis of `BivariateCurveNefBridge.bivariate_curve_nef_lift` (strictly on top of Mathlib,
ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):

1. **Section 1 — Non-Circular Quantitative Parameter Extraction (`nonCircularSigma`,
   `nonCircular_hvol`, `nonCircular_hmargin`, `nonCircular_hsep_line`):**
   - Extracts an explicit positive rational `σ := nonCircularSigma P : ℚ` directly from
     `P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2` satisfying BOTH
     `(1 + 3 * σ) ^ (P.m + 1) * K * (w₀ / v₀) * θ ^ m < 1` (`nonCircular_hvol`, from `P.hvol ≤ 1/2`)
     and `(1 + σ) * θ < 1` (`nonCircular_hmargin`, from `P.hθ1 : θ < 1`), as well as the
     period-line separation inequality `nonCircular_hsep_line`.

2. **Section 2 — Formal Obstruction for Ambient `ℙ^{M.N}` Blow-Up (`MemBlowupBihom`):**
   - Embeds each affine centre `P lam` as a projective point `modelPoint M (P lam) ∈ ℙ^{M.N}`
     in the chart `X_0 = 1` (`modelPoint_zero`, `modelPoint_injective`), and proves every
     `f ∈ concreteCentreIdeal M P d₀ d_aff g 1` vanishes at `modelPoint M (P lam)`
     (`concreteCentreIdeal_eval_modelPoint_eq_zero`).
   - Proves that on any projective secant line `L = \overline{q₁ q₂} ⊆ ℙ^{M.N}` joining two
     distinct centres `P lam₁ ≠ P lam₂`, EVERY generator `gens j` of
     `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen` pulls back to a univariate
     polynomial divisible by `X * (X - 1)` (`secant_line_X_mul_X_sub_one_dvd`), while at least
     one generator does NOT vanish identically on `L` (`secant_line_exists_gen_ne_zero`).
   - Deduces that the pullback GCD `h` has `2 ≤ h.natDegree` (`secant_line_gcd_natDegree_ge_two`),
     so the strict transform `\tilde{L} ⊆ Bl_{J_tr}(ℙ^{M.N})` has `A_geom · \tilde{L} = 1 > 0`
     and `E_geom k₀_gen · \tilde{L} = deg(h) ≥ 2`, violating
     `(1 + σ) * (E_geom k₀_gen · \tilde{L}) ≤ A_geom · \tilde{L}` for EVERY `σ ≥ 0`
     (`ambient_secant_line_violates_nef_ineq`).
   - This formally proves that the horizontal curve inequality holds on the embedded blow-up
     `Bl_{J_tr}(X) ⊆ Bl_{J_tr}(ℙ^{M.N})` (`MemSubvarietyBlowupBihom M gens k_seg`, where
     `baseModelIdeal M ≤ comap xEmbed I_bihom`), NOT on the unconditioned ambient `ℙ^{M.N}` blow-up.

3. **Section 3 — Embedded Blow-Up Family & Base Projection to `ConcreteCurveModel`
   (`ker_phi_eq_sup`, `baseProjIdeal_isPrime`, `exists_concreteCurveModel_of_prime`):**
   - Defines `xEmbed`, `baseModelIdeal M := homogeneousPreimageIdeal M.phi ⊥`,
     `MemSubvarietyBlowupBihom M gens k_seg`, and `baseProjIdeal M I_bihom`.
   - Proves `ker_phi_eq_sup`: `RingHom.ker M.phi.toRingHom = baseModelIdeal M ⊔ ⟨X 0 - 1⟩`.
   - Proves `baseProjIdeal_isPrime`: any homogeneous prime ideal `I_base` containing
     `baseModelIdeal M` with `X 0 ∉ I_base` maps under surjective `M.phi` to a prime ideal
     `p = Ideal.map M.phi I_base` of `EllipticAffineRing ℂ A_c B_c m`.
   - Proves `exists_concreteCurveModel_of_prime`: via Mathlib's Noether Normalization
     (`exists_integral_inj_algHom_of_fg`) and Going-Up (`Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime`),
     every prime ideal `p` with `ringKrullDim (EllipticAffineRing ℂ A_c B_c m ⧸ p) = 1`
     admits a `Γ : ConcreteCurveModel A_c B_c m` with `Γ.p = p`.

4. **Section 4 — Horizontal Curve Bridges & Kleiman Lift for Both Branches:**
   - `hcurve_horiz_of_component_sum`: 1-cycle component-sum linearity lemma.
   - `concrete_nonTorsion_component_ineq` & `concrete_nonTorsion_hcurve_horiz`: wires
     `ConcreteCurveChain.unconditional_concrete_curve_inequality` + `NonCircularParams` into
     the exact `hcurve_horiz` predicate of `BivariateCurveNefBridge.bivariate_curve_nef_lift`.
   - `concrete_originPeriod_component_ineq` & `concrete_originPeriod_hcurve_horiz`: wires
     `PeriodInterpolationBridge.single_fiber_curve_bound_period` +
     `BivariateCurveNefBridge.horizontal_curve_geom_base_nef_period` + `NonCircularParams` into
     the exact `hcurve_horiz` predicate of `BivariateCurveNefBridge.bivariate_curve_nef_lift`.
   - `concrete_nonTorsion_bivariate_curve_nef_lift` & `concrete_originPeriod_bivariate_curve_nef_lift`:
     end-to-end instantiations of `BivariateCurveNefBridge.bivariate_curve_nef_lift`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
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
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.CurveBaseBlowup
open EllipticLog.BivariateNakaiVanishing
open EllipticLog.BivariateCurveNefBridge
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.PeriodInterpolationBridge
open EllipticLog.EllipticInterpolation
open EllipticLog.BivariateLerayEdge
open EllipticLog.Section567Pipeline

namespace EllipticLog.ConcreteCurveBridge

/-! ### Section 1: Quantitative Parameter Extraction from `NonCircularParams` -/

section NonCircularSigma

/-- Elementary Bernoulli bound: `1 - n * x ≤ (1 - x) ^ n` for `x ≤ 1`. -/
private lemma bernoulli_sub_le' {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hsq : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- For `1 ≤ n` and `0 < x ≤ 1 / (2 * n)`, we have `(1 + x) ^ n < 2`. -/
lemma one_add_pow_lt_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx_le : x ≤ 1 / (2 * (n : ℝ))) :
    (1 + x) ^ n < 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnx : (n : ℝ) * x ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hx_le
    linarith
  have hx_lt1 : x < 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hprod_lt1 : (1 + x) * (1 - x) < 1 := by nlinarith
  have hpow_lt1 : ((1 + x) * (1 - x)) ^ n < 1 :=
    pow_lt_one₀ (mul_nonneg (by linarith) h1mx_pos.le) hprod_lt1 (by omega)
  rw [mul_pow] at hpow_lt1
  have hbern : 1 / 2 ≤ (1 - x) ^ n := by
    have hb := bernoulli_sub_le' hx_lt1.le n
    linarith
  have h1px_pos : 0 < (1 + x) ^ n := pow_pos (by linarith) n
  nlinarith

/-- Explicit positive rational margin `σ : ℚ` extracted from `NonCircularParams`,
simultaneously guaranteeing `hvol` (`(1 + 3 * σ)^(m + 1) * K * (w₀ / v₀) * θ^m < 1`)
and `hmargin` (`(1 + σ) * θ < 1`). -/
def nonCircularSigma {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : ℚ :=
  min (1 / (6 * ((P.m + 1 : ℕ) : ℚ))) ((1 - P.θ) / (2 * P.θ))

theorem nonCircularSigma_pos {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    0 < nonCircularSigma P := by
  unfold nonCircularSigma
  rw [lt_min_iff]
  have hθ0 : (0 : ℚ) < P.θ := by exact_mod_cast P.hθ0
  have hθ1 : P.θ < 1 := by exact_mod_cast P.hθ1
  exact ⟨by positivity, div_pos (by linarith) (by linarith)⟩

theorem nonCircularSigma_pos_real {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    0 < (nonCircularSigma P : ℝ) := by
  exact_mod_cast nonCircularSigma_pos P

theorem nonCircular_hw₀_pos {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    (0 : ℝ) < (P.w₀ : ℝ) := by
  rw [P.hw₀_eq]; push_cast
  have hCw : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hCw_ge1
  have hK : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
  positivity

/-- Unconditional volume inequality `hvol` for `σ = nonCircularSigma P` from `P.hvol ≤ 1 / 2`. -/
theorem nonCircular_hvol {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) *
      (P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m < 1 := by
  have hσ_pos : 0 < (nonCircularSigma P : ℝ) := nonCircularSigma_pos_real P
  have hσ_le : (nonCircularSigma P : ℝ) ≤ 1 / (6 * ((P.m + 1 : ℕ) : ℝ)) := by
    have hq : nonCircularSigma P ≤ 1 / (6 * ((P.m + 1 : ℕ) : ℚ)) := min_le_left _ _
    have hqr : ((nonCircularSigma P : ℚ) : ℝ) ≤ ((1 / (6 * ((P.m + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hqr
  have h3σ_le : 3 * (nonCircularSigma P : ℝ) ≤ 1 / (2 * ((P.m + 1 : ℕ) : ℝ)) := by
    have hm1_pos : (0 : ℝ) < ((P.m + 1 : ℕ) : ℝ) := by positivity
    have h1 : 3 * (1 / (6 * ((P.m + 1 : ℕ) : ℝ))) = 1 / (2 * ((P.m + 1 : ℕ) : ℝ)) := by
      field_simp; ring
    nlinarith
  have hpow_lt2 : (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) < 2 :=
    one_add_pow_lt_two (Nat.succ_pos P.m) (by linarith) h3σ_le
  have hvol_half : (P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m ≤ 1 / 2 := P.hvol
  have hrew : (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) *
      (P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m =
      (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) *
        ((P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m) := by ring
  rw [hrew]
  have hstep1 : (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) *
      ((P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m) ≤
      (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hvol_half (pow_nonneg (by linarith) _)
  linarith

/-- Unconditional margin inequality `hmargin : (1 + σ) * θ < 1` for `σ = nonCircularSigma P`. -/
theorem nonCircular_hmargin {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    (1 + (nonCircularSigma P : ℝ)) * (P.θ : ℝ) < 1 := by
  have hσ_le : (nonCircularSigma P : ℝ) ≤ (1 - (P.θ : ℝ)) / (2 * (P.θ : ℝ)) := by
    have hq : nonCircularSigma P ≤ (1 - P.θ) / (2 * P.θ) := min_le_right _ _
    exact_mod_cast hq
  have hθ0 : 0 < (P.θ : ℝ) := P.hθ0
  have hθ1 : (P.θ : ℝ) < 1 := P.hθ1
  have hmul : (nonCircularSigma P : ℝ) * (P.θ : ℝ) ≤ (1 - (P.θ : ℝ)) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hσ_le hθ0.le
    have h2 : (1 - (P.θ : ℝ)) / (2 * (P.θ : ℝ)) * (P.θ : ℝ) = (1 - (P.θ : ℝ)) / 2 := by
      field_simp
    linarith
  linarith

/-- Period-line separation inequality `hsep_line` for `σ = nonCircularSigma P`:
holds whenever `2 * K * θ * w₁ ≤ wₘ` (since `1 + nonCircularSigma P < 2`). -/
theorem nonCircular_hsep_line {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ) :
    (1 + (nonCircularSigma P : ℝ)) * (P.K : ℝ) * (P.θ : ℝ) * w₁ < wₘ := by
  have hσ_le : (nonCircularSigma P : ℝ) ≤ 1 / (6 * ((P.m + 1 : ℕ) : ℝ)) := by
    have hq : nonCircularSigma P ≤ 1 / (6 * ((P.m + 1 : ℕ) : ℚ)) := min_le_left _ _
    have hqr : ((nonCircularSigma P : ℚ) : ℝ) ≤ ((1 / (6 * ((P.m + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hqr
  have hσ_lt1 : (nonCircularSigma P : ℝ) < 1 := by
    have hm1 : (1 : ℝ) ≤ ((P.m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos P.m
    have h1 : 1 / (6 * ((P.m + 1 : ℕ) : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
  have hfac : 0 < (P.K : ℝ) * (P.θ : ℝ) * w₁ := mul_pos (mul_pos hK_pos P.hθ0) hw₁
  nlinarith

end NonCircularSigma

/-! ### Section 2: Formal Obstruction for Ambient `ℙ^{M.N}` Blow-Up (`MemBlowupBihom`) -/

section AmbientSecantLineObstruction

variable {A_c B_c : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
  {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Projective coordinate tuple `q_P : Fin (M.N + 1) → ℂ` of an affine point `P ∈ E° × 𝔸^m`
under `M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR`, normalized with `q_P 0 = 1`. -/
def modelPoint (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (P : AffinePoint ℂ A_c B_c m) : Fin (M.N + 1) → ℂ :=
  fun j => evalPoint P (M.basisSec j)

@[simp]
lemma modelPoint_zero (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (P : AffinePoint ℂ A_c B_c m) :
    modelPoint M P 0 = 1 := by
  simp [modelPoint, M.basisSec_zero]

/-- Evaluating a polynomial `f ∈ PolyRing ℂ M.N` at `modelPoint M P` equals evaluating
`M.phi f ∈ R_EA A_c B_c m` at `P`. -/
lemma eval_modelPoint_eq_evalPoint_phi (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (P : AffinePoint ℂ A_c B_c m) (f : PolyRing ℂ M.N) :
    MvPolynomial.eval (modelPoint M P) f = evalPoint P (M.phi f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval_C, M.phi_C, evalPoint_C_ofBase]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.eval_X, M.phi_X, hp]
    rfl

/-- Whenever `M.phi` is surjective, `modelPoint M` is injective on `AffinePoint ℂ A_c B_c m`. -/
theorem modelPoint_injective (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi) :
    Function.Injective (modelPoint M) := by
  intro P₁ P₂ heq
  have heval_eq : ∀ s : R_EA A_c B_c m, evalPoint P₁ s = evalPoint P₂ s := by
    intro s
    rcases hphi s with ⟨f, rfl⟩
    rw [← eval_modelPoint_eq_evalPoint_phi M P₁ f, ← eval_modelPoint_eq_evalPoint_phi M P₂ f, heq]
  ext
  · have hx := heval_eq (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))
    simpa using hx
  · have hy := heval_eq (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))
    simpa using hy
  · rename_i i
    have hi := heval_eq (MvPolynomial.X i)
    simpa using hi

/-- Every polynomial `f ∈ concreteCentreIdeal M P d₀ d_aff g 1` vanishes at `modelPoint M (P lam)`
for every centre `lam : Λ`. -/
theorem concreteCentreIdeal_eval_modelPoint_eq_zero
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (g : Λ → Fin m → Polynomial ℂ) (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {f : PolyRing ℂ M.N} (hf : f ∈ concreteCentreIdeal M P d₀ d_aff g 1) (lam : Λ) :
    MvPolynomial.eval (modelPoint M (P lam)) f = 0 := by
  rw [eval_modelPoint_eq_evalPoint_phi]
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hd_mem : M.phi (MvPolynomial.homogeneousComponent d f) ∈
      ⨅ lam' : Λ, centreWeightedIdeal (P lam') (d₀ lam') (d_aff lam') (g lam') ^ 1 := hf d
  rw [Ideal.mem_iInf] at hd_mem
  have hlam : M.phi (MvPolynomial.homogeneousComponent d f) ∈
      centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) := by
    simpa [pow_one] using hd_mem lam
  exact centreWeightedIdeal_le_maxIdeal (P lam) (d₀ lam) (hd₀ lam) (d_aff lam) (hd_aff lam)
    (g lam) (hg lam) hlam

/-- Pullback of a polynomial `f ∈ PolyRing ℂ N` to the affine secant line
`t ↦ (1 - t) • q₀ + t • q₁` joining `q₀, q₁ ∈ ℂ^{N + 1}`. -/
def secantLinePullback {N : ℕ} (q₀ q₁ : Fin (N + 1) → ℂ) :
    PolyRing ℂ N →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun j : Fin (N + 1) =>
    Polynomial.C (q₀ j) * (1 - Polynomial.X) + Polynomial.C (q₁ j) * Polynomial.X)

lemma secantLinePullback_eval {N : ℕ} (q₀ q₁ : Fin (N + 1) → ℂ)
    (f : PolyRing ℂ N) (t : ℂ) :
    (secantLinePullback q₀ q₁ f).eval t =
      MvPolynomial.eval (fun j => q₀ j * (1 - t) + q₁ j * t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [secantLinePullback]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, MvPolynomial.eval_X, hp]
    simp [secantLinePullback]

lemma secantLinePullback_eval_zero {N : ℕ} (q₀ q₁ : Fin (N + 1) → ℂ) (f : PolyRing ℂ N) :
    (secantLinePullback q₀ q₁ f).eval 0 = MvPolynomial.eval q₀ f := by
  rw [secantLinePullback_eval]
  exact congrArg (fun v => MvPolynomial.eval v f) (funext fun j => by ring)

lemma secantLinePullback_eval_one {N : ℕ} (q₀ q₁ : Fin (N + 1) → ℂ) (f : PolyRing ℂ N) :
    (secantLinePullback q₀ q₁ f).eval 1 = MvPolynomial.eval q₁ f := by
  rw [secantLinePullback_eval]
  exact congrArg (fun v => MvPolynomial.eval v f) (funext fun j => by ring)

/-- Every `f ∈ concreteCentreIdeal M P d₀ d_aff g 1` pulls back on the secant line joining
`modelPoint M (P lam₁)` and `modelPoint M (P lam₂)` to a polynomial divisible by `X * (X - 1)`. -/
theorem secant_line_X_mul_X_sub_one_dvd
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (g : Λ → Fin m → Polynomial ℂ) (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (lam₁ lam₂ : Λ)
    {f : PolyRing ℂ M.N} (hf : f ∈ concreteCentreIdeal M P d₀ d_aff g 1) :
    Polynomial.X * (Polynomial.X - 1) ∣
      secantLinePullback (modelPoint M (P lam₁)) (modelPoint M (P lam₂)) f := by
  set p := secantLinePullback (modelPoint M (P lam₁)) (modelPoint M (P lam₂)) f
  have h0 : p.eval 0 = 0 := by
    rw [secantLinePullback_eval_zero]
    exact concreteCentreIdeal_eval_modelPoint_eq_zero M P d₀ hd₀ d_aff hd_aff g hg hf lam₁
  have h1 : p.eval 1 = 0 := by
    rw [secantLinePullback_eval_one]
    exact concreteCentreIdeal_eval_modelPoint_eq_zero M P d₀ hd₀ d_aff hd_aff g hg hf lam₂
  have hdvd0 : Polynomial.X ∣ p := by
    have := Polynomial.dvd_iff_isRoot.mpr h0
    simpa using this
  rcases hdvd0 with ⟨r, hr⟩
  have hr1 : r.eval 1 = 0 := by
    have he := congrArg (Polynomial.eval 1) hr
    simp only [h1, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at he
    exact he.symm
  have hdvd1 : Polynomial.X - 1 ∣ r := by
    have := Polynomial.dvd_iff_isRoot.mpr hr1
    simpa using this
  rcases hdvd1 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hr, hq]; ring

/-- For any two distinct centres `P lam₁ ≠ P lam₂` (with `M.phi` surjective) and equal-degree
generators `gens` spanning `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen`,
at least one generator `gens j` does NOT vanish identically on the secant line
`L = \overline{q_{lam₁} q_{lam₂}}`. -/
theorem secant_line_exists_gen_ne_zero
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {M_gen k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    {lam₁ lam₂ : Λ} (hne : lam₁ ≠ lam₂) :
    ∃ j : Fin (M_gen + 1),
      secantLinePullback (modelPoint M (P lam₁)) (modelPoint M (P lam₂)) (gens j) ≠ 0 := by
  let q₁ := modelPoint M (P lam₁)
  let q₂ := modelPoint M (P lam₂)
  have hq_ne : q₁ ≠ q₂ := fun h => hne (hP (modelPoint_injective M hphi h))
  have hline_inj : Function.Injective (fun t : ℂ => fun j : Fin (M.N + 1) => q₁ j * (1 - t) + q₂ j * t) := by
    intro t₁ t₂ ht
    have hex_j : ∃ j : Fin (M.N + 1), q₁ j ≠ q₂ j := by
      by_contra hall; push Not at hall; exact hq_ne (funext hall)
    rcases hex_j with ⟨j, hj⟩
    have hval := congrFun ht j
    have hdiff : (q₂ j - q₁ j) * (t₁ - t₂) = 0 := by linear_combination hval
    have hqsub : q₂ j - q₁ j ≠ 0 := sub_ne_zero.mpr hj.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hqsub)
  have hfin_bad : ({t : ℂ | ∃ lam : Λ, (fun j => q₁ j * (1 - t) + q₂ j * t) = modelPoint M (P lam)}).Finite := by
    have heq : {t : ℂ | ∃ lam : Λ, (fun j => q₁ j * (1 - t) + q₂ j * t) = modelPoint M (P lam)} =
        ⋃ lam ∈ (Set.univ : Set Λ),
          (fun t : ℂ => fun j : Fin (M.N + 1) => q₁ j * (1 - t) + q₂ j * t) ⁻¹' {modelPoint M (P lam)} := by
      ext t; simp
    rw [heq]
    refine Set.Finite.biUnion (Set.toFinite (Set.univ : Set Λ)) fun lam _ => ?_
    exact (Set.finite_singleton (modelPoint M (P lam))).preimage (hline_inj.injOn)
  have hex_t₀ : ∃ t₀ : ℂ, ∀ lam : Λ, (fun j => q₁ j * (1 - t₀) + q₂ j * t₀) ≠ modelPoint M (P lam) := by
    by_contra hall
    push Not at hall
    have huniv : {t : ℂ | ∃ lam : Λ, (fun j => q₁ j * (1 - t) + q₂ j * t) = modelPoint M (P lam)} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [huniv] at hfin_bad
    exact Set.infinite_univ hfin_bad
  rcases hex_t₀ with ⟨t₀, ht₀⟩
  let q_t : Fin (M.N + 1) → ℂ := fun j => q₁ j * (1 - t₀) + q₂ j * t₀
  have hqt0 : q_t 0 = 1 := by
    dsimp only [q_t, q₁, q₂]
    rw [modelPoint_zero, modelPoint_zero]
    ring
  have hex_lin : ∀ lam : Λ, ∃ L : PolyRing ℂ M.N,
      L.IsHomogeneous 1 ∧ M.phi L ∈ maxIdeal (P lam) ∧ MvPolynomial.eval q_t L ≠ 0 := by
    intro lam
    have hne_lam : q_t ≠ modelPoint M (P lam) := ht₀ lam
    have hex_j : ∃ j : Fin (M.N + 1), q_t j ≠ modelPoint M (P lam) j := by
      by_contra hall; push Not at hall; exact hne_lam (funext hall)
    rcases hex_j with ⟨j, hj⟩
    let L : PolyRing ℂ M.N := MvPolynomial.X j - MvPolynomial.C (modelPoint M (P lam) j) * MvPolynomial.X 0
    refine ⟨L, ?_, ?_, ?_⟩
    · have h1 : (MvPolynomial.X j : PolyRing ℂ M.N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
      have h2 : (MvPolynomial.C (modelPoint M (P lam) j) * MvPolynomial.X 0 : PolyRing ℂ M.N).IsHomogeneous 1 := by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
      exact h1.sub h2
    · rw [mem_maxIdeal_iff, ← eval_modelPoint_eq_evalPoint_phi]
      simp [L, modelPoint_zero]
    · simp only [L, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hqt0, mul_one]
      exact sub_ne_zero.mpr hj
  choose L hL_hom hL_max hL_ne using hex_lin
  let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1
  let F : PolyRing ℂ M.N := MvPolynomial.X 0 ^ k₀_gen * ∏ lam : Λ, L lam ^ D lam
  have hF_hom : F.IsHomogeneous (k₀_gen + ∑ lam : Λ, D lam) := by
    have hX0 : (MvPolynomial.X (0 : Fin (M.N + 1)) ^ k₀_gen : PolyRing ℂ M.N).IsHomogeneous k₀_gen := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow k₀_gen
    have hprod : (∏ lam : Λ, L lam ^ D lam).IsHomogeneous (∑ lam : Λ, D lam) := by
      have hgen : ∀ s : Finset Λ, (∏ lam ∈ s, L lam ^ D lam).IsHomogeneous (∑ lam ∈ s, D lam) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact MvPolynomial.isHomogeneous_one _ _
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have ha_pow : (L a ^ D a).IsHomogeneous (D a) := by
            simpa using (hL_hom a).pow (D a)
          exact ha_pow.mul ih
      exact hgen Finset.univ
    exact hX0.mul hprod
  have hF_mem_J1 : F ∈ concreteCentreIdeal M P d₀ d_aff g 1 := by
    rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hF_hom, Ideal.mem_iInf]
    intro lam
    rw [pow_one]
    have hL_pow : M.phi (L lam ^ D lam) ∈ centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) := by
      rw [map_pow]
      exact maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
        (Ideal.pow_mem_pow (hL_max lam) (D lam))
    have hdiv : L lam ^ D lam ∣ F := by
      refine dvd_mul_of_dvd_right ?_ _
      exact Finset.dvd_prod_of_mem (fun lam' => L lam' ^ D lam') (Finset.mem_univ lam)
    rcases hdiv with ⟨Q, hQ⟩
    rw [hQ, map_mul]
    exact Ideal.mul_mem_right _ _ hL_pow
  have hF_mem_tr : F ∈ idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen := by
    refine ⟨hF_mem_J1, fun d hd => ?_⟩
    rw [MvPolynomial.homogeneousComponent_of_mem hF_hom]
    simp [show d ≠ k₀_gen + ∑ lam : Λ, D lam by omega]
  have hF_eval_ne : MvPolynomial.eval q_t F ≠ 0 := by
    dsimp only [F]
    rw [map_mul, map_pow, MvPolynomial.eval_X, hqt0, one_pow, one_mul, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun lam _ => by
      rw [map_pow]; exact pow_ne_zero _ (hL_ne lam)
  rw [← hspan] at hF_mem_tr
  by_contra hall
  push Not at hall
  have hker : Ideal.span (Set.range gens) ≤ RingHom.ker (MvPolynomial.eval q_t) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hj0 := hall j
    have hev := congrArg (Polynomial.eval t₀) hj0
    rw [secantLinePullback_eval, Polynomial.eval_zero] at hev
    exact hev
  exact hF_eval_ne (hker hF_mem_tr)

/-- **Secant-Line Pullback GCD Degree ≥ 2 (`secant_line_gcd_natDegree_ge_two`):**
On any secant line `L = \overline{q_{lam₁} q_{lam₂}} ⊆ ℙ^{M.N}` joining two distinct centres
`P lam₁ ≠ P lam₂`, the GCD `h` of the pullbacks of all `gens j` is nonzero and has `2 ≤ h.natDegree`. -/
theorem secant_line_gcd_natDegree_ge_two
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (g : Λ → Fin m → Polynomial ℂ) (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {M_gen k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    {lam₁ lam₂ : Λ} (hne : lam₁ ≠ lam₂) :
    let h : Polynomial ℂ :=
      Finset.univ.gcd (fun j : Fin (M_gen + 1) =>
        secantLinePullback (modelPoint M (P lam₁)) (modelPoint M (P lam₂)) (gens j))
    h ≠ 0 ∧ 2 ≤ h.natDegree := by
  intro h
  obtain ⟨j₀, hj₀⟩ := secant_line_exists_gen_ne_zero M hphi P hP d₀ d_aff g hg gens hspan hne
  have hh_ne : h ≠ 0 := by
    intro h0
    have hdvd : h ∣ secantLinePullback (modelPoint M (P lam₁)) (modelPoint M (P lam₂)) (gens j₀) :=
      Finset.gcd_dvd (Finset.mem_univ j₀)
    rw [h0, zero_dvd_iff] at hdvd
    exact hj₀ hdvd
  have hxx_dvd : Polynomial.X * (Polynomial.X - 1) ∣ h := by
    apply Finset.dvd_gcd
    intro j _
    have hj_mem : gens j ∈ concreteCentreIdeal M P d₀ d_aff g 1 := by
      have h1 : gens j ∈ idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen := by
        rw [← hspan]; exact Ideal.subset_span ⟨j, rfl⟩
      exact idealTrunc_le _ _ h1
    exact secant_line_X_mul_X_sub_one_dvd M P d₀ hd₀ d_aff hd_aff g hg lam₁ lam₂ hj_mem
  have hdeg_le : (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ).natDegree ≤ h.natDegree :=
    Polynomial.natDegree_le_of_dvd hxx_dvd hh_ne
  have hdeg_xx : (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ).natDegree = 2 := by
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hX1_ne, Polynomial.natDegree_X,
      ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  exact ⟨hh_ne, by omega⟩

/-- **Formal Obstruction to Ambient `ℙ^{M.N}` Horizontal Curve Inequality
(`ambient_secant_line_violates_nef_ineq`):**
Any curve `C` on `Bl_{J_tr}(ℙ^{M.N})` with `A_geom · C = 1` and `E_geom k₀_gen · C = deg(h) ≥ 2`
(such as the strict transform of any secant line `\overline{q₁ q₂} ⊆ ℙ^{M.N}`) violates
`(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C` for EVERY `σ ≥ 0`. -/
theorem ambient_secant_line_violates_nef_ineq {k₀_gen : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (Q : MvPolynomial (Fin 2) ℚ)
    (hA : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) = 1)
    (hE : 2 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen))) :
    ¬ ((1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) := by
  intro hineq
  rw [hA] at hineq
  nlinarith

end AmbientSecantLineObstruction

/-! ### Section 3: Embedded Blow-Up Family & Base Projection to `ConcreteCurveModel` -/

section BaseProjectionToCurveModel

/-- Embedding `PolyRing ℂ N →ₐ[ℂ] BihomRing N M_gen` into the first (`X`) variables. -/
def xEmbed (N M_gen : ℕ) : PolyRing ℂ N →ₐ[ℂ] BihomRing N M_gen :=
  MvPolynomial.rename Sum.inl

lemma xEmbed_X (N M_gen : ℕ) (i : Fin (N + 1)) :
    xEmbed N M_gen (MvPolynomial.X i) = MvPolynomial.X (Sum.inl i) := by
  simp [xEmbed]

lemma xEmbed_isBihomogeneous {N M_gen d : ℕ} {p : PolyRing ℂ N} (hp : p.IsHomogeneous d) :
    IsBihomogeneous (xEmbed N M_gen p) d 0 := by
  rw [p.as_sum, map_sum]
  intro e he
  rw [MvPolynomial.coeff_sum] at he
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [xEmbed, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hαe
  · subst hαe
    have hα_deg : α.degree = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hα)
      rw [Finsupp.weight_apply] at h1
      have h2 : α.sum (fun _ k => k) = d := by simpa using h1
      rw [Finsupp.degree_eq_sum]
      exact (Finsupp.sum_fintype α (fun _ k => k) (fun _ => rfl)).symm.trans h2
    constructor
    · unfold xDeg
      rw [← hα_deg, Finsupp.degree_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Sum.inl.injEq]
      rw [Finsupp.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    · unfold yDeg
      apply Finset.sum_eq_zero
      intro j _
      exact Finsupp.mapDomain_of_notMem_range α (Sum.inr j) (by rintro ⟨i, hi⟩; cases hi)
  · exact absurd rfl hne

/-- The homogeneous defining ideal `I_X = homogeneousPreimageIdeal M.phi ⊥` of the embedded
compactification `X = \overline{E° × 𝔸^m} ⊆ ℙ^{M.N}`. -/
def baseModelIdeal {A_c B_c : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR) :
    Ideal (PolyRing ℂ M.N) :=
  homogeneousPreimageIdeal M.phi ⊥

/-- The embedded blow-up family `MemSubvarietyBlowupBihom M gens k_seg`: saturated bihomogeneous
ideals on `Bl_{J_tr}(X) ⊆ Bl_{J_tr}(ℙ^{M.N})` containing both `reesBlowupIdeal gens` and
`baseModelIdeal M` in the `X`-variables. -/
def MemSubvarietyBlowupBihom {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ)
    (I_bihom : Ideal (BihomRing M.N M_gen)) : Prop :=
  MemBlowupBihom gens k_seg I_bihom ∧
  baseModelIdeal M ≤ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom

/-- Homogenization of `f : PolyRing ℂ N` to degree `D` using `X 0`:
`homogAtX0 D f = ∑ d ∈ range (D + 1), X 0 ^ (D - d) * homogeneousComponent d f`. -/
def homogAtX0 {N : ℕ} (D : ℕ) (f : PolyRing ℂ N) : PolyRing ℂ N :=
  ∑ d ∈ Finset.range (D + 1),
    MvPolynomial.X (0 : Fin (N + 1)) ^ (D - d) * MvPolynomial.homogeneousComponent d f

lemma homogAtX0_isHomogeneous {N : ℕ} (D : ℕ) (f : PolyRing ℂ N) :
    (homogAtX0 D f).IsHomogeneous D := by
  unfold homogAtX0
  apply MvPolynomial.IsHomogeneous.sum
  intro d hd
  have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 : (MvPolynomial.X (0 : Fin (N + 1)) ^ (D - d) : PolyRing ℂ N).IsHomogeneous (D - d) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (N + 1))).pow (D - d)
  have h2 := MvPolynomial.homogeneousComponent_isHomogeneous d f
  simpa [Nat.sub_add_cancel hd_le] using h1.mul h2

lemma homogAtX0_add {N : ℕ} (D : ℕ) (f g : PolyRing ℂ N) :
    homogAtX0 D (f + g) = homogAtX0 D f + homogAtX0 D g := by
  unfold homogAtX0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_add, mul_add]

lemma homogAtX0_one {N : ℕ} (D : ℕ) :
    homogAtX0 (N := N) D 1 = MvPolynomial.X (0 : Fin (N + 1)) ^ D := by
  unfold homogAtX0
  rw [Finset.sum_eq_single 0]
  · simp [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ)]
  · intro d _ hd0
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ)]
    simp [hd0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h

lemma sum_homogeneousComponent_range {N : ℕ} {D : ℕ} {f : PolyRing ℂ N}
    (hD : f.totalDegree ≤ D) :
    ∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d f = f := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) (fun d _ hd => by
    rw [Finset.mem_range] at hd
    exact MvPolynomial.homogeneousComponent_eq_zero d f (by omega))).symm

lemma X0_sub_one_dvd_one_sub_X0_pow {N : ℕ} (k : ℕ) :
    (MvPolynomial.X (0 : Fin (N + 1)) - 1 : PolyRing ℂ N) ∣
      (1 - MvPolynomial.X (0 : Fin (N + 1)) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * MvPolynomial.X 0 - 1, ?_⟩
    rw [pow_succ]
    linear_combination hq * MvPolynomial.X (0 : Fin (N + 1))

lemma sub_homogAtX0_mem_span_X0_sub_one {N : ℕ} {D : ℕ} {f : PolyRing ℂ N}
    (hD : f.totalDegree ≤ D) :
    f - homogAtX0 D f ∈ Ideal.span {MvPolynomial.X (0 : Fin (N + 1)) - 1} := by
  have heq : f - homogAtX0 D f =
      ∑ d ∈ Finset.range (D + 1),
        (1 - MvPolynomial.X (0 : Fin (N + 1)) ^ (D - d)) * MvPolynomial.homogeneousComponent d f := by
    conv_lhs => arg 1; rw [← sum_homogeneousComponent_range hD]
    unfold homogAtX0
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [heq]
  apply Submodule.sum_mem
  intro d _
  rcases X0_sub_one_dvd_one_sub_X0_pow (N := N) (D - d) with ⟨q, hq⟩
  rw [hq, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma homogAtX0_mul_X0_sub_one_eq_zero {N : ℕ} {D : ℕ} {b : PolyRing ℂ N}
    (hD : b.totalDegree < D) :
    homogAtX0 D (b * (MvPolynomial.X (0 : Fin (N + 1)) - 1)) = 0 := by
  have hcomp_mulX : ∀ d : ℕ,
      MvPolynomial.homogeneousComponent (d + 1) (b * MvPolynomial.X (0 : Fin (N + 1))) =
        MvPolynomial.homogeneousComponent d b * MvPolynomial.X (0 : Fin (N + 1)) := by
    intro d
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul_X']
    by_cases hd : e.degree = d + 1
    · simp only [hd, ↓reduceIte]
      by_cases h0 : (0 : Fin (N + 1)) ∈ e.support
      · have he0 : 1 ≤ e 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
        rw [MvPolynomial.coeff_mul_X']
        simp only [h0, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent]
        have hdeg_sub : (e - Finsupp.single (0 : Fin (N + 1)) 1).degree = d := by
          have hadd : (e - Finsupp.single (0 : Fin (N + 1)) 1) + Finsupp.single 0 1 = e := by
            ext i
            by_cases hi : i = 0
            · subst hi
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]
              omega
            · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_of_ne hi, Nat.sub_zero, add_zero]
          have h1 := congrArg Finsupp.degree hadd
          rw [map_add, hd, Finsupp.degree_single] at h1
          omega
        simp only [hdeg_sub, ↓reduceIte]
      · rw [MvPolynomial.coeff_mul_X']
        simp only [h0, ↓reduceIte]
    · simp only [hd, ↓reduceIte]
      rw [MvPolynomial.coeff_mul_X']
      by_cases h0 : (0 : Fin (N + 1)) ∈ e.support
      · have he0 : 1 ≤ e 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
        simp only [h0, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent]
        have hdeg_sub : (e - Finsupp.single (0 : Fin (N + 1)) 1).degree ≠ d := by
          intro hsub; apply hd
          have hadd : (e - Finsupp.single (0 : Fin (N + 1)) 1) + Finsupp.single 0 1 = e := by
            ext i
            by_cases hi : i = 0
            · subst hi
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]
              omega
            · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_of_ne hi, Nat.sub_zero, add_zero]
          have h1 := congrArg Finsupp.degree hadd
          rw [map_add, hsub, Finsupp.degree_single] at h1
          exact h1.symm
        simp only [hdeg_sub, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
  have hcomp0 : MvPolynomial.homogeneousComponent 0 (b * MvPolynomial.X (0 : Fin (N + 1))) = 0 := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hwt
    · rw [MvPolynomial.coeff_mul_X']
      split_ifs with h0
      · exfalso
        have he0 : 1 ≤ e 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
        have hsum : ∑ i : Fin (N + 1), e i = 0 := by
          have hdeg0 : e.degree = 0 := by
            simpa [Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum_fintype] using hwt
          rwa [Finsupp.degree_eq_sum] at hdeg0
        have hle : e 0 ≤ ∑ i : Fin (N + 1), e i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      · rfl
    · rfl
  have hsplit : b * (MvPolynomial.X (0 : Fin (N + 1)) - 1) = b * MvPolynomial.X 0 - b := by ring
  rw [hsplit]
  unfold homogAtX0
  simp_rw [map_sub, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ', hcomp0, mul_zero, add_zero, Finset.sum_range_succ]
  have hcompD : MvPolynomial.homogeneousComponent D b = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero D b hD
  rw [hcompD, mul_zero, add_zero]
  have heq_sum :
      ∑ k ∈ Finset.range D,
          MvPolynomial.X (0 : Fin (N + 1)) ^ (D - (k + 1)) *
            MvPolynomial.homogeneousComponent (k + 1) (b * MvPolynomial.X 0) =
        ∑ k ∈ Finset.range D,
          MvPolynomial.X (0 : Fin (N + 1)) ^ (D - k) * MvPolynomial.homogeneousComponent k b := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < D := Finset.mem_range.mp hk
    rw [hcomp_mulX k]
    have hexp : D - k = (D - (k + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [heq_sum, sub_self]

lemma homogAtX0_mul {N : ℕ} {D₁ D₂ : ℕ} {f g : PolyRing ℂ N}
    (hf : f.totalDegree ≤ D₁) (hg : g.totalDegree ≤ D₂) :
    homogAtX0 (D₁ + D₂) (f * g) = homogAtX0 D₁ f * homogAtX0 D₂ g := by
  have hhom : (homogAtX0 D₁ f * homogAtX0 D₂ g).IsHomogeneous (D₁ + D₂) :=
    (homogAtX0_isHomogeneous D₁ f).mul (homogAtX0_isHomogeneous D₂ g)
  have hdiff : f * g - homogAtX0 D₁ f * homogAtX0 D₂ g ∈
      Ideal.span {MvPolynomial.X (0 : Fin (N + 1)) - 1} := by
    have hid : f * g - homogAtX0 D₁ f * homogAtX0 D₂ g =
        (f - homogAtX0 D₁ f) * g + homogAtX0 D₁ f * (g - homogAtX0 D₂ g) := by ring
    rw [hid]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right g _ (sub_homogAtX0_mem_span_X0_sub_one hf))
      (Ideal.mul_mem_left _ _ (sub_homogAtX0_mem_span_X0_sub_one hg))
  rcases Ideal.mem_span_singleton.mp hdiff with ⟨b, hb⟩
  have hfg_eq : f * g = homogAtX0 D₁ f * homogAtX0 D₂ g + b * (MvPolynomial.X 0 - 1) := by
    linear_combination hb
  let D : ℕ := max (D₁ + D₂) (b.totalDegree + 1)
  have hD_ge : D₁ + D₂ ≤ D := le_max_left _ _
  have hb_lt : b.totalDegree < D := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hhom_D : ∀ (u : PolyRing ℂ N), u.IsHomogeneous (D₁ + D₂) →
      homogAtX0 D u = MvPolynomial.X 0 ^ (D - (D₁ + D₂)) * u := by
    intro u hu
    unfold homogAtX0
    rw [Finset.sum_eq_single (D₁ + D₂)]
    · rw [MvPolynomial.homogeneousComponent_of_mem hu]; simp
    · intro d _ hd
      rw [MvPolynomial.homogeneousComponent_of_mem hu]
      simp [hd]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hhom_fg : homogAtX0 D (f * g) = MvPolynomial.X 0 ^ (D - (D₁ + D₂)) * homogAtX0 (D₁ + D₂) (f * g) := by
    have hfg_deg : (f * g).totalDegree ≤ D₁ + D₂ :=
      (MvPolynomial.totalDegree_mul f g).trans (Nat.add_le_add hf hg)
    unfold homogAtX0
    rw [Finset.mul_sum]
    have hsub : Finset.range (D₁ + D₂ + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ D₁ + D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [← mul_assoc, ← pow_add, show D - (D₁ + D₂) + (D₁ + D₂ - d) = D - d by omega]
    · intro d _ hd
      rw [Finset.mem_range] at hd
      rw [MvPolynomial.homogeneousComponent_eq_zero d (f * g) (by omega), mul_zero]
  have hcalc : MvPolynomial.X (0 : Fin (N + 1)) ^ (D - (D₁ + D₂)) * homogAtX0 (D₁ + D₂) (f * g) =
      MvPolynomial.X 0 ^ (D - (D₁ + D₂)) * (homogAtX0 D₁ f * homogAtX0 D₂ g) := by
    rw [← hhom_fg, hfg_eq, homogAtX0_add, hhom_D _ hhom, homogAtX0_mul_X0_sub_one_eq_zero hb_lt, add_zero]
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero (0 : Fin (N + 1)))) hcalc

/-- Exact kernel characterization: `RingHom.ker M.phi.toRingHom = baseModelIdeal M ⊔ ⟨X 0 - 1⟩`. -/
theorem ker_phi_eq_sup {A_c B_c : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR) :
    RingHom.ker M.phi.toRingHom =
      baseModelIdeal M ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} := by
  apply le_antisymm
  · intro f hf
    have hf0 : M.phi f = 0 := hf
    let D := f.totalDegree
    have hF_mem : homogAtX0 D f ∈ baseModelIdeal M := by
      rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥ (homogAtX0_isHomogeneous D f)]
      change M.phi (homogAtX0 D f) = 0
      unfold homogAtX0
      rw [map_sum]
      have hsum : ∑ d ∈ Finset.range (D + 1),
          M.phi (MvPolynomial.X 0 ^ (D - d) * MvPolynomial.homogeneousComponent d f) =
          ∑ d ∈ Finset.range (D + 1), M.phi (MvPolynomial.homogeneousComponent d f) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, map_pow, M.phi_X_zero, one_pow, one_mul]
      rw [hsum, ← map_sum, sum_homogeneousComponent_range le_rfl, hf0]
    have hdiff : f - homogAtX0 D f ∈ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1} :=
      sub_homogAtX0_mem_span_X0_sub_one le_rfl
    have hf_split : f = homogAtX0 D f + (f - homogAtX0 D f) := by ring
    rw [hf_split]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hF_mem) (Ideal.mem_sup_right hdiff)
  · refine sup_le ?_ ?_
    · intro f hf
      change M.phi f = 0
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
      apply Finset.sum_eq_zero
      intro d _
      exact hf d
    · rw [Ideal.span_singleton_le_iff_mem]
      change M.phi (MvPolynomial.X 0 - 1) = 0
      rw [map_sub, M.phi_X_zero, map_one, sub_self]

/-- Base affine ideal `p = Ideal.map M.phi (Ideal.comap xEmbed I_bihom) ⊆ EllipticAffineRing ℂ A_c B_c m`
associated to a bihomogeneous ideal `I_bihom` on the blow-up of `X = \overline{E° × 𝔸^m}`. -/
def baseProjIdeal {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I_bihom : Ideal (BihomRing M.N M_gen)) : Ideal (EllipticAffineRing ℂ A_c B_c m) :=
  Ideal.map M.phi.toRingHom (Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)

/-- **Primality of Base Projection (`baseProjIdeal_isPrime`):**
Whenever `I_base := Ideal.comap xEmbed I_bihom` is a homogeneous prime ideal containing
`baseModelIdeal M` with `X 0 ∉ I_base` and `Function.Surjective M.phi`, the projected affine ideal
`baseProjIdeal M I_bihom` is a **prime ideal** of `EllipticAffineRing ℂ A_c B_c m`. -/
theorem baseProjIdeal_isPrime {A_c B_c : ℂ} {m M_gen : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (I_bihom : Ideal (BihomRing M.N M_gen))
    (hI_base_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N)
      (Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom))
    (hI_base_prime : (Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom).IsPrime)
    (hI_X : baseModelIdeal M ≤ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom)
    (hX0 : MvPolynomial.X (0 : Fin (M.N + 1)) ∉ Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom) :
    (baseProjIdeal M I_bihom).IsPrime := by
  let I_base := Ideal.comap (xEmbed M.N M_gen).toRingHom I_bihom
  let J : Ideal (PolyRing ℂ M.N) := I_base ⊔ Ideal.span {MvPolynomial.X (0 : Fin (M.N + 1)) - 1}
  have hhom_mem : ∀ (D : ℕ) {a : PolyRing ℂ M.N}, a ∈ I_base → homogAtX0 D a ∈ I_base := by
    intro D a ha
    unfold homogAtX0
    apply Submodule.sum_mem
    intro d _
    have hcd : MvPolynomial.homogeneousComponent d a ∈ I_base := by
      have h1 := hI_base_hom (d : ℤ) ha
      simp only [GradedSModule.polyModule, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
      exact h1
    exact Ideal.mul_mem_left _ _ hcd
  have hJ_prime : J.IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : PolyRing ℂ M.N) ∈ J := by rw [htop]; trivial
      rcases Submodule.mem_sup.mp h1 with ⟨a, ha, c, hc, hac⟩
      rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
      let D := b.totalDegree + 1
      have hhom1 := congrArg (homogAtX0 D) hac
      rw [homogAtX0_add, homogAtX0_one, mul_comm (MvPolynomial.X (0 : Fin (M.N + 1)) - 1) b,
        homogAtX0_mul_X0_sub_one_eq_zero (Nat.lt_succ_self _), add_zero] at hhom1
      have hpow : MvPolynomial.X (0 : Fin (M.N + 1)) ^ D ∈ I_base := hhom1 ▸ hhom_mem D ha
      exact hX0 (hI_base_prime.mem_of_pow_mem D hpow)
    · intro f g hfg
      rcases Submodule.mem_sup.mp hfg with ⟨a, ha, c, hc, hac⟩
      rcases Ideal.mem_span_singleton.mp hc with ⟨b, rfl⟩
      let D₁ := f.totalDegree
      let D₂ := g.totalDegree
      let D := max (D₁ + D₂) (b.totalDegree + 1)
      have hD_ge : D₁ + D₂ ≤ D := le_max_left _ _
      have hb_lt : b.totalDegree < D := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hhom_fg : homogAtX0 D (f * g) =
          MvPolynomial.X (0 : Fin (M.N + 1)) ^ (D - (D₁ + D₂)) * (homogAtX0 D₁ f * homogAtX0 D₂ g) := by
        rw [← homogAtX0_mul (le_refl D₁) (le_refl D₂)]
        have hfg_deg : (f * g).totalDegree ≤ D₁ + D₂ :=
          (MvPolynomial.totalDegree_mul f g).trans le_rfl
        unfold homogAtX0
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : D₁ + D₂ + 1 ≤ D + 1))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd_le : d ≤ D₁ + D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          rw [← mul_assoc, ← pow_add, show D - (D₁ + D₂) + (D₁ + D₂ - d) = D - d by omega]
        · intro d _ hd
          rw [Finset.mem_range] at hd
          rw [MvPolynomial.homogeneousComponent_eq_zero d (f * g) (by omega), mul_zero]
      have hhom_eq := congrArg (homogAtX0 D) hac
      rw [homogAtX0_add, mul_comm (MvPolynomial.X (0 : Fin (M.N + 1)) - 1) b,
        homogAtX0_mul_X0_sub_one_eq_zero hb_lt, add_zero, hhom_fg] at hhom_eq
      have hprod_mem : MvPolynomial.X (0 : Fin (M.N + 1)) ^ (D - (D₁ + D₂)) *
          (homogAtX0 D₁ f * homogAtX0 D₂ g) ∈ I_base := hhom_eq ▸ hhom_mem D ha
      have hfg_mem : homogAtX0 D₁ f * homogAtX0 D₂ g ∈ I_base :=
        (hI_base_prime.mem_or_mem hprod_mem).resolve_left
          (fun hx => hX0 (hI_base_prime.mem_of_pow_mem _ hx))
      rcases hI_base_prime.mem_or_mem hfg_mem with hf_mem | hg_mem
      · left
        have hf_split : f = homogAtX0 D₁ f + (f - homogAtX0 D₁ f) := by ring
        rw [hf_split]
        exact Ideal.add_mem J (Ideal.mem_sup_left hf_mem)
          (Ideal.mem_sup_right (sub_homogAtX0_mem_span_X0_sub_one le_rfl))
      · right
        have hg_split : g = homogAtX0 D₂ g + (g - homogAtX0 D₂ g) := by ring
        rw [hg_split]
        exact Ideal.add_mem J (Ideal.mem_sup_left hg_mem)
          (Ideal.mem_sup_right (sub_homogAtX0_mem_span_X0_sub_one le_rfl))
  have hcomap : Ideal.comap M.phi.toRingHom (baseProjIdeal M I_bihom) = J := by
    unfold baseProjIdeal
    rw [Ideal.comap_map_of_surjective M.phi.toRingHom hphi]
    change I_base ⊔ RingHom.ker M.phi.toRingHom = J
    rw [ker_phi_eq_sup M]
    change I_base ⊔ (baseModelIdeal M ⊔ Ideal.span {MvPolynomial.X 0 - 1}) =
      I_base ⊔ Ideal.span {MvPolynomial.X 0 - 1}
    rw [← sup_assoc, sup_eq_left.mpr hI_X]
  constructor
  · intro htop
    apply hJ_prime.ne_top
    rw [← hcomap, htop, Ideal.comap_top]
  · intro x y hxy
    rcases hphi x with ⟨fx, rfl⟩
    rcases hphi y with ⟨fy, rfl⟩
    have hmem : fx * fy ∈ J := by
      rw [← hcomap]; change M.phi (fx * fy) ∈ baseProjIdeal M I_bihom
      rw [map_mul]; exact hxy
    rcases hJ_prime.mem_or_mem hmem with hx | hy
    · left; rw [← hcomap] at hx; exact hx
    · right; rw [← hcomap] at hy; exact hy

/-- **Noether-Normalization Construction of `ConcreteCurveModel` (`exists_concreteCurveModel_of_prime`):**
For any prime ideal `p : Ideal (EllipticAffineRing ℂ A_c B_c m)` (`4 * A_c^3 + 27 * B_c^2 ≠ 0`)
whose quotient coordinate ring has Krull dimension `1`, there exists `Γ : ConcreteCurveModel A_c B_c m`
with `Γ.p = p`. -/
theorem exists_concreteCurveModel_of_prime {A_c B_c : ℂ} {m : ℕ}
    (hΔ : 4 * A_c ^ 3 + 27 * B_c ^ 2 ≠ 0)
    (p : Ideal (EllipticAffineRing ℂ A_c B_c m)) (hp : p.IsPrime)
    (hdim : ringKrullDim (EllipticAffineRing ℂ A_c B_c m ⧸ p) = 1) :
    ∃ Γ : ConcreteCurveModel A_c B_c m, Γ.p = p := by
  let R := EllipticAffineRing ℂ A_c B_c m ⧸ p
  have : p.IsPrime := hp
  have : IsDomain R := Ideal.Quotient.isDomain p
  have : Algebra.FiniteType ℂ R := coordRing_finiteType ℂ A_c B_c m p
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ R
  let : Algebra (MvPolynomial (Fin s) ℂ) R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) R := ⟨hg_int⟩
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    subst hs0
    have hfield_poly : IsField (MvPolynomial (Fin 0) ℂ) :=
      (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).toMulEquiv.isField (Field.toIsField ℂ)
    have hfield_R : IsField R :=
      (Algebra.IsIntegral.isField_iff_isField hg_inj).mp hfield_poly
    have hdim0 : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField hfield_R
    rw [hdim0] at hdim
    exact zero_ne_one hdim
  have hs_le1 : s ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    -- Define `q₁ = ker (X i0 ↦ 0)` and `q₂ = ker (X i0 ↦ 0, X i1 ↦ 0)` in `MvPolynomial (Fin s) ℂ`.
    let ev1 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
      MvPolynomial.aeval (fun i => if i = i0 then 0 else MvPolynomial.X i)
    let ev2 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
      MvPolynomial.aeval (fun i => if i = i0 ∨ i = i1 then 0 else MvPolynomial.X i)
    let q₁ : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker ev1.toRingHom
    let q₂ : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker ev2.toRingHom
    have hq1_prime : q₁.IsPrime := RingHom.ker_isPrime ev1.toRingHom
    have hq2_prime : q₂.IsPrime := RingHom.ker_isPrime ev2.toRingHom
    have hbot_lt_q1 : (⊥ : Ideal (MvPolynomial (Fin s) ℂ)) < q₁ := by
      refine lt_of_le_of_ne bot_le fun h => ?_
      have hX0_mem : MvPolynomial.X i0 ∈ q₁ := by simp [q₁, ev1]
      rw [← h, Ideal.mem_bot] at hX0_mem
      exact MvPolynomial.X_ne_zero i0 hX0_mem
    have hq1_le_q2 : q₁ ≤ q₂ := by
      intro f hf
      change ev2 f = 0
      have hcomp : ev2.comp ev1 = ev2 := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, ev1, ev2, MvPolynomial.aeval_X]
        by_cases h0 : i = i0
        · simp [h0]
        · simp [h0]
      have h1 : ev2 (ev1 f) = ev2 f := AlgHom.congr_fun hcomp f
      rw [← h1, show ev1 f = 0 from hf, map_zero]
    have hq1_lt_q2 : q₁ < q₂ := by
      refine lt_of_le_of_ne hq1_le_q2 fun h => ?_
      have hX1_mem : MvPolynomial.X i1 ∈ q₂ := by simp [q₂, ev2]
      rw [← h] at hX1_mem
      have hX1_0 : ev1 (MvPolynomial.X i1) = 0 := hX1_mem
      simp [ev1, hi01.symm] at hX1_0
    obtain ⟨Q₁, hQ1_prime, hQ1_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R) q₁ (fun x hx => by have h0 : x = 0 := hg_inj (hx.trans (map_zero g).symm); rw [h0]; exact q₁.zero_mem)
    have : Q₁.IsPrime := hQ1_prime
    have hQ1_le : q₁ ≤ q₂ := hq1_le_q2
    obtain ⟨Q₂, hQ1_le_Q2, hQ2_prime, hQ2_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (S := R) q₂ Q₁
        (by rw [hQ1_over]; exact hQ1_le)
    have hbot_lt_Q1 : (⊥ : Ideal R) < Q₁ := by
      refine lt_of_le_of_ne bot_le fun h => ?_
      have hc : (⊥ : Ideal (MvPolynomial (Fin s) ℂ)) = q₁ := by
        rw [← hQ1_over, ← h, Ideal.under_def, Ideal.comap_bot_of_injective _ (show Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) R) from hg_inj)]
      exact hbot_lt_q1.ne hc
    have hQ1_lt_Q2 : Q₁ < Q₂ := by
      refine lt_of_le_of_ne hQ1_le_Q2 fun h => ?_
      have hc : q₁ = q₂ := by rw [← hQ1_over, ← hQ2_over, h]
      exact hq1_lt_q2.ne hc
    let ch : LTSeries (PrimeSpectrum R) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Q₁, hQ1_prime⟩, ⟨Q₂, hQ2_prime⟩]
        step := fun i => by
          fin_cases i
          · exact hbot_lt_Q1
          · exact hQ1_lt_Q2 }
    have hle2 : ((2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
      change ((ch.length : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R)
      exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) ch
    rw [hdim] at hle2
    have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hle2
    omega
  have hs1 : s = 1 := by omega
  subst hs1
  let t : R := g (MvPolynomial.X 0)
  -- Direct isomorphism `Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ` via `aeval`.
  let toMv : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
  let fromMv : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X)
  have hcomp_l : fromMv.comp toMv = AlgHom.id ℂ (Polynomial ℂ) := by
    apply Polynomial.algHom_ext; simp [toMv, fromMv]
  have hcomp_r : toMv.comp fromMv = AlgHom.id ℂ (MvPolynomial (Fin 1) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i; simp [toMv, fromMv]
  have htoMv_inj : Function.Injective toMv :=
    Function.LeftInverse.injective (g := fromMv) (fun x => AlgHom.congr_fun hcomp_l x)
  have hgt_eq : g.comp toMv = Polynomial.aeval t := by
    apply Polynomial.algHom_ext; simp [toMv, t]
  have ht_trans : Transcendental ℂ t := by
    intro ⟨P, hP_ne, hP_eval⟩
    apply hP_ne
    have h0 : g (toMv P) = 0 := by
      have h1 := AlgHom.congr_fun hgt_eq P
      simpa [AlgHom.comp_apply] using h1.trans hP_eval
    exact htoMv_inj (hg_inj (h0.trans (by simp)))
  have ht_int : ∀ u : R, ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧
      Polynomial.eval₂ (Polynomial.aeval t).toRingHom u P = 0 := by
    intro u
    rcases hg_int u with ⟨Q, hQ_monic, hQ_eval⟩
    refine ⟨Q.map fromMv.toRingHom, hQ_monic.map fromMv.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hring : (Polynomial.aeval t).toRingHom.comp fromMv.toRingHom = g.toRingHom := by
      have h1 : (Polynomial.aeval t).comp fromMv = g := by
        rw [← hgt_eq, AlgHom.comp_assoc, hcomp_r, AlgHom.comp_id]
      exact congrArg AlgHom.toRingHom h1
    rw [hring]
    exact hQ_eval
  exact ⟨⟨hΔ, p, hp, t, ht_trans, ht_int⟩, rfl⟩

end BaseProjectionToCurveModel

/-! ### Section 4: Horizontal Curve Bridges & Kleiman Lift for Both Branches -/

section ConcreteHorizontalCurveBridges

/-- **1-Cycle Component-Sum Linearity (`hcurve_horiz_of_component_sum`):**
If `(A_geom · C, E_geom k₀_gen · C)` decomposes as a nonnegative linear combination of
irreducible components `(A_i, E_i)` (horizontal components satisfying `(1 + σ) * E_i ≤ A_i`,
plus vertical/boundary components with `E_i ≤ 0 ≤ A_i`), then
`(1 + σ) * (E_geom k₀_gen · C) ≤ A_geom · C`. -/
theorem hcurve_horiz_of_component_sum {k₀_gen : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (Q : MvPolynomial (Fin 2) ℚ)
    {ι : Type*} (s : Finset ι) (mult A_comp E_comp : ι → ℝ)
    (hmult : ∀ i ∈ s, 0 ≤ mult i)
    (hA_sum : ∑ i ∈ s, mult i * A_comp i ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom))
    (hE_sum : snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      ∑ i ∈ s, mult i * E_comp i)
    (hcomp : ∀ i ∈ s, (1 + σ) * E_comp i ≤ A_comp i) :
    (1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  have h1σ : 0 ≤ 1 + σ := by linarith
  calc (1 + σ) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen))
      ≤ (1 + σ) * ∑ i ∈ s, mult i * E_comp i := mul_le_mul_of_nonneg_left hE_sum h1σ
    _ = ∑ i ∈ s, mult i * ((1 + σ) * E_comp i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ s, mult i * A_comp i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcomp i hi) (hmult i hi)
    _ ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := hA_sum

/-- **Single Horizontal Component Bound — Non-Torsion Branch (`concrete_nonTorsion_component_ineq`):**
Given a `NonCircularParams` tuple `P` (with `σ := nonCircularSigma P`), a concrete irreducible
curve `Γ : ConcreteCurveModel A_c B_c m`, positive scale `c_scale > 0` relating
`c_scale * curveWeightedDegree Γ w₀ w ≤ A_comp` and `E_comp ≤ c_scale * H_sum`, and the
`ConcreteCurveChain` vanishing/Bézout/coordinate-order bounds, proves
`(1 + (nonCircularSigma P : ℝ)) * E_comp ≤ A_comp`. -/
theorem concrete_nonTorsion_component_ineq
    {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} (Γ : ConcreteCurveModel A_c B_c P.m)
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {C_star H_sum c_scale A_comp E_comp : ℝ}
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) C_star)
    (Q_pts : Fin P.K → ProjPlace Γ) (hQ_pts : Function.Injective Q_pts)
    (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c (P.w₀ : ℝ)
        (nonCircular_hw₀_pos P).le w N →ₗ[ℂ]
      (Fin P.K × {a // a ∈ strictWeightedSimplex
        (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
        (Fin.cases P.hv₀_pos (fun i => div_pos (hw i) P.hθ0))
        ((1 + 3 * (nonCircularSigma P : ℝ)) * N)} → ℂ))
    (hvan_order : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (P.m + 1) → ℕ),
        jetCost (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) γ ≤
          ((nonCircularSigma P : ℝ) /
            (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * (nonCircularSigma P : ℝ) -
            (nonCircularSigma P : ℝ) /
              (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N * H_sum ≤
          ∑ lam : Fin P.K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ))
    (hpersist_bezout : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (P.m + 1) → ℕ,
        jetCost (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) γ ≤
          ((nonCircularSigma P : ℝ) /
            (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (P.m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (P.m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons (P.w₀ : ℝ) w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)) b))
    (hcoord_order : 0 < H_sum →
      ∀ (l : Fin P.m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / (P.θ : ℝ)) * H_sum ≤
          ∑ lam : Fin P.K,
            (zeroOrd Γ (Q_pts lam)
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ))
    (hc_scale : 0 < c_scale)
    (hA_ge : c_scale * curveWeightedDegree Γ (P.w₀ : ℝ) w ≤ A_comp)
    (hE_le : E_comp ≤ c_scale * H_sum) :
    (1 + (nonCircularSigma P : ℝ)) * E_comp ≤ A_comp := by
  have hineq : (1 + (nonCircularSigma P : ℝ)) * H_sum ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    unconditional_concrete_curve_inequality P.hm_pos P.hK_ge1 Γ
      (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 P.hθ1 (nonCircularSigma_pos_real P) hw
      (nonCircular_hvol P) (nonCircular_hmargin P) hsep
      Q_pts hQ_pts ev hvan_order hpersist_bezout hcoord_order
  have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
  calc (1 + (nonCircularSigma P : ℝ)) * E_comp
      ≤ (1 + (nonCircularSigma P : ℝ)) * (c_scale * H_sum) := mul_le_mul_of_nonneg_left hE_le h1σ
    _ = c_scale * ((1 + (nonCircularSigma P : ℝ)) * H_sum) := by ring
    _ ≤ c_scale * curveWeightedDegree Γ (P.w₀ : ℝ) w := mul_le_mul_of_nonneg_left hineq hc_scale.le
    _ ≤ A_comp := hA_ge

/-- **Non-Torsion Horizontal Curve Bridge (`concrete_nonTorsion_hcurve_horiz`):**
Discharges the exact `hcurve_horiz` hypothesis of `BivariateCurveNefBridge.bivariate_curve_nef_lift`
for the non-torsion `NonCircularParams` / `ConcreteProjectiveModel.mkCanonical` setup whenever
every horizontal curve `I_bihom` (`A_geom · C > 0`) decomposes into irreducible components
whose non-vertical/non-boundary components project to `ConcreteCurveModel`s satisfying the
concrete vanishing-order, persistent-Bézout, and coordinate-order bounds. -/
theorem concrete_nonTorsion_hcurve_horiz
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    {C_star : ℝ}
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) C_star)
    (hdecomp : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        ∃ (ι : Type) (s : Finset ι) (mult A_comp E_comp : ι → ℝ),
          (∀ i ∈ s, 0 ≤ mult i) ∧
          (∑ i ∈ s, mult i * A_comp i ≤
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) ∧
          (snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
            ∑ i ∈ s, mult i * E_comp i) ∧
          ∀ i ∈ s,
            (E_comp i ≤ 0 ∧ 0 ≤ A_comp i) ∨
            ∃ (Γ : ConcreteCurveModel A_c B_c P.m) (H_sum c_scale : ℝ)
              (Q_pts : Fin P.K → ProjPlace Γ) (_hQ_pts : Function.Injective Q_pts)
              (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N →ₗ[ℂ]
                (Fin P.K × {a // a ∈ strictWeightedSimplex
                  (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)))
                  (Fin.cases P.hv₀_pos (fun j => div_pos (hw j) P.hθ0))
                  ((1 + 3 * (nonCircularSigma P : ℝ)) * N)} → ℂ)),
              0 < c_scale ∧
              c_scale * curveWeightedDegree Γ (P.w₀ : ℝ) w ≤ A_comp i ∧
              E_comp i ≤ c_scale * H_sum ∧
              (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
                ev N F_N = 0 →
                ∀ (γ : Fin (P.m + 1) → ℕ),
                  jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
                    ((nonCircularSigma P : ℝ) /
                      (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
                  frameIter γ F_N.1 ∉ Γ.p →
                  (1 + 3 * (nonCircularSigma P : ℝ) -
                      (nonCircularSigma P : ℝ) /
                        (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N * H_sum ≤
                    ∑ lam : Fin P.K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ)) ∧
              (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
                0 < N → F_N ≠ 0 →
                (∀ γ : Fin (P.m + 1) → ℕ,
                  jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
                    ((nonCircularSigma P : ℝ) /
                      (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
                  frameIter γ F_N.1 ∈ Γ.p) →
                ∀ (r : Fin (P.m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
                  Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
                  Z ≤ Γ.p →
                  derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
                  ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
                    Ideal.span (Set.range g) = Z →
                    Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
                    (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
                      (piv : Fin k → Fin (P.m + 1)),
                      IsDescRREF M_mat piv →
                      Submodule.span Γ.FuncField (Set.range M_mat) =
                        Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
                      ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
                        ∏ a ∈ Finset.univ.image piv, Fin.cons (P.w₀ : ℝ) w a ≤
                          C_star * ∏ b ∈ B_set, Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)) b)) ∧
              (0 < H_sum →
                ∀ (l : Fin P.m),
                  (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
                  ∃ c : ℂ, (w l / (P.θ : ℝ)) * H_sum ≤
                    ∑ lam : Fin P.K,
                      (zeroOrd Γ (Q_pts lam)
                        (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ))) :
    ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (nonCircularSigma P : ℝ)) *
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  intro I_bihom hMem hdim1 Q hQ hA_pos
  rcases hdecomp I_bihom hMem hdim1 Q hQ hA_pos with
    ⟨ι, s, mult, A_comp, E_comp, hmult, hA_sum, hE_sum, hcomp⟩
  refine hcurve_horiz_of_component_sum (nonCircularSigma_pos_real P).le Q s mult A_comp E_comp
    hmult hA_sum hE_sum fun i hi => ?_
  rcases hcomp i hi with ⟨hE0, hA0⟩ |
    ⟨Γ, H_sum, c_scale, Q_pts, hQ_pts, ev, hc_scale, hA_ge, hE_le, hvan, hpers, hcoord⟩
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  · exact concrete_nonTorsion_component_ineq P Γ hw hsep Q_pts hQ_pts ev hvan hpers hcoord
      hc_scale hA_ge hE_le

/-- **Single Horizontal Component Bound — Origin-Period Branch (`concrete_originPeriod_component_ineq`):**
Wires `PeriodInterpolationBridge.single_fiber_curve_bound_period` and `nonCircular_hmargin` /
`nonCircular_hsep_line` for a single horizontal component in the origin-period branch. -/
theorem concrete_originPeriod_component_ineq
    {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {w₁ wₘ w_j d_W H_sum c_scale A_comp E_comp : ℝ}
    (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ) (hw_j : 0 < w_j)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (hd_W_nn : 0 ≤ d_W)
    (hdich : 0 < H_sum →
      ((w_j / (P.θ : ℝ)) * H_sum ≤ w_j * d_W) ∨
      (1 / w₁ ≤ d_W ∧ H_sum ≤ (P.K : ℝ) * (P.θ : ℝ) / wₘ))
    (hc_scale : 0 < c_scale)
    (hA_ge : c_scale * d_W ≤ A_comp)
    (hE_le : E_comp ≤ c_scale * H_sum) :
    (1 + (nonCircularSigma P : ℝ)) * E_comp ≤ A_comp := by
  have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
  have hineq : (1 + (nonCircularSigma P : ℝ)) * H_sum ≤ d_W := by
    by_cases hH : 0 < H_sum
    · exact (single_fiber_curve_bound_period hw₁ hwₘ hw_j P.hθ0
        (nonCircularSigma_pos_real P).le (nonCircular_hmargin P) hH
        (nonCircular_hsep_line P hw₁ hsep2) (hdich hH)).le
    · push Not at hH
      nlinarith
  calc (1 + (nonCircularSigma P : ℝ)) * E_comp
      ≤ (1 + (nonCircularSigma P : ℝ)) * (c_scale * H_sum) := mul_le_mul_of_nonneg_left hE_le h1σ
    _ = c_scale * ((1 + (nonCircularSigma P : ℝ)) * H_sum) := by ring
    _ ≤ c_scale * d_W := mul_le_mul_of_nonneg_left hineq hc_scale.le
    _ ≤ A_comp := hA_ge

/-- **Origin-Period Horizontal Curve Bridge (`concrete_originPeriod_hcurve_horiz`):**
Discharges the exact `hcurve_horiz` hypothesis of `BivariateCurveNefBridge.bivariate_curve_nef_lift`
for the origin-period `NonCircularParams` / `OriginPeriodGridPackage` branch, wiring
`PeriodInterpolationBridge.single_fiber_curve_bound_period` and
`BivariateCurveNefBridge.horizontal_curve_geom_base_nef_period`. -/
theorem concrete_originPeriod_hcurve_horiz
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (hdecomp : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        ∃ (ι : Type) (s : Finset ι) (mult A_comp E_comp : ι → ℝ),
          (∀ i ∈ s, 0 ≤ mult i) ∧
          (∑ i ∈ s, mult i * A_comp i ≤
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) ∧
          (snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
            ∑ i ∈ s, mult i * E_comp i) ∧
          ∀ i ∈ s,
            (E_comp i ≤ 0 ∧ 0 ≤ A_comp i) ∨
            ∃ (w_j d_W H_sum c_scale : ℝ),
              0 < w_j ∧ 0 ≤ d_W ∧ 0 < c_scale ∧
              c_scale * d_W ≤ A_comp i ∧
              E_comp i ≤ c_scale * H_sum ∧
              (0 < H_sum →
                ((w_j / (P.θ : ℝ)) * H_sum ≤ w_j * d_W) ∨
                (1 / w₁ ≤ d_W ∧ H_sum ≤ (P.K : ℝ) * (P.θ : ℝ) / wₘ))) :
    ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (nonCircularSigma P : ℝ)) *
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) := by
  intro I_bihom hMem hdim1 Q hQ hA_pos
  rcases hdecomp I_bihom hMem hdim1 Q hQ hA_pos with
    ⟨ι, s, mult, A_comp, E_comp, hmult, hA_sum, hE_sum, hcomp⟩
  refine hcurve_horiz_of_component_sum (nonCircularSigma_pos_real P).le Q s mult A_comp E_comp
    hmult hA_sum hE_sum fun i hi => ?_
  rcases hcomp i hi with ⟨hE0, hA0⟩ | ⟨w_j, d_W, H_sum, c_scale, hw_j, hd_W, hc_scale, hA_ge, hE_le, hdich⟩
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  · exact concrete_originPeriod_component_ineq P hw₁ hwₘ hw_j hsep2 hd_W hdich hc_scale hA_ge hE_le

/-- **End-to-End Kleiman Lift — Non-Torsion Branch (`concrete_nonTorsion_bivariate_curve_nef_lift`):**
Directly wires `concrete_nonTorsion_hcurve_horiz` into `BivariateCurveNefBridge.bivariate_curve_nef_lift`. -/
theorem concrete_nonTorsion_bivariate_curve_nef_lift
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    {C_star : ℝ}
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) C_star)
    (hdecomp : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        ∃ (ι : Type) (s : Finset ι) (mult A_comp E_comp : ι → ℝ),
          (∀ i ∈ s, 0 ≤ mult i) ∧
          (∑ i ∈ s, mult i * A_comp i ≤
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) ∧
          (snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
            ∑ i ∈ s, mult i * E_comp i) ∧
          ∀ i ∈ s,
            (E_comp i ≤ 0 ∧ 0 ≤ A_comp i) ∨
            ∃ (Γ : ConcreteCurveModel A_c B_c P.m) (H_sum c_scale : ℝ)
              (Q_pts : Fin P.K → ProjPlace Γ) (_hQ_pts : Function.Injective Q_pts)
              (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N →ₗ[ℂ]
                (Fin P.K × {a // a ∈ strictWeightedSimplex
                  (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)))
                  (Fin.cases P.hv₀_pos (fun j => div_pos (hw j) P.hθ0))
                  ((1 + 3 * (nonCircularSigma P : ℝ)) * N)} → ℂ)),
              0 < c_scale ∧
              c_scale * curveWeightedDegree Γ (P.w₀ : ℝ) w ≤ A_comp i ∧
              E_comp i ≤ c_scale * H_sum ∧
              (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
                ev N F_N = 0 →
                ∀ (γ : Fin (P.m + 1) → ℕ),
                  jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
                    ((nonCircularSigma P : ℝ) /
                      (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
                  frameIter γ F_N.1 ∉ Γ.p →
                  (1 + 3 * (nonCircularSigma P : ℝ) -
                      (nonCircularSigma P : ℝ) /
                        (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N * H_sum ≤
                    ∑ lam : Fin P.K, (zeroOrd Γ (Q_pts lam) (Γ.toFuncField (frameIter γ F_N.1)) : ℝ)) ∧
              (∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
                0 < N → F_N ≠ 0 →
                (∀ γ : Fin (P.m + 1) → ℕ,
                  jetCost (Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ))) γ ≤
                    ((nonCircularSigma P : ℝ) /
                      (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
                  frameIter γ F_N.1 ∈ Γ.p) →
                ∀ (r : Fin (P.m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
                  Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
                  Z ≤ Γ.p →
                  derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
                  ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
                    Ideal.span (Set.range g) = Z →
                    Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
                    (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
                      (piv : Fin k → Fin (P.m + 1)),
                      IsDescRREF M_mat piv →
                      Submodule.span Γ.FuncField (Set.range M_mat) =
                        Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
                      ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
                        ∏ a ∈ Finset.univ.image piv, Fin.cons (P.w₀ : ℝ) w a ≤
                          C_star * ∏ b ∈ B_set, Fin.cons (P.v₀ : ℝ) (fun j => w j / (P.θ : ℝ)) b)) ∧
              (0 < H_sum →
                ∀ (l : Fin P.m),
                  (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
                  ∃ c : ℂ, (w l / (P.θ : ℝ)) * H_sum ≤
                    ∑ lam : Fin P.K,
                      (zeroOrd Γ (Q_pts lam)
                        (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ)))
    (hneg_ray_section : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d' : ℕ}, 1 ≤ d' →
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ t : ℚ, 0 < t →
          1 - (1 + nonCircularSigma P) * (k₀_gen : ℚ) + t * (k_seg : ℚ) ≤ 0 →
          0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
            (constArg (d' + 1)
              ((A_geom - (1 + (nonCircularSigma P : ℝ)) • E_geom k₀_gen) +
                (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) →
          ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing M.N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
            1 ≤ m' ∧
            projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom J_bihom) = d' ∧
            ∀ a b : ℤ,
              (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                  MvPolynomial.eval
                    ![(a : ℚ) - (m' : ℚ) * (1 - (1 + nonCircularSigma P) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                      (b : ℚ) - (m' : ℚ) * (-(1 + nonCircularSigma P) - t)] Q) :
    ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom),
          0 ≤ snapperKleimanForm
            (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom))
            (snapperKleimanCoeffs
              (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom)) Q)
            (mixedArg (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom)) r
              (A_geom - (1 + (nonCircularSigma P : ℝ)) • E_geom k₀_gen)
              (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) :=
  bivariate_curve_nef_lift hk_seg (nonCircularSigma_pos P) gens
    (concrete_nonTorsion_hcurve_horiz hk_seg P hw hR M gens hsep hdecomp)
    hneg_ray_section

/-- **End-to-End Kleiman Lift — Origin-Period Branch (`concrete_originPeriod_bivariate_curve_nef_lift`):**
Directly wires `concrete_originPeriod_hcurve_horiz` into `BivariateCurveNefBridge.bivariate_curve_nef_lift`. -/
theorem concrete_originPeriod_bivariate_curve_nef_lift
    {e k_seg k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hk_seg : 1 ≤ k_seg)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ} {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (hdecomp : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        ∃ (ι : Type) (s : Finset ι) (mult A_comp E_comp : ι → ℝ),
          (∀ i ∈ s, 0 ≤ mult i) ∧
          (∑ i ∈ s, mult i * A_comp i ≤
            snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) ∧
          (snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
            ∑ i ∈ s, mult i * E_comp i) ∧
          ∀ i ∈ s,
            (E_comp i ≤ 0 ∧ 0 ≤ A_comp i) ∨
            ∃ (w_j d_W H_sum c_scale : ℝ),
              0 < w_j ∧ 0 ≤ d_W ∧ 0 < c_scale ∧
              c_scale * d_W ≤ A_comp i ∧
              E_comp i ≤ c_scale * H_sum ∧
              (0 < H_sum →
                ((w_j / (P.θ : ℝ)) * H_sum ≤ w_j * d_W) ∨
                (1 / w₁ ≤ d_W ∧ H_sum ≤ (P.K : ℝ) * (P.θ : ℝ) / wₘ)))
    (hneg_ray_section : ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
      {d' : ℕ}, 1 ≤ d' →
      projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ t : ℚ, 0 < t →
          1 - (1 + nonCircularSigma P) * (k₀_gen : ℚ) + t * (k_seg : ℚ) ≤ 0 →
          0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
            (constArg (d' + 1)
              ((A_geom - (1 + (nonCircularSigma P : ℝ)) • E_geom k₀_gen) +
                (t : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) →
          ∃ (m' : ℕ) (J_bihom : Ideal (BihomRing M.N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom),
            1 ≤ m' ∧
            projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom J_bihom) = d' ∧
            ∀ a b : ℤ,
              (bihomEulerChar hk_seg J_bihom hJMem.1 a (-b) : ℚ) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                  MvPolynomial.eval
                    ![(a : ℚ) - (m' : ℚ) * (1 - (1 + nonCircularSigma P) * (k₀_gen : ℚ) + t * (k_seg : ℚ)),
                      (b : ℚ) - (m' : ℚ) * (-(1 + nonCircularSigma P) - t)] Q) :
    ∀ (I_bihom : Ideal (BihomRing M.N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      1 ≤ projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom) →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom),
          0 ≤ snapperKleimanForm
            (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom))
            (snapperKleimanCoeffs
              (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom)) Q)
            (mixedArg (projDim (Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom I_bihom)) r
              (A_geom - (1 + (nonCircularSigma P : ℝ)) • E_geom k₀_gen)
              (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) :=
  bivariate_curve_nef_lift hk_seg (nonCircularSigma_pos P) gens
    (concrete_originPeriod_hcurve_horiz hk_seg P hw hR M gens hw₁ hwₘ hsep2 hdecomp)
    hneg_ray_section

end ConcreteHorizontalCurveBridges

end EllipticLog.ConcreteCurveBridge
