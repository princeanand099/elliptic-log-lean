import EllipticLog.SmoothBezoutSliceClosure
import EllipticLog.SeparatedThresholdUpgrade
import EllipticLog.SectionSpaceEquiv
import EllipticLog.WeierstrassAddition

/-!
# End-to-End Unconditional Main Closure (Theorems 1.1 and 1.2)

This module wires together:
1. The exact Bosma–Lenstra differential identity
   `derivative (bosmaTSeries A B X₁ Y₁ Z₁) = 2 * bosmaYSeries A B X₁ Y₁ Z₁ * derivative (ellSeriesComplex A B)`
   and fixed-`g` polynomial truncation with simultaneous formal-ODE vanishing (`hg_ode`) and
   nonzero linear term (`hg_c1`).
2. Equal-degree homogeneous generator lifting (`exists_equal_deg_homog_gens_ge`) and the
   `(1 + σ / 2)`-scaled projective model wrapper `unscaleProjectiveModel` (bridging strict
   `< H_jet` jets onto non-strict `≤ H` weighted simplices with zero loss, using
   `σ' := (σ / 2) / (1 + σ / 2) > 0` so `(1 + σ') * q_s = 1 + σ`).
3. Unconditional non-torsion and origin-period separated-weight surjectivity closures for both
   `e = 1` (CM) and `e = 2` (general), with `2 ≤ P.m` explicitly witnessed for the origin-period
   branch via `exists_nonCircularParams_m_ge2`.
4. Unconditional proofs of `thm_cm_proved` (Theorem 1.1) and `thm_general_proved` (Theorem 1.2),
   strictly on top of Mathlib (`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section

open scoped BigOperators Classical Matrix
open Polynomial Filter Topology
open EllipticLog
open EllipticLog.FormalGroup
open EllipticLog.BosmaLenstra
open EllipticLog.UniformizationCore
open EllipticLog.WeierstrassAddition
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.WeightedBezout
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.SimplexCount
open EllipticLog.TruncatedEvalMap
open EllipticLog.FormalToUnifEquiv
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveBridge
open EllipticLog.ConcreteEvalAndRowExpansion
open EllipticLog.JetParameterBridge
open EllipticLog.EllipticInterpolation
open EllipticLog.OriginPeriodEval
open EllipticLog.SimplexAsymptotics
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ProjectiveEmbedding
open EllipticLog.EllipticCurveInequality
open EllipticLog.MatrixDetBoundsAssembly
open EllipticLog.ConcreteCurveChain
open EllipticLog.GradedBlowupCohomology
open EllipticLog.Section567Pipeline
open EllipticLog.SectionSpaceEquiv
open EllipticLog.GridDataAssembly
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ConcreteLocalCurveData
open EllipticLog.ConcreteColengthAndOffLine
open EllipticLog.SeparatedThresholdUpgrade
open EllipticLog.AffineFiberOffLineClosure
open EllipticLog.SmoothBezoutSliceClosure

namespace EllipticLog.MainClosure

/-! ## Section 1: Bosma–Lenstra Formal ODE & `g_cent` Construction -/

section BosmaODE

private lemma bosma_ode_poly_identity {R : Type*} [CommRing R] (A B x1 y1 z w : R)
    (hcurve : y1 ^ 2 = x1 ^ 3 + A * x1 + B)
    (hw : w = z ^ 3 + A * z * w ^ 2 + B * w ^ 3) :
    let F0 := BosmaLenstra.F0 A B x1 y1 1 z (-1) w
    let F1 := BosmaLenstra.F1 A B x1 y1 1 z (-1) w
    let F2 := BosmaLenstra.F2 A B x1 y1 1 z (-1) w
    let omD := 1 - 2 * A * z * w - 3 * B * w ^ 2
    let dF0_z := y1 * (-y1 - A * (x1 * w + z) - 3 * B * w) +
      (-x1 + z * y1) * (-A) - (y1 * w - 1) * (A * x1 + 3 * B)
    let dF0_w := (-x1 + z * y1) * (-A * x1 - 3 * B) -
      y1 * (A * x1 * z + 3 * B * (x1 * w + z) - A ^ 2 * w) -
      (y1 * w - 1) * (3 * B * x1 - A ^ 2)
    let dF2_z := (y1 * w - 1) * A + y1 * (3 * x1 * z + A * w) + (-x1 + z * y1) * (3 * x1)
    let dF2_w := y1 * (-y1 + A * (x1 * w + z) + 3 * B * w) +
      (y1 * w - 1) * (A * x1 + 3 * B) + (-x1 + z * y1) * A
    (dF0_z * omD + dF0_w * (3 * z ^ 2 + A * w ^ 2)) * F2 -
      F0 * (dF2_z * omD + dF2_w * (3 * z ^ 2 + A * w ^ 2)) =
      2 * F1 * F2 := by
  dsimp only [BosmaLenstra.F0, BosmaLenstra.F1, BosmaLenstra.F2]
  have hp1 : y1 ^ 2 - (x1 ^ 3 + A * x1 + B) = 0 := sub_eq_zero.mpr hcurve
  have hp2 : z ^ 3 + A * z * w ^ 2 + B * w ^ 3 - w = 0 := sub_eq_zero.mpr hw.symm
  let Q1 : R :=
    6 * A ^ 4 * w ^ 4 * z + 6 * A ^ 3 * B * w ^ 5 + 6 * A ^ 3 * w ^ 4 * x1 ^ 2 * z +
    24 * A ^ 3 * w ^ 3 * x1 * z ^ 2 - 2 * A ^ 3 * w ^ 3 + 12 * A ^ 3 * w ^ 2 * z ^ 3 +
    6 * A ^ 2 * B * w ^ 5 * x1 ^ 2 + 42 * A ^ 2 * B * w ^ 4 * x1 * z +
    24 * A ^ 2 * B * w ^ 3 * z ^ 2 - 6 * A ^ 2 * w ^ 3 * x1 ^ 2 -
    12 * A ^ 2 * w ^ 2 * x1 ^ 2 * z ^ 3 - 15 * A ^ 2 * w ^ 2 * x1 * z +
    24 * A ^ 2 * w * x1 * z ^ 4 + 6 * A ^ 2 * w * z ^ 2 + 6 * A ^ 2 * z ^ 5 +
    18 * A * B ^ 2 * w ^ 5 * x1 + 72 * A * B ^ 2 * w ^ 4 * z -
    72 * A * B * w ^ 3 * x1 ^ 2 * z ^ 2 - 15 * A * B * w ^ 3 * x1 -
    36 * A * B * w ^ 2 * x1 * z ^ 3 - 3 * A * B * w ^ 2 * z + 18 * A * B * w * z ^ 4 -
    3 * A * w ^ 2 * x1 ^ 3 * z + 18 * A * w * x1 ^ 2 * z ^ 2 + 3 * A * w * x1 -
    18 * A * x1 ^ 2 * z ^ 5 - 15 * A * x1 * z ^ 3 + 54 * B ^ 3 * w ^ 5 -
    54 * B ^ 2 * w ^ 4 * x1 ^ 2 * z - 54 * B ^ 2 * w ^ 3 * x1 * z ^ 2 -
    21 * B ^ 2 * w ^ 3 + 54 * B ^ 2 * w ^ 2 * z ^ 3 - 3 * B * w ^ 3 * x1 ^ 3 +
    54 * B * w ^ 2 * x1 ^ 2 * z - 54 * B * w * x1 ^ 2 * z ^ 4 + 3 * B * w -
    54 * B * x1 * z ^ 5 - 21 * B * z ^ 3 + 3 * w * x1 ^ 3 - 3 * x1 ^ 3 * z ^ 3 +
    y1 ^ 2 * (-3 * A * w ^ 2 * z - 3 * B * w ^ 3 + 3 * w - 3 * z ^ 3) +
    y1 * (-A ^ 3 * w ^ 4 - 6 * A ^ 2 * w ^ 2 * z ^ 2 - 6 * A * B * w ^ 3 * z +
      3 * A * z ^ 4 - 9 * B ^ 2 * w ^ 4 + 18 * B * w * z ^ 3 - 3)
  let Q2 : R :=
    6 * A ^ 4 * w ^ 2 * x1 + 6 * A ^ 3 * B * w ^ 2 + 12 * A ^ 3 * w ^ 2 * x1 ^ 3 -
    4 * A ^ 3 * w * y1 + A ^ 3 + 24 * A ^ 2 * B * w ^ 2 * x1 ^ 2 +
    6 * A ^ 2 * w ^ 2 * x1 ^ 5 - 12 * A ^ 2 * w * x1 ^ 2 * y1 + 3 * A ^ 2 * x1 ^ 2 +
    72 * A * B ^ 2 * w ^ 2 * x1 + 18 * A * B * w ^ 2 * x1 ^ 4 -
    18 * A * B * w * x1 * y1 - 9 * A * x1 ^ 4 + 54 * B ^ 3 * w ^ 2 +
    54 * B ^ 2 * w ^ 2 * x1 ^ 3 - 36 * B ^ 2 * w * y1 + 6 * B ^ 2 +
    18 * B * w * x1 ^ 3 * y1 - 24 * B * x1 ^ 3 - 3 * x1 ^ 6 +
    z ^ 2 * (6 * A ^ 3 * x1 + 6 * A ^ 2 * B - 12 * A ^ 2 * x1 ^ 3 - 72 * A * B * x1 ^ 2 -
      18 * A * x1 ^ 5 - 54 * B ^ 2 * x1 - 54 * B * x1 ^ 4) +
    z * (24 * A ^ 3 * w * x1 ^ 2 + 42 * A ^ 2 * B * w * x1 + 24 * A ^ 2 * w * x1 ^ 4 -
      12 * A ^ 2 * x1 * y1 + 18 * A * B ^ 2 * w - 36 * A * B * w * x1 ^ 3 - 6 * A * B * y1 +
      12 * A * x1 ^ 3 * y1 - 54 * B ^ 2 * w * x1 ^ 2 - 54 * B * w * x1 ^ 5 +
      54 * B * x1 ^ 2 * y1)
  linear_combination Q1 * hp1 + Q2 * hp2

private lemma ps_deriv_mul (f g : PowerSeries ℂ) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  simpa [smul_eq_mul] using (PowerSeries.derivative (R := ℂ)).leibniz f g

private lemma wSeriesComplex_eq (A B : ℤ) :
    wSeriesComplex A B = PowerSeries.X ^ 3 +
      PowerSeries.C (A : ℂ) * PowerSeries.X * (wSeriesComplex A B) ^ 2 +
      PowerSeries.C (B : ℂ) * (wSeriesComplex A B) ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (FormalGroup.wSeries_eq A B)
  simpa [wSeriesComplex, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C] using h

private lemma derivative_wSeriesComplex_mul_omegaDenom (A B : ℤ) :
    PowerSeries.derivative (wSeriesComplex A B) *
      (1 - 2 * PowerSeries.C (A : ℂ) * PowerSeries.X * wSeriesComplex A B -
        3 * PowerSeries.C (B : ℂ) * (wSeriesComplex A B) ^ 2) =
      3 * PowerSeries.X ^ 2 + PowerSeries.C (A : ℂ) * (wSeriesComplex A B) ^ 2 := by
  have hd := congrArg PowerSeries.derivative (wSeriesComplex_eq A B)
  simp only [map_add, ps_deriv_mul, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, PowerSeries.derivative_C] at hd
  push_cast at hd
  linear_combination hd

private lemma derivative_ellSeriesComplex (A B : ℤ) :
    PowerSeries.derivative (ellSeriesComplex A B) =
      (FormalGroup.omegaSeries A B).map (Int.castRingHom ℂ) := by
  ext n
  have h := congrArg (fun p : PowerSeries ℚ => ((PowerSeries.coeff n p : ℚ) : ℂ))
    (FormalGroup.derivative_ellSeries A B)
  simpa [ellSeriesComplex, PowerSeries.coeff_derivative, PowerSeries.coeff_map] using h

private lemma omegaDenomComplex_mul_derivative_ellSeriesComplex (A B : ℤ) :
    (1 - 2 * PowerSeries.C (A : ℂ) * PowerSeries.X * wSeriesComplex A B -
      3 * PowerSeries.C (B : ℂ) * (wSeriesComplex A B) ^ 2) *
      PowerSeries.derivative (ellSeriesComplex A B) = 1 := by
  rw [derivative_ellSeriesComplex]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (FormalGroup.omegaDenom_mul_omegaSeries A B)
  rw [map_mul, map_one] at h
  have hd : (FormalGroup.omegaDenom A B).map (Int.castRingHom ℂ) =
      1 - 2 * PowerSeries.C (A : ℂ) * PowerSeries.X * wSeriesComplex A B -
        3 * PowerSeries.C (B : ℂ) * (wSeriesComplex A B) ^ 2 := by
    unfold FormalGroup.omegaDenom wSeriesComplex
    simp [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, PowerSeries.map_C]
  rwa [hd] at h

set_option maxHeartbeats 800000 in
/-- **Exact Bosma–Lenstra Invariant-Differential Identity (`derivative_bosmaTSeries`):**
For any non-2-torsion point `(X₁, Y₁, Z₁)` on `Y² Z = X³ + A X Z² + B Z³` (`Y₁ ≠ 0, Z₁ ≠ 0`),
`d/dz (bosmaTSeries A B X₁ Y₁ Z₁) = 2 * bosmaYSeries A B X₁ Y₁ Z₁ * d/dz (ellSeriesComplex A B)`. -/
theorem derivative_bosmaTSeries (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ)) :
    PowerSeries.derivative (bosmaTSeries A B X₁ Y₁ Z₁) =
      2 * bosmaYSeries A B X₁ Y₁ Z₁ * PowerSeries.derivative (ellSeriesComplex A B) := by
  let x1 : PowerSeries ℂ := PowerSeries.C (X₁ / Z₁)
  let y1 : PowerSeries ℂ := PowerSeries.C (Y₁ / Z₁)
  let cA : PowerSeries ℂ := PowerSeries.C (A : ℂ)
  let cB : PowerSeries ℂ := PowerSeries.C (B : ℂ)
  let z : PowerSeries ℂ := PowerSeries.X
  let w : PowerSeries ℂ := wSeriesComplex A B
  let omD : PowerSeries ℂ := 1 - 2 * cA * z * w - 3 * cB * w ^ 2
  let omS : PowerSeries ℂ := PowerSeries.derivative (ellSeriesComplex A B)
  have hom : omD * omS = 1 := omegaDenomComplex_mul_derivative_ellSeriesComplex A B
  have hdw : PowerSeries.derivative w * omD = 3 * z ^ 2 + cA * w ^ 2 :=
    derivative_wSeriesComplex_mul_omegaDenom A B
  have hF0_hom : F0Formal A B X₁ Y₁ Z₁ =
      PowerSeries.C (Z₁ ^ 2) * BosmaLenstra.F0 cA cB x1 y1 1 z (-1) w := by
    have h := BosmaLenstra.F0_homog cA cB (PowerSeries.C Z₁) 1 x1 y1 1 z (-1) w
    have hx : PowerSeries.C Z₁ * x1 = PowerSeries.C X₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    have hy : PowerSeries.C Z₁ * y1 = PowerSeries.C Y₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    simpa [F0Formal, x1, y1, cA, cB, z, w, hx, hy, map_pow] using h
  have hF1_hom : F1Formal A B X₁ Y₁ Z₁ =
      PowerSeries.C (Z₁ ^ 2) * BosmaLenstra.F1 cA cB x1 y1 1 z (-1) w := by
    have h := BosmaLenstra.F1_homog cA cB (PowerSeries.C Z₁) 1 x1 y1 1 z (-1) w
    have hx : PowerSeries.C Z₁ * x1 = PowerSeries.C X₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    have hy : PowerSeries.C Z₁ * y1 = PowerSeries.C Y₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    simpa [F1Formal, x1, y1, cA, cB, z, w, hx, hy, map_pow] using h
  have hF2_hom : F2Formal A B X₁ Y₁ Z₁ =
      PowerSeries.C (Z₁ ^ 2) * BosmaLenstra.F2 cA cB x1 y1 1 z (-1) w := by
    have h := BosmaLenstra.F2_homog cA cB (PowerSeries.C Z₁) 1 x1 y1 1 z (-1) w
    have hx : PowerSeries.C Z₁ * x1 = PowerSeries.C X₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    have hy : PowerSeries.C Z₁ * y1 = PowerSeries.C Y₁ := by
      rw [← map_mul, mul_div_cancel₀ _ hZ]
    simpa [F2Formal, x1, y1, cA, cB, z, w, hx, hy, map_pow] using h
  let F0 := BosmaLenstra.F0 cA cB x1 y1 1 z (-1) w
  let F1 := BosmaLenstra.F1 cA cB x1 y1 1 z (-1) w
  let F2 := BosmaLenstra.F2 cA cB x1 y1 1 z (-1) w
  have hF0_deriv : PowerSeries.derivative F0 * omD =
      (y1 * (-y1 - cA * (x1 * w + z) - 3 * cB * w) +
        (-x1 + z * y1) * (-cA) - (y1 * w - 1) * (cA * x1 + 3 * cB)) * omD +
      ((-x1 + z * y1) * (-cA * x1 - 3 * cB) -
        y1 * (cA * x1 * z + 3 * cB * (x1 * w + z) - cA ^ 2 * w) -
        (y1 * w - 1) * (3 * cB * x1 - cA ^ 2)) * (3 * z ^ 2 + cA * w ^ 2) := by
    have h1 : PowerSeries.derivative F0 =
        (y1 * (-y1 - cA * (x1 * w + z) - 3 * cB * w) +
          (-x1 + z * y1) * (-cA) - (y1 * w - 1) * (cA * x1 + 3 * cB)) +
        ((-x1 + z * y1) * (-cA * x1 - 3 * cB) -
          y1 * (cA * x1 * z + 3 * cB * (x1 * w + z) - cA ^ 2 * w) -
          (y1 * w - 1) * (3 * cB * x1 - cA ^ 2)) * PowerSeries.derivative w := by
      dsimp only [F0, BosmaLenstra.F0, x1, y1, cA, cB, z]
      have h1d : PowerSeries.derivative (1 : PowerSeries ℂ) = 0 := by
        rw [← map_one PowerSeries.C, PowerSeries.derivative_C]
      have h3d : PowerSeries.derivative (3 : PowerSeries ℂ) = 0 := by
        rw [← map_ofNat PowerSeries.C 3, PowerSeries.derivative_C]
      simp only [map_sub, map_add, map_neg, ps_deriv_mul, h1d, h3d,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, PowerSeries.derivative_C]
      ring
    rw [h1]
    linear_combination
      ((-x1 + z * y1) * (-cA * x1 - 3 * cB) -
        y1 * (cA * x1 * z + 3 * cB * (x1 * w + z) - cA ^ 2 * w) -
        (y1 * w - 1) * (3 * cB * x1 - cA ^ 2)) * hdw
  have hF2_deriv : PowerSeries.derivative F2 * omD =
      ((y1 * w - 1) * cA + y1 * (3 * x1 * z + cA * w) + (-x1 + z * y1) * (3 * x1)) * omD +
      (y1 * (-y1 + cA * (x1 * w + z) + 3 * cB * w) +
        (y1 * w - 1) * (cA * x1 + 3 * cB) + (-x1 + z * y1) * cA) * (3 * z ^ 2 + cA * w ^ 2) := by
    have h1 : PowerSeries.derivative F2 =
        ((y1 * w - 1) * cA + y1 * (3 * x1 * z + cA * w) + (-x1 + z * y1) * (3 * x1)) +
        (y1 * (-y1 + cA * (x1 * w + z) + 3 * cB * w) +
          (y1 * w - 1) * (cA * x1 + 3 * cB) + (-x1 + z * y1) * cA) * PowerSeries.derivative w := by
      dsimp only [F2, BosmaLenstra.F2, x1, y1, cA, cB, z]
      have h1d : PowerSeries.derivative (1 : PowerSeries ℂ) = 0 := by
        rw [← map_one PowerSeries.C, PowerSeries.derivative_C]
      have h3d : PowerSeries.derivative (3 : PowerSeries ℂ) = 0 := by
        rw [← map_ofNat PowerSeries.C 3, PowerSeries.derivative_C]
      simp only [map_sub, map_add, map_neg, ps_deriv_mul, h1d, h3d,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, PowerSeries.derivative_C]
      ring
    rw [h1]
    linear_combination
      (y1 * (-y1 + cA * (x1 * w + z) + 3 * cB * w) +
        (y1 * w - 1) * (cA * x1 + 3 * cB) + (-x1 + z * y1) * cA) * hdw
  have hcurve_ps : y1 ^ 2 = x1 ^ 3 + cA * x1 + cB := by
    dsimp only [x1, y1, cA, cB]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add, hcurve]
  have hpoly := bosma_ode_poly_identity cA cB x1 y1 z w hcurve_ps (wSeriesComplex_eq A B)
  have hwronsk : (PowerSeries.derivative F0 * F2 - F0 * PowerSeries.derivative F2) * omD =
      2 * F1 * F2 := by
    calc (PowerSeries.derivative F0 * F2 - F0 * PowerSeries.derivative F2) * omD
        = (PowerSeries.derivative F0 * omD) * F2 - F0 * (PowerSeries.derivative F2 * omD) := by ring
      _ = 2 * F1 * F2 := by rw [hF0_deriv, hF2_deriv]; exact hpoly
  have hF2_inv : F2Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁ = 1 :=
    F2Formal_mul_F2Inv A B hY hZ
  have hbosmaX : bosmaXSeries A B X₁ Y₁ Z₁ * F2 = F0 := by
    have h1 : bosmaXSeries A B X₁ Y₁ Z₁ * F2Formal A B X₁ Y₁ Z₁ = F0Formal A B X₁ Y₁ Z₁ := by
      unfold bosmaXSeries
      rw [mul_assoc, mul_comm (F2Inv A B X₁ Y₁ Z₁), hF2_inv, mul_one]
    rw [hF0_hom, hF2_hom] at h1
    have hZ2_inv : PowerSeries.C (Z₁ ^ 2)⁻¹ * PowerSeries.C (Z₁ ^ 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hZ), map_one]
    calc bosmaXSeries A B X₁ Y₁ Z₁ * F2
        = (PowerSeries.C (Z₁ ^ 2)⁻¹ * PowerSeries.C (Z₁ ^ 2)) * (bosmaXSeries A B X₁ Y₁ Z₁ * F2) := by
          rw [hZ2_inv, one_mul]
      _ = PowerSeries.C (Z₁ ^ 2)⁻¹ * (bosmaXSeries A B X₁ Y₁ Z₁ * (PowerSeries.C (Z₁ ^ 2) * F2)) := by ring
      _ = PowerSeries.C (Z₁ ^ 2)⁻¹ * (PowerSeries.C (Z₁ ^ 2) * F0) := by rw [h1]
      _ = F0 := by rw [← mul_assoc, hZ2_inv, one_mul]
  have hbosmaY : bosmaYSeries A B X₁ Y₁ Z₁ * F2 = F1 := by
    have h1 : bosmaYSeries A B X₁ Y₁ Z₁ * F2Formal A B X₁ Y₁ Z₁ = F1Formal A B X₁ Y₁ Z₁ := by
      unfold bosmaYSeries
      rw [mul_assoc, mul_comm (F2Inv A B X₁ Y₁ Z₁), hF2_inv, mul_one]
    rw [hF1_hom, hF2_hom] at h1
    have hZ2_inv : PowerSeries.C (Z₁ ^ 2)⁻¹ * PowerSeries.C (Z₁ ^ 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hZ), map_one]
    calc bosmaYSeries A B X₁ Y₁ Z₁ * F2
        = (PowerSeries.C (Z₁ ^ 2)⁻¹ * PowerSeries.C (Z₁ ^ 2)) * (bosmaYSeries A B X₁ Y₁ Z₁ * F2) := by
          rw [hZ2_inv, one_mul]
      _ = PowerSeries.C (Z₁ ^ 2)⁻¹ * (bosmaYSeries A B X₁ Y₁ Z₁ * (PowerSeries.C (Z₁ ^ 2) * F2)) := by ring
      _ = PowerSeries.C (Z₁ ^ 2)⁻¹ * (PowerSeries.C (Z₁ ^ 2) * F1) := by rw [h1]
      _ = F1 := by rw [← mul_assoc, hZ2_inv, one_mul]
  have hdt : PowerSeries.derivative (bosmaTSeries A B X₁ Y₁ Z₁) =
      PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁) := by
    unfold bosmaTSeries
    rw [map_sub, PowerSeries.derivative_C, sub_zero]
  have hdx_mul : PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁) * F2 ^ 2 * omD =
      2 * bosmaYSeries A B X₁ Y₁ Z₁ * F2 ^ 2 := by
    have hd_prod := congrArg PowerSeries.derivative hbosmaX
    rw [ps_deriv_mul] at hd_prod
    calc PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁) * F2 ^ 2 * omD
        = ((F2 * PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁)) * F2) * omD := by ring
      _ = ((PowerSeries.derivative F0 - bosmaXSeries A B X₁ Y₁ Z₁ * PowerSeries.derivative F2) * F2) * omD := by
          rw [← hd_prod]; ring
      _ = (PowerSeries.derivative F0 * F2 - (bosmaXSeries A B X₁ Y₁ Z₁ * F2) * PowerSeries.derivative F2) * omD := by ring
      _ = (PowerSeries.derivative F0 * F2 - F0 * PowerSeries.derivative F2) * omD := by rw [hbosmaX]
      _ = 2 * F1 * F2 := hwronsk
      _ = 2 * (bosmaYSeries A B X₁ Y₁ Z₁ * F2) * F2 := by rw [hbosmaY]
      _ = 2 * bosmaYSeries A B X₁ Y₁ Z₁ * F2 ^ 2 := by ring
  let F2inv_aff : PowerSeries ℂ := PowerSeries.C (Z₁ ^ 2) * F2Inv A B X₁ Y₁ Z₁
  have hF2_aff_inv : F2 * F2inv_aff = 1 := by
    dsimp only [F2inv_aff]
    calc F2 * (PowerSeries.C (Z₁ ^ 2) * F2Inv A B X₁ Y₁ Z₁)
        = (PowerSeries.C (Z₁ ^ 2) * F2) * F2Inv A B X₁ Y₁ Z₁ := by ring
      _ = F2Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁ := by rw [← hF2_hom]
      _ = 1 := hF2_inv
  rw [hdt]
  calc PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁)
      = PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁) * (F2 * F2inv_aff) ^ 2 * (omD * omS) := by
        rw [hF2_aff_inv, one_pow, mul_one, hom, mul_one]
    _ = (PowerSeries.derivative (bosmaXSeries A B X₁ Y₁ Z₁) * F2 ^ 2 * omD) * F2inv_aff ^ 2 * omS := by ring
    _ = (2 * bosmaYSeries A B X₁ Y₁ Z₁ * F2 ^ 2) * F2inv_aff ^ 2 * omS := by rw [hdx_mul]
    _ = 2 * bosmaYSeries A B X₁ Y₁ Z₁ * (F2 * F2inv_aff) ^ 2 * omS := by ring
    _ = 2 * bosmaYSeries A B X₁ Y₁ Z₁ * omS := by rw [hF2_aff_inv, one_pow, mul_one]

private lemma derivative_eval₂_poly_powerSeries (g : Polynomial ℂ) (t : PowerSeries ℂ) :
    PowerSeries.derivative (g.eval₂ PowerSeries.C t) =
      (g.derivative.eval₂ PowerSeries.C t) * PowerSeries.derivative t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.derivative_add, map_add, hp, hq, add_mul]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    cases n with
    | zero => simp
    | succ k =>
      simp only [ps_deriv_mul, PowerSeries.derivative_C, PowerSeries.derivative_pow,
        Nat.cast_add, Nat.cast_one, Polynomial.eval₂_monomial, map_mul, map_add, map_natCast, map_one]
      ring

private lemma coeff_zero_of_mul_unit_lt {f u : PowerSeries ℂ} (hu0 : PowerSeries.constantCoeff u ≠ 0)
    {N : ℕ} (h : ∀ j < N, PowerSeries.coeff j (f * u) = 0) :
    ∀ j < N, PowerSeries.coeff j f = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h0 := h j hj
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b u) j, Finset.sum_range_succ] at h0
    have hrest : ∑ k ∈ Finset.range j, PowerSeries.coeff k f * PowerSeries.coeff (j - k) u = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k < j := Finset.mem_range.mp hk
      rw [ih k hkj (hkj.trans hj), zero_mul]
    rw [hrest, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff] at h0
    exact (mul_eq_zero.mp h0).resolve_right hu0

private lemma ps_coeff_pow_eq_zero_of_lt {t : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 0) :
    ∀ {k n : ℕ}, k < n → PowerSeries.coeff k (t ^ n) = 0 := by
  intro k n
  induction n generalizing k with
  | zero => intro h; omega
  | succ m ihm =>
    intro hlt
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (t ^ m) * PowerSeries.coeff b t) k]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    by_cases ham : a < m
    · rw [ihm ham, zero_mul]
    · have hkm : k - a = 0 := by omega
      rw [hkm, PowerSeries.coeff_zero_eq_constantCoeff, ht0, mul_zero]

private lemma ps_coeff_pow_diag {t : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 0) :
    ∀ n : ℕ, PowerSeries.coeff n (t ^ n) = (PowerSeries.coeff 1 t) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (t ^ k) * PowerSeries.coeff b t) (k + 1)]
    rw [Finset.sum_eq_single k]
    · simp only [Nat.add_sub_cancel_left, ihk, pow_succ]
    · intro a ha hak
      rw [Finset.mem_range] at ha
      by_cases hlt : a < k
      · rw [ps_coeff_pow_eq_zero_of_lt ht0 hlt, zero_mul]
      · have ha_eq : a = k + 1 := by omega
        subst ha_eq
        rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, ht0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma coeff_zero_of_substT_lt {t f : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 0) (ht1 : PowerSeries.coeff 1 t ≠ 0)
    {N : ℕ} (h : ∀ j < N, PowerSeries.coeff j (substT t ht0 f) = 0) :
    ∀ j < N, PowerSeries.coeff j f = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h0 := h j hj
    rw [coeff_substT, Finset.sum_range_succ] at h0
    have hrest : ∑ k ∈ Finset.range j, PowerSeries.coeff k f * PowerSeries.coeff j (t ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k < j := Finset.mem_range.mp hk
      rw [ih k hkj (hkj.trans hj), zero_mul]
    rw [hrest, zero_add] at h0
    have hpow_ne : PowerSeries.coeff j (t ^ j) ≠ 0 := by
      rw [ps_coeff_pow_diag ht0 j]
      exact pow_ne_zero j ht1
    exact (mul_eq_zero.mp h0).resolve_right hpow_ne

/-- **Existence of Fixed-`g` Truncation Polynomial with Formal ODE (`exists_g_poly_with_ode`):** -/
theorem exists_g_poly_with_ode (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ g : Polynomial ℂ,
      g.eval 0 = 0 ∧
      g.coeff 1 ≠ 0 ∧
      (∀ j ≤ N, PowerSeries.coeff j (ellSeriesComplex A B -
        g.eval₂ PowerSeries.C (bosmaTSeries A B X₁ Y₁ Z₁)) = 0) ∧
      (∀ j < N, PowerSeries.coeff j (1 - 2 * yPowerSeries (A : ℂ) (X₁ / Z₁) (Y₁ / Z₁) *
        (g.derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0) := by
  let t := bosmaTSeries A B X₁ Y₁ Z₁
  have ht0 : PowerSeries.constantCoeff t = 0 := constantCoeff_bosmaTSeries A B X₁ hY hZ
  have ht1 : PowerSeries.coeff 1 t ≠ 0 := by
    rw [coeff_one_bosmaTSeries A B hY hZ hcurve]
    exact mul_ne_zero two_ne_zero (div_ne_zero hY hZ)
  have hell0 : PowerSeries.constantCoeff (ellSeriesComplex A B) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [ellSeriesComplex, FormalGroup.coeff_ellSeries_zero]
  obtain ⟨g, hg0, hg_match⟩ := exists_truncPoly_for_series ht0 ht1 hell0 (N + 1)
  have hg_trunc : ∀ j ≤ N, PowerSeries.coeff j (ellSeriesComplex A B - g.eval₂ PowerSeries.C t) = 0 :=
    fun j hj => hg_match j (by omega)
  have hg1 : g.coeff 1 ≠ 0 := by
    have h1 := hg_trunc 1 hN
    rw [map_sub, sub_eq_zero] at h1
    have h_ell1 : PowerSeries.coeff 1 (ellSeriesComplex A B) = 1 := by
      simp [ellSeriesComplex, FormalGroup.coeff_ellSeries_one]
    rw [h_ell1] at h1
    have h_ev1 : PowerSeries.coeff 1 (g.eval₂ PowerSeries.C t) = g.coeff 1 * PowerSeries.coeff 1 t := by
      have hs : g.eval₂ PowerSeries.C t = substT t ht0 (g.eval₂ PowerSeries.C PowerSeries.X) := by
        rw [substT_eval₂_C, substT_X]
      rw [hs, coeff_substT, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 : PowerSeries.coeff 1 (t ^ 0) = 0 := by simp
      have hc1_all : ∀ q : Polynomial ℂ,
          PowerSeries.coeff 1 (q.eval₂ PowerSeries.C PowerSeries.X) = q.coeff 1 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, hp₁, hp₂]
        | monomial n a =>
          simp only [Polynomial.eval₂_monomial, Polynomial.coeff_monomial]
          by_cases hn : n = 1
          · subst hn; simp
          · rw [PowerSeries.coeff_C_mul_X_pow]; simp [Ne.symm hn, hn]
      have hc1 : PowerSeries.coeff 1 (g.eval₂ PowerSeries.C PowerSeries.X) = g.coeff 1 := hc1_all g
      simp [hc0, hc1]
    rw [h_ev1] at h1
    intro h0
    rw [h0, zero_mul] at h1
    exact one_ne_zero h1
  have hderiv_diff : ∀ j < N, PowerSeries.coeff j
      (PowerSeries.derivative (ellSeriesComplex A B) -
        (g.derivative.eval₂ PowerSeries.C t) * PowerSeries.derivative t) = 0 := by
    intro j hj
    rw [← derivative_eval₂_poly_powerSeries, ← map_sub, PowerSeries.coeff_derivative]
    rw [hg_trunc (j + 1) (by omega), zero_mul]
  let h_err : PowerSeries ℂ :=
    1 - 2 * yPowerSeries (A : ℂ) (X₁ / Z₁) (Y₁ / Z₁) * (g.derivative.eval₂ PowerSeries.C PowerSeries.X)
  have hsubst_err : substT t ht0 h_err * PowerSeries.derivative (ellSeriesComplex A B) =
      PowerSeries.derivative (ellSeriesComplex A B) -
        (g.derivative.eval₂ PowerSeries.C t) * PowerSeries.derivative t := by
    dsimp only [h_err]
    rw [map_sub, map_one, map_mul, map_mul, map_ofNat,
      substT_yPowerSeries_eq_bosmaYSeries A B hY hZ hcurve,
      substT_eval₂_C, substT_X, sub_mul, one_mul]
    have hdt := derivative_bosmaTSeries A B hY hZ hcurve
    rw [hdt]
    ring
  have hom_const : PowerSeries.constantCoeff (PowerSeries.derivative (ellSeriesComplex A B)) ≠ 0 := by
    rw [derivative_ellSeriesComplex, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      FormalGroup.constantCoeff_omegaSeries, map_one]
    exact one_ne_zero
  have hsubst_zero : ∀ j < N, PowerSeries.coeff j (substT t ht0 h_err) = 0 := by
    refine coeff_zero_of_mul_unit_lt hom_const fun j hj => ?_
    rw [hsubst_err]
    exact hderiv_diff j hj
  have hode : ∀ j < N, PowerSeries.coeff j h_err = 0 :=
    coeff_zero_of_substT_lt ht0 ht1 hsubst_zero
  exact ⟨g, hg0, hg1, hg_trunc, hode⟩

end BosmaODE

/-! ## Section 2: Generator Degree Lifting & Scaled-Weight Model Wrapper -/

section GeneratorAndModelWrapper

/-- Lift `exists_equal_deg_homog_gens` to any lower bound `k₀_min ≤ k₀_gen`. -/
theorem exists_equal_deg_homog_gens_ge {N : ℕ}
    (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hJ_ne : J ≠ ⊥) (k₀_min : ℕ) :
    ∃ (k₀_gen M_gen : ℕ) (gens : Fin (M_gen + 1) → PolyRing ℂ N),
      1 ≤ k₀_gen ∧ k₀_min ≤ k₀_gen ∧
      (∀ j : Fin (M_gen + 1), (gens j).IsHomogeneous k₀_gen) ∧
      (∀ j : Fin (M_gen + 1), gens j ≠ 0) ∧
      Ideal.span (Set.range gens) = idealTrunc J k₀_gen := by
  obtain ⟨k₀, M₀, gens₀, hk₀_pos, hgens₀_hom, hgens₀_ne, hspan₀⟩ :=
    exists_equal_deg_homog_gens J hJ hJ_ne
  let k₀_gen : ℕ := max k₀ k₀_min
  let d : ℕ := k₀_gen - k₀
  have hcard_pos : 0 < Fintype.card (DegIndex N d × Fin (M₀ + 1)) := by
    let α₀ : DegIndex N d := ⟨Finsupp.single 0 d, by simp [Finsupp.degree_eq_sum]⟩
    exact Fintype.card_pos_iff.mpr ⟨(α₀, 0)⟩
  let M_gen : ℕ := Fintype.card (DegIndex N d × Fin (M₀ + 1)) - 1
  have hcard : Fintype.card (DegIndex N d × Fin (M₀ + 1)) = M_gen + 1 := by omega
  let e : Fin (M_gen + 1) ≃ DegIndex N d × Fin (M₀ + 1) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let gens : Fin (M_gen + 1) → PolyRing ℂ N := fun r =>
    MvPolynomial.monomial (e r).1.1 (1 : ℂ) * gens₀ (e r).2
  have hgens_hom : ∀ r, (gens r).IsHomogeneous k₀_gen := by
    intro r
    have hmon : (MvPolynomial.monomial (e r).1.1 (1 : ℂ) : PolyRing ℂ N).IsHomogeneous d := by
      apply MvPolynomial.isHomogeneous_monomial
      change ((e r).1.1.sum fun _ k => k) = d
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum]
      exact (e r).1.2
    have hmul := hmon.mul (hgens₀_hom (e r).2)
    have hdeg : d + k₀ = k₀_gen := Nat.sub_add_cancel (le_max_left k₀ k₀_min)
    rwa [hdeg] at hmul
  have hgens_ne : ∀ r, gens r ≠ 0 := fun r =>
    mul_ne_zero (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) (hgens₀_ne (e r).2)
  have hspan : Ideal.span (Set.range gens) = idealTrunc J k₀_gen := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      have hgJ : gens₀ (e r).2 ∈ J := by
        have hmem : gens₀ (e r).2 ∈ idealTrunc J k₀ := by
          rw [← hspan₀]; exact Ideal.subset_span ⟨(e r).2, rfl⟩
        exact hmem.1
      refine ⟨Ideal.mul_mem_left J _ hgJ, fun deg hdeg => ?_⟩
      rw [MvPolynomial.homogeneousComponent_of_mem (hgens_hom r)]
      simp [Nat.ne_of_lt hdeg]
    · intro p hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      apply Ideal.sum_mem
      intro deg _
      by_cases hlt : deg < k₀_gen
      · rw [hp.2 deg hlt]; exact Ideal.zero_mem _
      · have hdeg_ge : k₀_gen ≤ deg := by omega
        let q := MvPolynomial.homogeneousComponent deg p
        have hq_hom : q.IsHomogeneous deg := MvPolynomial.homogeneousComponent_isHomogeneous deg p
        have hq_trunc0 : q ∈ idealTrunc J k₀ := by
          have h1 := hJ (deg : ℤ) hp.1
          change (if (0 : ℤ) ≤ (deg : ℤ) then MvPolynomial.homogeneousComponent (deg : ℤ).toNat else 0) p ∈ J at h1
          simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
          refine ⟨h1, fun m hm => ?_⟩
          rw [MvPolynomial.homogeneousComponent_of_mem hq_hom]
          have hne : m ≠ deg := by have := le_max_left k₀ k₀_min; omega
          simp [hne]
        rw [← hspan₀, Ideal.mem_span_range_iff_exists_fun] at hq_trunc0
        obtain ⟨c, hc⟩ := hq_trunc0
        have hq_eq : q = ∑ j : Fin (M₀ + 1),
            MvPolynomial.homogeneousComponent (deg - k₀) (c j) * gens₀ j := by
          have h1 : q = MvPolynomial.homogeneousComponent deg q := by
            rw [MvPolynomial.homogeneousComponent_of_mem hq_hom]; simp
          rw [h1, ← hc, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change MvPolynomial.homogeneousComponent deg (c j * gens₀ j) = _
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (c j), Finset.sum_mul, map_sum]
          rw [Finset.sum_eq_single (deg - k₀)]
          · have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (deg - k₀) (c j)).mul (hgens₀_hom j)
            rw [MvPolynomial.homogeneousComponent_of_mem hhom]
            have hadd : deg - k₀ + k₀ = deg := Nat.sub_add_cancel (le_trans (le_max_left k₀ k₀_min) hdeg_ge)
            simp [hadd]
          · intro i _ hne
            have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i (c j)).mul (hgens₀_hom j)
            rw [MvPolynomial.homogeneousComponent_of_mem hhom]
            have hne' : deg ≠ i + k₀ := by have := le_max_left k₀ k₀_min; omega
            simp [hne']
          · intro hnot
            have hdeg_lt : (c j).totalDegree < deg - k₀ := by
              rw [Finset.mem_range] at hnot; omega
            rw [MvPolynomial.homogeneousComponent_eq_zero (deg - k₀) (c j) hdeg_lt, zero_mul, map_zero]
        change q ∈ Ideal.span (Set.range gens)
        rw [hq_eq]
        apply Ideal.sum_mem
        intro j _
        let r_j := MvPolynomial.homogeneousComponent (deg - k₀) (c j)
        have hr_hom : r_j.IsHomogeneous (deg - k₀) :=
          MvPolynomial.homogeneousComponent_isHomogeneous (deg - k₀) (c j)
        change r_j * gens₀ j ∈ Ideal.span (Set.range gens)
        rw [r_j.as_sum, Finset.sum_mul]
        apply Ideal.sum_mem
        intro s hs
        have hs_deg : s.degree = deg - k₀ := by
          have h1 := hr_hom (MvPolynomial.mem_support_iff.mp hs)
          simpa [Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum_fintype] using h1
        have hd_le : d ≤ s.degree := by rw [hs_deg]; omega
        have hsplit : ∀ (r_deg : ℕ) (e_f : Fin (N + 1) →₀ ℕ), r_deg ≤ e_f.degree →
            ∃ α β : Fin (N + 1) →₀ ℕ, α.degree = r_deg ∧ α + β = e_f := by
          intro r_deg
          induction r_deg with
          | zero => intro e_f _; exact ⟨0, e_f, by simp, zero_add e_f⟩
          | succ r' ih =>
            intro e_f he_f
            have hpos : 0 < ∑ i : Fin (N + 1), e_f i := by rw [← Finsupp.degree_eq_sum]; omega
            obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
            let e' := e_f - Finsupp.single i 1
            have hsp : Finsupp.single i 1 + e' = e_f := by
              ext t; simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
              by_cases ht : t = i
              · subst ht; simp; omega
              · rw [Finsupp.single_eq_of_ne ht]; omega
            have hsd : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = 1 := by
              rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
              · simp
              · intro t _ ht; exact Finsupp.single_eq_of_ne ht
              · intro h; exact absurd (Finset.mem_univ i) h
            have he' : r' ≤ e'.degree := by
              have h1 : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree + e'.degree = e_f.degree := by
                rw [← map_add, hsp]
              omega
            obtain ⟨α', β, hα', hadd⟩ := ih e' he'
            exact ⟨Finsupp.single i 1 + α', β, by rw [map_add, hsd, hα']; omega,
              by rw [add_assoc, hadd, hsp]⟩
        obtain ⟨α, β, hα_deg, hαβ⟩ := hsplit d s hd_le
        have hmon_eq : MvPolynomial.monomial s (r_j.coeff s) * gens₀ j =
            MvPolynomial.monomial β (r_j.coeff s) *
              (MvPolynomial.monomial α (1 : ℂ) * gens₀ j) := by
          rw [← mul_assoc, MvPolynomial.monomial_mul, mul_one, add_comm β α, hαβ]
        rw [hmon_eq]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
        refine ⟨e.symm (⟨α, hα_deg⟩, j), ?_⟩
        simp [gens]
  exact ⟨k₀_gen, M_gen, gens, le_trans hk₀_pos (le_max_left _ _), le_max_right _ _,
    hgens_hom, hgens_ne, hspan⟩

/-- Wrap `M_big` (with scaled weights `q_s * w₀, q_s * w`, `1 ≤ q_s`) as a
`ConcreteProjectiveModel` for the unscaled weights `(w₀, w, R)` with identical `N`, `basisSec`,
`phi`, `concreteCentreIdeal`, and `localMult`. -/
def unscaleProjectiveModel {A_c B_c : ℂ} {m : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {q_s : ℝ} (hq_ge1 : 1 ≤ q_s) {R : ℝ} (hR : 0 < R)
    (M_big : ConcreteProjectiveModel A_c B_c m (q_s * w₀) (mul_pos (by linarith) hw₀)
      (fun i => q_s * w i) (fun i => mul_pos (by linarith) (hw i)) R hR) :
    ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR where
  N := M_big.N
  basisSec := M_big.basisSec
  basisSec_zero := M_big.basisSec_zero
  basisSec_mem := fun j => by
    have hmem := M_big.basisSec_mem j
    intro a ha
    have h1 := hmem a ha
    have hnonneg_p : 0 ≤ (WeierstrassCoordRing.polarWeight ((M_big.basisSec j).coeff a) : ℝ) :=
      Nat.cast_nonneg _
    have hnonneg_a : 0 ≤ ∑ i : Fin m, w i * (a i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    have hsum_eq : ∑ i : Fin m, (q_s * w i) * (a i : ℝ) =
        q_s * ∑ i : Fin m, w i * (a i : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq] at h1
    have htot : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight ((M_big.basisSec j).coeff a) : ℝ) +
        ∑ i : Fin m, w i * (a i : ℝ) := add_nonneg (mul_nonneg hw₀.le hnonneg_p) hnonneg_a
    nlinarith

private lemma curveWeightedDegree_scale_eq {A_c B_c : ℂ} {m : ℕ}
    (Γ : ConcreteCurveModel A_c B_c m) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {q_s : ℝ} (hq : 0 < q_s) :
    curveWeightedDegree Γ (q_s * w₀) (fun i => q_s * w i) =
      curveWeightedDegree Γ w₀ w / q_s := by
  unfold curveWeightedDegree
  have hpt : ∀ v : ProjPlace Γ,
      localPolarWeight Γ (q_s * w₀) (fun i => q_s * w i) v =
        localPolarWeight Γ w₀ w v / q_s := by
    intro v
    unfold localPolarWeight
    have hmax_div : ∀ a b : ℝ, max a b / q_s = max (a / q_s) (b / q_s) := fun a b => by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hq.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hq.le)]
    rw [hmax_div]
    congr 1
    · rw [div_div]; ring_nf
    · have hfold_div : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ),
          s.fold max 0 (fun i => f i / q_s) = s.fold max 0 f / q_s := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, hmax_div]
      rw [← hfold_div]
      refine Finset.fold_congr fun i _ => ?_
      dsimp only
      rw [div_div, mul_comm]
  have hsupp1 := localPolarWeight_support_finite Γ hw₀ hw
  have hsupp2 := localPolarWeight_support_finite Γ (mul_pos hq hw₀) (fun i => mul_pos hq (hw i))
  let U : Finset (ProjPlace Γ) := hsupp1.toFinset ∪ hsupp2.toFinset
  rw [finsum_eq_sum_of_support_subset _ fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp2.mem_toFinset.mpr hv)),
      finsum_eq_sum_of_support_subset _ fun v hv => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp1.mem_toFinset.mpr hv)),
      Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => hpt v

private lemma polarSectionSubmodule_scale_eq {A_c B_c : ℂ} {m : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} {q_s H_jet : ℝ} (hq : 0 < q_s) :
    polarSectionSubmodule A_c B_c (q_s * w₀) (mul_pos hq hw₀).le (fun i => q_s * w i) H_jet =
      polarSectionSubmodule A_c B_c w₀ hw₀.le w (H_jet / q_s) := by
  ext f
  change InPolarSectionSpace (q_s * w₀) (fun i => q_s * w i) H_jet f ↔
    InPolarSectionSpace w₀ w (H_jet / q_s) f
  constructor <;> intro hf a ha
  · have h1 := hf a ha
    have hsum : ∑ i : Fin m, (q_s * w i) * (a i : ℝ) = q_s * ∑ i : Fin m, w i * (a i : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum] at h1
    rw [le_div_iff₀ hq]; linarith
  · have h1 := hf a ha
    rw [le_div_iff₀ hq] at h1
    have hsum : ∑ i : Fin m, (q_s * w i) * (a i : ℝ) = q_s * ∑ i : Fin m, w i * (a i : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; linarith

end GeneratorAndModelWrapper

/-! ## Section 3: Strict-Boundary Fixed-`g` Jet Surjectivity Transfer -/

section StrictBoundaryTransfer

/-- **Strict-Boundary Fixed-`g` `T^{(1)}` Remainder Transfer:** -/
theorem surjective_concreteEvFormal_of_strict_jet_surjective {m K : ℕ}
    {w₀ w₀_pol v₀ θ H H_jet : ℝ}
    (hw₀ : 0 < w₀) (hw₀_pol : 0 < w₀_pol) (hw_le : w₀ ≤ 2 * w₀_pol)
    (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 < H) (hH_lt : H < H_jet)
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
      let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
      Function.Surjective
        (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H =>
          fun l : Fin K =>
            jetTrunc v H_jet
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
  have hv0 : 0 < v 0 := by simp [v, hv₀]
  let I_V := weightedSimplex v hv H
  let idx := ivJetIdx v₀ θ wR I_V
  have hidx_inj : Function.Injective idx := ivJetIdx_injective v₀ θ wR I_V
  have hidx_mono : Monotone (fun j : Fin I_V.card => VWeight v₀ θ wR (idx j)) :=
    ivJetIdx_monotone v₀ θ wR I_V
  have hidx_lt : ∀ j : Fin I_V.card, vWeight v (consFinsupp (idx j).1 (idx j).2) < H_jet := by
    intro j
    have hmem : (ivWeightOrderEquiv v₀ θ wR I_V j).1 ∈ weightedSimplex v hv H :=
      (ivWeightOrderEquiv v₀ θ wR I_V j).2
    have hle : ∑ a : Fin (m + 1), v a * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 a : ℝ) ≤ H :=
      (mem_weightedSimplex hH.le _).mp hmem
    have hEq : vWeight v (consFinsupp (idx j).1 (idx j).2) =
        ∑ a : Fin (m + 1), v a * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 a : ℝ) := by
      rw [vWeight_consFinsupp, Fin.sum_univ_succ]
      rfl
    rw [hEq]
    exact lt_of_le_of_lt hle hH_lt
  let t : Fin K → PowerSeries ℂ := fun l => bosmaTSeries A B (X l) (Y l) (Z l)
  have ht0 : ∀ l, PowerSeries.constantCoeff (t l) = 0 :=
    fun l => constantCoeff_bosmaTSeries A B (X l) (hY l) (hZ l)
  have ht1 : ∀ l, PowerSeries.coeff 1 (t l) ≠ 0 := by
    intro l
    have hcurve : (Y l / Z l) ^ 2 = (X l / Z l) ^ 3 + (A : ℂ) * (X l / Z l) + (B : ℂ) := by
      rw [← hxP l, ← hyP l]; exact (Pt l).onCurve
    rw [coeff_one_bosmaTSeries A B (hY l) (hZ l) hcurve]
    exact mul_ne_zero two_ne_zero (div_ne_zero (hY l) (hZ l))
  have hbij_reparam := piReparamWeightedJetOfSeries_bijective ht0 ht1 v hv0 H_jet
  let restrict : (Fin K → WeightedJetIdx v H_jet → ℂ) → (Fin K × Fin I_V.card → ℂ) :=
    fun y lj => y lj.1 ⟨consFinsupp (idx lj.2).1 (idx lj.2).2, hidx_lt lj.2⟩
  have hrestrict_surj : Function.Surjective restrict := by
    intro z
    let y : Fin K → WeightedJetIdx v H_jet → ℂ := fun l α =>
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
        restrict (piReparamWeightedJetOfSeries t v hv0 H_jet
          (fun l => jetTrunc v H_jet
            (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) := by
    intro s
    funext ⟨l, j⟩
    dsimp only [ev_withG, restrict, piReparamWeightedJetOfSeries, LinearMap.coe_mk, AddHom.coe_mk]
    let k := (idx j).1
    let β := (idx j).2
    have hlt_fib : k < fiberBound v H_jet β :=
      (vWeight_consFinsupp_lt_iff v hv0 H_jet k β).mp (hidx_lt j)
    rw [reparamWeightedJetOfSeries_apply_cons (t l) v hv0 H_jet
      (jetTrunc v H_jet (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))
      β ⟨k, hlt_fib⟩]
    change PowerSeries.coeff k
        ((polarFormalSeriesWithG A B (lam l) (X l) (Y l) (Z l) p q (g l) s.1).coeff
          (Finsupp.equivFunOnFinite.symm β)) =
      ∑ r : Fin (fiberBound v H_jet β),
        PowerSeries.coeff k ((t l) ^ r.val) *
          MvPowerSeries.coeff (consFinsupp r.val β)
            (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1)
    rw [polarFormalSeriesWithG_coeff_eq_reparam A B (lam l) (X l) (Y l) (Z l) (hY l) (hZ l) p q
      (Pt l) (hxP l) (hyP l) (hcP l) (g l) s.1 k β]
    rw [Fin.sum_univ_eq_sum_range (fun r => PowerSeries.coeff k ((t l) ^ r) *
      MvPowerSeries.coeff (consFinsupp r β)
        (formalExpand (Pt l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (fiberBound v H_jet β) :=
      Finset.range_mono (Nat.succ_le_of_lt hlt_fib)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · intro r _ hr_not
      have hkr : k < r := by rw [Finset.mem_range] at hr_not; omega
      rw [ps_coeff_pow_eq_zero_of_lt (ht0 l) hkr, zero_mul]
  have hsurj_withG : Function.Surjective ev_withG := by
    intro z
    obtain ⟨y, hy⟩ := hrestrict_surj z
    obtain ⟨y', hy'⟩ := hbij_reparam.2 y
    obtain ⟨s, hs⟩ := hsurj_jet y'
    dsimp only at hs
    refine ⟨s, ?_⟩
    rw [hev_withG_eq s]
    have hs' : (fun l => jetTrunc v H_jet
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

/-- **Strict-Boundary Origin-Period Fixed-`g` Transfer:** -/
theorem surjective_originEvFormal_of_strict_jet_surjective {m K : ℕ}
    {w₀ w₀_pol v₀ θ H H_jet : ℝ}
    (hw₀ : 0 < w₀) (hw₀_pol : 0 < w₀_pol) (hw_le : w₀ ≤ w₀_pol)
    (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 < H) (hH_lt : H < H_jet)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam : Fin K → ℂ) (x₀ y₀ : ℂ) (hy₀ : y₀ ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (Pt : Fin K → AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : ∀ l, (Pt l).x₀ = x₀)
    (hyP : ∀ l, (Pt l).y₀ = y₀)
    (hcP : ∀ l i, (Pt l).c i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (N_g : Fin m → ℕ) (hN_g : ∀ i : Fin m, wR i / θ < v₀ * ((N_g i + 1 : ℕ) : ℝ))
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j ≤ N_g i,
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C (bosmaTSeries A B x₀ y₀ 1)) = 0)
    (hsurj_jet :
      let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
      Function.Surjective
        (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H =>
          fun l : Fin K =>
            jetTrunc v H_jet
              (formalExpand (Pt l) (by rw [hyP l]; exact hy₀) (g l) s.1))) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
    let I_V := weightedSimplex v hv H
    let idx := ivJetIdx v₀ θ wR I_V
    Function.Surjective
      (originEvFormal (d_H := Nat.floor (H / w₀)) wR hwR H A B lam p q idx) := by
  have hsurj_conc :=
    surjective_concreteEvFormal_of_strict_jet_surjective
      (w₀ := 2 * w₀) (w₀_pol := w₀_pol) (by linarith) hw₀_pol (by linarith)
      hv₀ hθ hH hH_lt wR hwR A B lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1)
      (fun _ => hy₀) (fun _ => one_ne_zero) p q Pt
      (fun l => by simp [hxP l]) (fun l => by simp [hyP l]) hcP
      N_g hN_g g hg_trunc
      (by simpa only [div_one] using hsurj_jet)
  have hd_le : 2 * Nat.floor (H / (2 * w₀)) ≤ Nat.floor (H / w₀) := by
    refine Nat.le_floor ?_
    have hfl : (Nat.floor (H / (2 * w₀)) : ℝ) ≤ H / (2 * w₀) :=
      Nat.floor_le (div_nonneg hH.le (by linarith))
    push_cast
    calc (2 : ℝ) * (Nat.floor (H / (2 * w₀)) : ℝ)
        ≤ 2 * (H / (2 * w₀)) := by linarith
      _ = H / w₀ := by field_simp [hw₀.ne']
  exact surjective_originEvFormal_of_concreteEvFormal_const hv₀ hθ hH.le wR hwR
    A B lam x₀ y₀ hy₀ p q hd_le hsurj_conc

end StrictBoundaryTransfer

/-! ## Section 4: `2 ≤ P.m` Parameter Closure & Unconditional Branch Closures -/

section BranchClosures

private lemma one_le_ceil_log_of_ge2_local {q : ℕ} (hq2 : 2 ≤ q) :
    1 ≤ Nat.ceil (Real.log (q : ℝ)) := by
  have hq : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hpos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- Injectivity of `z ↦ (℘(z), ℘'(z)/2)` modulo `L.lattice` at non-2-torsion points,
proved via the limit `z → z₁` of `weierstrassP_add`. -/
private lemma sub_mem_lattice_of_weierstrass_eq {L : PeriodPair} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∉ L.lattice) (hz₂ : z₂ ∉ L.lattice)
    (hP : L.weierstrassP z₁ = L.weierstrassP z₂)
    (hP' : L.derivWeierstrassP z₁ / 2 = L.derivWeierstrassP z₂ / 2)
    (hP'_ne : L.derivWeierstrassP z₁ / 2 ≠ 0) :
    z₁ - z₂ ∈ L.lattice := by
  have hP'eq : L.derivWeierstrassP z₁ = L.derivWeierstrassP z₂ := by
    have := congrArg (· * 2) hP'
    simpa using this
  have hP'_ne0 : L.derivWeierstrassP z₁ ≠ 0 := fun h => hP'_ne (by rw [h, zero_div])
  by_contra hsub
  have hneg_not : -z₂ ∉ L.lattice := fun h => hz₂ (by simpa using L.lattice.neg_mem h)
  have hadd_not : z₁ + (-z₂) ∉ L.lattice := by simpa [sub_eq_add_neg] using hsub
  by_cases hsum : z₁ + z₂ ∈ L.lattice
  · have hz1_eq : z₁ = -z₂ + (z₁ + z₂) := by ring
    have hodd : L.derivWeierstrassP z₁ = -L.derivWeierstrassP z₂ := by
      rw [hz1_eq, L.derivWeierstrassP_add_coe (-z₂) ⟨z₁ + z₂, hsum⟩, L.derivWeierstrassP_neg]
    rw [hP'eq] at hodd
    apply hP'_ne0
    rw [hP'eq]
    linear_combination hodd / 2
  · have hP_neg : L.weierstrassP (-z₂) = L.weierstrassP z₁ := by
      rw [L.weierstrassP_neg, hP]
    have hP'_neg : L.derivWeierstrassP (-z₂) = -L.derivWeierstrassP z₁ := by
      rw [L.derivWeierstrassP_neg, hP'eq]
    have hdP : HasDerivAt L.weierstrassP (L.derivWeierstrassP z₁) z₁ := by
      have hd : DifferentiableAt ℂ L.weierstrassP z₁ :=
        (L.analyticOnNhd_weierstrassP z₁ hz₁).differentiableAt
      simpa [L.deriv_weierstrassP] using hd.hasDerivAt
    have hslope := hdP.tendsto_slope_zero
    have hneq_ev : ∀ᶠ z in 𝓝[≠] z₁, L.weierstrassP z ≠ L.weierstrassP (-z₂) := by
      have hne0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (L.weierstrassP (z₁ + t) - L.weierstrassP z₁) ≠ 0 :=
        hslope.eventually_ne hP'_ne0
      have hmap : Tendsto (fun z : ℂ => z - z₁) (𝓝[≠] z₁) (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.mpr hz⟩
        have hc : ContinuousAt (fun z : ℂ => z - z₁) z₁ :=
          (continuous_id.sub continuous_const).continuousAt
        have ht : Tendsto (fun z : ℂ => z - z₁) (𝓝 z₁) (𝓝 (z₁ - z₁)) := hc.tendsto
        rw [sub_self] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      filter_upwards [hmap.eventually hne0, self_mem_nhdsWithin] with z hz hzne
      rw [hP_neg]
      intro heq
      apply hz
      have hadd : z₁ + (z - z₁) = z := by ring
      rw [hadd, heq, sub_self, smul_zero]
    have hopen_c : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
    have hz_not_ev : ∀ᶠ z in 𝓝[≠] z₁, z ∉ L.lattice :=
      nhdsWithin_le_nhds (hopen_c.mem_nhds hz₁)
    have hadd_not_ev : ∀ᶠ z in 𝓝[≠] z₁, z + (-z₂) ∉ L.lattice := by
      have hcont : ContinuousAt (fun z : ℂ => z + (-z₂)) z₁ :=
        (continuous_id.add continuous_const).continuousAt
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (hopen_c.mem_nhds hadd_not))
    have hEq_ev : ∀ᶠ z in 𝓝[≠] z₁,
        (L.weierstrassP z - L.weierstrassP (-z₂)) ^ 2 *
          (L.weierstrassP (z + (-z₂)) + L.weierstrassP z + L.weierstrassP (-z₂)) =
        ((L.derivWeierstrassP z - L.derivWeierstrassP (-z₂)) / 2) ^ 2 := by
      filter_upwards [hz_not_ev, hadd_not_ev, hneq_ev] with z hz hza hne
      have hadd := weierstrassP_add L z (-z₂) hz hneg_not hza hne
      have hsub_ne : L.weierstrassP z - L.weierstrassP (-z₂) ≠ 0 := sub_ne_zero.mpr hne
      calc (L.weierstrassP z - L.weierstrassP (-z₂)) ^ 2 *
            (L.weierstrassP (z + (-z₂)) + L.weierstrassP z + L.weierstrassP (-z₂))
          = (L.weierstrassP z - L.weierstrassP (-z₂)) ^ 2 *
            (((L.derivWeierstrassP z - L.derivWeierstrassP (-z₂)) /
              (2 * (L.weierstrassP z - L.weierstrassP (-z₂)))) ^ 2) := by rw [hadd]; ring
        _ = ((L.derivWeierstrassP z - L.derivWeierstrassP (-z₂)) / 2) ^ 2 := by
            field_simp [hsub_ne]
    have hcont_lhs : ContinuousAt (fun z : ℂ =>
        (L.weierstrassP z - L.weierstrassP (-z₂)) ^ 2 *
          (L.weierstrassP (z + (-z₂)) + L.weierstrassP z + L.weierstrassP (-z₂))) z₁ := by
      have h1 : ContinuousAt L.weierstrassP z₁ := (L.analyticOnNhd_weierstrassP z₁ hz₁).continuousAt
      have h2 : ContinuousAt (fun z : ℂ => L.weierstrassP (z + (-z₂))) z₁ := by
        have ha : ContinuousAt L.weierstrassP (z₁ + (-z₂)) :=
          (L.analyticOnNhd_weierstrassP (z₁ + (-z₂)) hadd_not).continuousAt
        have hb : ContinuousAt (fun z : ℂ => z + (-z₂)) z₁ :=
          (continuous_id.add continuous_const).continuousAt
        exact ContinuousAt.comp (f := fun z : ℂ => z + (-z₂)) (g := L.weierstrassP) ha hb
      exact ((h1.sub continuousAt_const).pow 2).mul ((h2.add h1).add continuousAt_const)
    have hcont_rhs : ContinuousAt (fun z : ℂ =>
        ((L.derivWeierstrassP z - L.derivWeierstrassP (-z₂)) / 2) ^ 2) z₁ := by
      have h1 : ContinuousAt L.derivWeierstrassP z₁ := by
        have h := (L.analyticOnNhd_weierstrassP.deriv z₁ hz₁).continuousAt
        simpa [L.deriv_weierstrassP] using h
      exact ((h1.sub continuousAt_const).div_const 2).pow 2
    have hlim_eq :
        (L.weierstrassP z₁ - L.weierstrassP (-z₂)) ^ 2 *
          (L.weierstrassP (z₁ + (-z₂)) + L.weierstrassP z₁ + L.weierstrassP (-z₂)) =
        ((L.derivWeierstrassP z₁ - L.derivWeierstrassP (-z₂)) / 2) ^ 2 :=
      tendsto_nhds_unique
        (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq_ev.mono fun _ h => h.symm))
    rw [hP_neg, hP'_neg, sub_self, zero_pow two_ne_zero, zero_mul] at hlim_eq
    have hsq0 : L.derivWeierstrassP z₁ ^ 2 = 0 := by
      have : ((L.derivWeierstrassP z₁ - -L.derivWeierstrassP z₁) / 2) ^ 2 = L.derivWeierstrassP z₁ ^ 2 := by ring
      rw [← this]; exact hlim_eq.symm
    exact hP'_ne0 (sq_eq_zero_iff.mp hsq0)

/-- `grid.lam` from `concreteGridAt_of_pkg` is injective. -/
private lemma concreteGridAt_of_pkg_lam_inj
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)) :
    Function.Injective (concreteGridAt_of_pkg he pkg hx0 P).lam := by
  unfold concreteGridAt_of_pkg
  intro l₁ l₂ h
  exact Equiv.injective _ (Subtype.ext h)

/-- Helper: `u ≠ 0` follows from `∃ i, p i ≠ 0`, `hq2`, `happrox`, and `1 < ν`. -/
private lemma u_ne_zero_of_approx {m : ℕ} {u ν : ℝ} (hν : 1 < ν)
    {p : Fin m → ℤ} {q : Fin m → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (happrox : ∀ i, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (hp_ne : ∃ i, p i ≠ 0) :
    u ≠ 0 := by
  intro hu0
  obtain ⟨i, hpi⟩ := hp_ne
  have h1 := happrox i
  rw [hu0, zero_sub, abs_neg, abs_div] at h1
  have hqi_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by have := hq2 i; omega : 0 < q i)
  have hqi_ge2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
  have hpi_ge1 : (1 : ℝ) ≤ |(p i : ℝ)| := by
    have : (1 : ℤ) ≤ |p i| := Int.one_le_abs hpi
    exact_mod_cast this
  have hmul : |(p i : ℝ)| ≤ ((q i : ℝ)) ^ (1 - ν) := by
    rw [abs_of_pos hqi_pos, div_le_iff₀ hqi_pos] at h1
    calc |(p i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν) * (q i : ℝ) := h1
      _ = ((q i : ℝ)) ^ (-ν) * ((q i : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ((q i : ℝ)) ^ (-ν + 1) := (Real.rpow_add hqi_pos (-ν) 1).symm
      _ = ((q i : ℝ)) ^ (1 - ν) := by ring_nf
  have hlt1 : ((q i : ℝ)) ^ (1 - ν) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  linarith

/-- Helper: common-multiple `R` divisible by `2 * q_s * w₀`, `q_s * w i`, `v₀`, and `w i / θ`. -/
private lemma exists_scaled_common_multiple {m : ℕ} {w₀ v₀ : ℕ} (hw₀ : 1 ≤ w₀) (hv₀ : 1 ≤ v₀)
    {θ : ℚ} (hθ0 : 0 < (θ : ℝ)) {q_s : ℚ} (hq1 : 1 < (q_s : ℝ))
    (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) :
    ∃ R : ℝ, 0 < R ∧
      3 * ((q_s : ℝ) * (w₀ : ℝ)) ≤ R ∧
      (∀ i : Fin m, (q_s : ℝ) * (w i : ℝ) ≤ R) ∧
      (∃ k : ℕ, 2 * ((q_s : ℝ) * (w₀ : ℝ)) * (k : ℝ) = R) ∧
      (∀ i : Fin m, ∃ k : ℕ, ((q_s : ℝ) * (w i : ℝ)) * (k : ℝ) = R) ∧
      (∃ d₀ : ℕ, 1 ≤ d₀ ∧ (v₀ : ℝ) * (d₀ : ℝ) = R) ∧
      (∀ i : Fin m, ∃ d_i : ℕ, 1 ≤ d_i ∧ ((w i : ℝ) / (θ : ℝ)) * (d_i : ℝ) = R) := by
  have hθ_pos_q : (0 : ℚ) < θ := by exact_mod_cast hθ0
  have hqs_pos_q : (0 : ℚ) < q_s := by exact_mod_cast (lt_trans zero_lt_one hq1)
  have hθ_num_pos : 0 < θ.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hθ_pos_q.ne')
  have hqs_num_pos : 0 < q_s.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hqs_pos_q.ne')
  have hlcm_pos : 0 < Finset.univ.lcm w := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi0⟩
    have := hw i; omega
  let R_nat : ℕ := 6 * w₀ * v₀ * θ.den * q_s.num.natAbs * (Finset.univ.lcm w)
  have hR_nat_pos : 0 < R_nat := by
    have h1 := θ.pos; positivity
  let R : ℝ := (R_nat : ℝ)
  have hR_pos : 0 < R := Nat.cast_pos.mpr hR_nat_pos
  have hθ_eq : (θ : ℝ) = (θ.num.natAbs : ℝ) / (θ.den : ℝ) := by
    have hnum_nn : 0 ≤ θ.num := Rat.num_nonneg.mpr hθ_pos_q.le
    rw [Rat.cast_def]
    congr 1
    have h1 : (θ.num.natAbs : ℤ) = θ.num := Int.natAbs_of_nonneg hnum_nn
    rw [← h1]; simp
  have hqs_eq : (q_s : ℝ) = (q_s.num.natAbs : ℝ) / (q_s.den : ℝ) := by
    have hnum_nn : 0 ≤ q_s.num := Rat.num_nonneg.mpr hqs_pos_q.le
    rw [Rat.cast_def]
    congr 1
    have h1 : (q_s.num.natAbs : ℤ) = q_s.num := Int.natAbs_of_nonneg hnum_nn
    rw [← h1]; simp
  have hθ_den_pos : (0 : ℝ) < (θ.den : ℝ) := Nat.cast_pos.mpr θ.pos
  have hqs_den_pos : (0 : ℝ) < (q_s.den : ℝ) := Nat.cast_pos.mpr q_s.pos
  refine ⟨R, hR_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqs_eq]
    have h1 : (q_s.num.natAbs : ℝ) / (q_s.den : ℝ) ≤ (q_s.num.natAbs : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q_s.pos)
    have h2 : (3 * q_s.num.natAbs * w₀ : ℕ) ≤ R_nat := by
      dsimp only [R_nat]
      have hfac : 1 ≤ v₀ * θ.den * Finset.univ.lcm w := by
        have := θ.pos; exact Nat.mul_pos (Nat.mul_pos (by omega) this) hlcm_pos
      calc 3 * q_s.num.natAbs * w₀
          ≤ 6 * w₀ * q_s.num.natAbs := by nlinarith
        _ = 6 * w₀ * q_s.num.natAbs * 1 := (mul_one _).symm
        _ ≤ 6 * w₀ * q_s.num.natAbs * (v₀ * θ.den * Finset.univ.lcm w) :=
            Nat.mul_le_mul_left _ hfac
        _ = 6 * w₀ * v₀ * θ.den * q_s.num.natAbs * Finset.univ.lcm w := by ring
    have h2R : 3 * (q_s.num.natAbs : ℝ) * (w₀ : ℝ) ≤ R := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      simpa [R] using this
    nlinarith
  · intro i
    rw [hqs_eq]
    have h1 : (q_s.num.natAbs : ℝ) / (q_s.den : ℝ) ≤ (q_s.num.natAbs : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q_s.pos)
    have hdvd : w i ∣ Finset.univ.lcm w := Finset.dvd_lcm (Finset.mem_univ i)
    have hle_lcm : w i ≤ Finset.univ.lcm w := Nat.le_of_dvd hlcm_pos hdvd
    have h2 : (q_s.num.natAbs * w i : ℕ) ≤ R_nat := by
      dsimp only [R_nat]
      have hfac : 1 ≤ 6 * w₀ * v₀ * θ.den := by
        have := θ.pos; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) this
      calc q_s.num.natAbs * w i
          ≤ q_s.num.natAbs * Finset.univ.lcm w := Nat.mul_le_mul_left _ hle_lcm
        _ = 1 * (q_s.num.natAbs * Finset.univ.lcm w) := (one_mul _).symm
        _ ≤ (6 * w₀ * v₀ * θ.den) * (q_s.num.natAbs * Finset.univ.lcm w) :=
            Nat.mul_le_mul_right _ hfac
        _ = 6 * w₀ * v₀ * θ.den * q_s.num.natAbs * Finset.univ.lcm w := by ring
    have h2R : (q_s.num.natAbs : ℝ) * (w i : ℝ) ≤ R := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      simpa [R] using this
    nlinarith
  · refine ⟨3 * v₀ * θ.den * (Finset.univ.lcm w) * q_s.den, ?_⟩
    rw [hqs_eq]
    dsimp only [R, R_nat]
    push_cast
    field_simp [hqs_den_pos.ne']
    ring
  · intro i
    obtain ⟨c, hc⟩ := Finset.dvd_lcm (Finset.mem_univ i) (f := w)
    refine ⟨6 * w₀ * v₀ * θ.den * c * q_s.den, ?_⟩
    rw [hqs_eq]
    dsimp only [R, R_nat]
    rw [hc]
    push_cast
    field_simp [hqs_den_pos.ne']
  · refine ⟨6 * w₀ * θ.den * q_s.num.natAbs * (Finset.univ.lcm w), ?_, ?_⟩
    · have := θ.pos
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) this) hqs_num_pos) hlcm_pos
    · dsimp only [R, R_nat]
      push_cast
      ring
  · intro i
    obtain ⟨c, hc⟩ := Finset.dvd_lcm (Finset.mem_univ i) (f := w)
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc
      omega
    refine ⟨6 * w₀ * v₀ * q_s.num.natAbs * c * θ.num.natAbs, ?_, ?_⟩
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hqs_num_pos) hc_pos) hθ_num_pos
    · rw [hθ_eq]
      dsimp only [R, R_nat]
      rw [hc]
      push_cast
      have hθn_ne : (θ.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hθ_den_pos.ne', hθn_ne]

private lemma one_le_w0_of_params_local {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : 1 ≤ P.w₀ := by
  have h1 : 1 ≤ P.C_w := P.hCw_ge1
  have h2 : 1 ≤ P.K ^ e := Nat.one_le_pow _ _ (by have := P.hK_ge4; omega)
  rw [P.hw₀_eq]
  exact Nat.mul_pos h1 h2

private lemma scalePeriodPair_preserves_mul_local (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) {α : ℂ}
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∀ z ∈ (WeierstrassPeriodScaling.scalePeriodPair L c hc).lattice,
      α * z ∈ (WeierstrassPeriodScaling.scalePeriodPair L c hc).lattice := by
  intro z hz
  rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice] at hz ⊢
  have heq : c⁻¹ * (α * z) = α * (c⁻¹ * z) := by ring
  rw [heq]
  exact hαL (c⁻¹ * z) hz

private lemma step6_contradiction_ineq_local
    {ν θ A η γ κ₀ C_cheb w₁ W_H E_err case2 : ℝ} {m : ℕ}
    (hν : 1 < ν) (hθ0 : 0 < θ) (hγ_def : γ = ν * ((1 - η) * A - θ) - (1 - θ))
    (hγ_pos : 0 < γ) (hκ₀_bound : κ₀ * C_cheb < γ / 10)
    (hcheb_w₁ : (1 + C_cheb) / w₁ < γ / 10)
    (hE_err : E_err < 3 * γ / 10)
    (hcase2 : 2 + γ < case2)
    (hWH_pos : 0 < W_H)
    (hWH_diff : |W_H - (m : ℝ) / ((m : ℝ) + 2) * θ| < γ / (4 * ν)) :
    E_err + max (-ν * ((1 - η) * A - W_H)) (-case2) <
      -(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁ := by
  have hν_pos : 0 < ν := by linarith
  rw [add_max, max_lt_iff]
  constructor
  · have hWH_upper : W_H - (m : ℝ) / ((m : ℝ) + 2) * θ ≤ γ / (4 * ν) :=
      le_of_lt (abs_lt.mp hWH_diff).2
    have hν_err : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ γ / 4 := by
      by_cases hsign : 0 ≤ W_H - (m : ℝ) / ((m : ℝ) + 2) * θ
      · have h1 : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ ν * (γ / (4 * ν)) := by
          calc (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ)
              ≤ ν * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) := by nlinarith
            _ ≤ ν * (γ / (4 * ν)) := mul_le_mul_of_nonneg_left hWH_upper (le_of_lt hν_pos)
        have h2 : ν * (γ / (4 * ν)) = γ / 4 := by field_simp
        linarith
      · push Not at hsign
        have hneg : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ 0 := by nlinarith
        linarith
    have hθ_gap : 0 < (ν - 1) * (θ - (m : ℝ) / ((m : ℝ) + 2) * θ) := by
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hfrac_eq : θ - (m : ℝ) / ((m : ℝ) + 2) * θ = 2 * θ / ((m : ℝ) + 2) := by
        field_simp
        ring
      rw [hfrac_eq]
      exact mul_pos (by linarith) (by positivity)
    have hident :
        (-(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁) -
          (E_err + -ν * ((1 - η) * A - W_H)) =
        γ + (ν - 1) * (θ - (m : ℝ) / ((m : ℝ) + 2) * θ) -
          (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) -
          E_err - κ₀ * C_cheb - (1 + C_cheb) / w₁ := by
      rw [hγ_def]; ring
    linarith
  · linarith

/-- Parameter closure guaranteeing `2 ≤ P.m` explicitly (exact mirror of
`ParameterClosure.parameter_closure` with `m := max 2 (max M₁ M₂)`). -/
private lemma exists_nat_inv_pow_gt_local {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (B : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B < θ ^ (-(m : ℤ)) := by
  have h1 : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθ1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually (Filter.eventually_gt_atTop B))
  refine ⟨M, fun m hm => ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hM m hm

private lemma exists_nat_pow_div_gt_local {r c : ℝ} (hr : 1 < r) (hc : 0 < c) (B : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B < c * r ^ m / ((m : ℝ) + 1) := by
  set δ : ℝ := r - 1
  have hδ : 0 < δ := by linarith
  have hquad : ∀ m : ℕ, (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ m := by
    intro m
    have hr_eq : r = 1 + δ := by dsimp [δ]; ring
    rw [hr_eq]
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
        simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
      have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by rw [pow_succ]; ring
      rw [hstep, Nat.cast_add, Nat.cast_one]
      have hmul : δ * (1 + (k : ℝ) * δ) ≤ δ * (1 + δ) ^ k := mul_le_mul_of_nonneg_left h1 hδ.le
      nlinarith
  let M : ℕ := Nat.ceil (4 * max B 0 / (c * δ ^ 2)) + 3
  refine ⟨M, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have hm_ge : 4 * max B 0 / (c * δ ^ 2) + 2 < (m : ℝ) := by
    have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : 4 * max B 0 / (c * δ ^ 2) ≤ (Nat.ceil (4 * max B 0 / (c * δ ^ 2)) : ℝ) := Nat.le_ceil _
    have hM : (M : ℝ) = (Nat.ceil (4 * max B 0 / (c * δ ^ 2)) : ℝ) + 3 := by simp [M]
    linarith
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
  have hfrac : ((m : ℝ) - 1) / 4 ≤ (m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hstep : c * δ ^ 2 * ((m : ℝ) - 1) / 4 ≤ c * r ^ m / ((m : ℝ) + 1) := by
    have h1 : c * ((m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2) / ((m : ℝ) + 1) ≤ c * r ^ m / ((m : ℝ) + 1) := by
      gcongr; exact hquad m
    have h2 : c * ((m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2) / ((m : ℝ) + 1) =
        c * δ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) := by field_simp
    have h3 : c * δ ^ 2 * (((m : ℝ) - 1) / 4) ≤
        c * δ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith
  have hB : B < c * δ ^ 2 * ((m : ℝ) - 1) / 4 := by
    have h4 : 4 * max B 0 / (c * δ ^ 2) < (m : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ (by positivity : 0 < c * δ ^ 2)] at h4
    have hle : B ≤ max B 0 := le_max_left B 0
    linarith
  linarith

private theorem exists_nonCircularParams_m_ge2
    (e : ℕ) (he : e = 1 ∨ e = 2) {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    {C_cheb C_tot r_E' : ℝ} (hC_cheb : 0 < C_cheb) (_hC_tot : 0 < C_tot) (hr_E' : 0 < r_E')
    (C_ε R_2 : ℕ → ℝ) (_hC_ε : ∀ k, 0 < C_ε k) (_hR_2 : ∀ k, 1 ≤ R_2 k) :
    ∃ P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2, 2 ≤ P.m := by
  obtain ⟨θ, A, η, hθ0, hθ1, hθA, hA1, hη0, hη1, hA_lo, hA_hi, hγ_pos⟩ :=
    step1_simplex_params e hν
  set γ : ℝ := ν * ((1 - η) * (A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) with hγ_def
  have hν_gt1 : 1 < ν := by
    have : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  have hν_pos : 0 < ν := by linarith
  obtain ⟨κ₀, hκ₀_pos, hκ₀_bound⟩ := exists_rat_btwn (div_pos hγ_pos (mul_pos (by norm_num : (0 : ℝ) < 10) hC_cheb))
  have hκ₀_C : (κ₀ : ℝ) * C_cheb < γ / 10 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hC_cheb)).mp hκ₀_bound
    linarith
  let ρ₀ : ℝ := min (1 / 2) (min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ))))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := min_le_left _ _
  have hρ₀_le_rE : ρ₀ ≤ r_E' := le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  have hρ₀_tau : ρ₀ ≤ min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ))) := min_le_right _ _
  let v₀ : ℕ := max 1 (max (Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) + 1) (Nat.ceil (20 * Real.log (1 / ρ₀) / γ) + 1))
  have hv₀_ge1 : 1 ≤ v₀ := le_max_left _ _
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := by exact_mod_cast (by omega : 0 < v₀)
  have hv₀_κ₀ : 1 / (θ : ℝ) < (v₀ : ℝ) * (κ₀ : ℝ) := by
    have h1 : Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) + 1 ≤ v₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hcast : ((Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) : ℝ) + 1) ≤ (v₀ : ℝ) := by exact_mod_cast h1
    have h2 : 1 / ((θ : ℝ) * (κ₀ : ℝ)) < (v₀ : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rw [div_lt_iff₀ (mul_pos hθ0 hκ₀_pos)] at h2
    rw [div_lt_iff₀ hθ0]; linarith
  have hv₀_log : 2 * Real.log (1 / ρ₀) / (v₀ : ℝ) < γ / 10 := by
    have h1 : Nat.ceil (20 * Real.log (1 / ρ₀) / γ) + 1 ≤ v₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hcast : ((Nat.ceil (20 * Real.log (1 / ρ₀) / γ) : ℝ) + 1) ≤ (v₀ : ℝ) := by exact_mod_cast h1
    have h2 : 20 * Real.log (1 / ρ₀) / γ < (v₀ : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rw [div_lt_iff₀ hγ_pos] at h2; rw [div_lt_iff₀ hv₀_pos]; linarith
  let C_w : ℕ := max 1 (Nat.ceil (10 * C_tot / γ) + 1)
  have hCw_ge1 : 1 ≤ C_w := le_max_left _ _
  have hCw_pos : (0 : ℝ) < (C_w : ℝ) := by exact_mod_cast (by omega : 0 < C_w)
  have hCw_bound : C_tot / (C_w : ℝ) < γ / 10 := by
    have h1 : Nat.ceil (10 * C_tot / γ) + 1 ≤ C_w := le_max_right _ _
    have hcast : ((Nat.ceil (10 * C_tot / γ) : ℝ) + 1) ≤ (C_w : ℝ) := by exact_mod_cast h1
    have h2 : 10 * C_tot / γ < (C_w : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rw [div_lt_iff₀ hγ_pos] at h2; rw [div_lt_iff₀ hCw_pos]; linarith
  have hA_pos : 0 < (A : ℝ) := lt_trans hθ0 hθA
  set r : ℝ := (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) / (A : ℝ) with hr_def
  have hr_gt1 : 1 < r := (one_lt_div hA_pos).mpr hA_hi
  set base : ℝ := (v₀ : ℝ) / (2 * (C_w : ℝ)) with hbase_def
  have hbase_pos : 0 < base := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_inv_pow_gt_local hθ0 hθ1 (256 / base)
  set cK : ℝ := (1 / 4) * base ^ ((1 : ℝ) / ((e : ℝ) + 1)) with hcK_def
  have hcK_pos : 0 < cK := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_star : ℝ := (η ^ 2 * Real.log 2 / 4) * (cK / (v₀ : ℝ)) with hc_star_def
  have hc_star_pos : 0 < c_star := by positivity
  obtain ⟨M₂, hM₂⟩ := exists_nat_pow_div_gt_local hr_gt1 hc_star_pos (2 + γ)
  let m : ℕ := max 2 (max M₁ M₂)
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hm_ge1 : 1 ≤ m := by omega
  have hm_M₁ : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_M₂ : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  let L : ℕ := gridL e v₀ C_w θ m
  let K : ℕ := gridK e v₀ C_w θ m
  let w₀ : ℕ := C_w * K ^ e
  have hX_ge256 : 256 ≤ base * (θ : ℝ) ^ (-(m : ℤ)) := by
    have h := hM₁ m hm_M₁; rw [div_lt_iff₀ hbase_pos] at h; linarith
  have hK_bounds : 4 ≤ K ∧ cK * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) ≤ (K : ℝ) := by
    set X : ℝ := base * (θ : ℝ) ^ (-(m : ℤ)) with hX_def
    have hX_pos : 0 < X := by linarith
    have hX_rpow : X ^ ((1 : ℝ) / ((e : ℝ) + 1)) =
        base ^ ((1 : ℝ) / ((e : ℝ) + 1)) * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) := by
      rw [hX_def, Real.mul_rpow (le_of_lt hbase_pos) (by positivity)]
      congr 1
      rw [← Real.rpow_intCast (θ : ℝ) (-(m : ℤ)), ← Real.rpow_mul (le_of_lt hθ0)]
      simp only [Int.cast_neg, Int.cast_natCast]; ring_nf
    rcases he with rfl | rfl
    · have hK_eq : K = L ^ 2 := by simp [K, L, gridK]
      have hL_eq : L = Nat.floor (X ^ ((1 : ℝ) / 4)) := by simp [L, gridL, hX_def, hbase_def]
      have hX14_ge4 : 4 ≤ X ^ ((1 : ℝ) / 4) := by
        have h256 : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
        calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := h256
          _ ≤ X ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hX_ge256 (by norm_num)
      have hL_ge4 : 4 ≤ L := by rw [hL_eq]; exact Nat.le_floor hX14_ge4
      have hK_ge4 : 4 ≤ K := by rw [hK_eq]; nlinarith
      have hL_ge_half : X ^ ((1 : ℝ) / 4) / 2 ≤ (L : ℝ) := by
        have hfl : X ^ ((1 : ℝ) / 4) - 1 < (L : ℝ) := by rw [hL_eq]; exact Nat.sub_one_lt_floor _
        linarith
      have hK_ge : (1 / 4) * X ^ ((1 : ℝ) / 2) ≤ (K : ℝ) := by
        rw [hK_eq, Nat.cast_pow]
        have hsq : (X ^ ((1 : ℝ) / 4) / 2) ^ 2 ≤ (L : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hL_ge_half 2
        have hpow : (X ^ ((1 : ℝ) / 4) / 2) ^ 2 = (1 / 4) * X ^ ((1 : ℝ) / 2) := by
          rw [div_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num; ring
        linarith
      refine ⟨hK_ge4, ?_⟩
      simp only [Nat.cast_one] at hX_rpow hcK_def ⊢
      norm_num at hX_rpow hcK_def ⊢
      rw [hcK_def]; linarith
    · have hK_eq : K = L := by simp [K, L, gridK]
      have hL_eq : L = Nat.floor (X ^ ((1 : ℝ) / 3)) := by simp [L, gridL, hX_def, hbase_def]
      have hX13_ge4 : 4 ≤ X ^ ((1 : ℝ) / 3) := by
        have h64 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
          have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
        calc (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := h64
          _ ≤ X ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hL_ge4 : 4 ≤ L := by rw [hL_eq]; exact Nat.le_floor hX13_ge4
      have hK_ge4 : 4 ≤ K := by rw [hK_eq]; exact hL_ge4
      have hL_ge_half : X ^ ((1 : ℝ) / 3) / 2 ≤ (L : ℝ) := by
        have hfl : X ^ ((1 : ℝ) / 3) - 1 < (L : ℝ) := by rw [hL_eq]; exact Nat.sub_one_lt_floor _
        linarith
      have hK_ge : (1 / 4) * X ^ ((1 : ℝ) / 3) ≤ (K : ℝ) := by
        rw [hK_eq]
        have hXnn : 0 ≤ X ^ ((1 : ℝ) / 3) := by positivity
        linarith
      refine ⟨hK_ge4, ?_⟩
      simp only [Nat.cast_ofNat] at hX_rpow hcK_def ⊢
      norm_num at hX_rpow hcK_def ⊢
      rw [hcK_def]; linarith
  have hcase2_gt : 2 + γ <
      η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
        ((θ : ℝ) / (A : ℝ)) ^ m := by
    have hM2_lt := hM₂ m hm_M₂
    have hr_pow : (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) / (A : ℝ)) ^ m = r ^ m := by
      rw [hr_def, div_pow, div_pow, ← Real.rpow_natCast (θ : ℝ) m,
        ← Real.rpow_natCast ((θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1))) m,
        ← Real.rpow_mul (le_of_lt hθ0)]
      have hmul : (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) ^ (m : ℝ) / (A : ℝ) ^ m) =
          ((θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * (θ : ℝ) ^ (m : ℝ)) / (A : ℝ) ^ m := by ring
      rw [hmul, ← Real.rpow_add hθ0]
      have he1_ne : (e : ℝ) + 1 ≠ 0 := by positivity
      have hexp : -(m : ℝ) / ((e : ℝ) + 1) + (m : ℝ) = (e : ℝ) / ((e : ℝ) + 1) * (m : ℝ) := by
        field_simp; ring
      rw [hexp]
    have hlow : c_star * r ^ m / ((m : ℝ) + 1) ≤
        η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
          ((θ : ℝ) / (A : ℝ)) ^ m := by
      rw [hc_star_def, ← hr_pow]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hrearr : (η ^ 2 * Real.log 2 / 4 * (cK / (v₀ : ℝ)) *
            ((θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) / (A : ℝ)) ^ m)) / ((m : ℝ) + 1) =
          η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) *
            ((cK * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1))) / (v₀ : ℝ)) *
            ((θ : ℝ) / (A : ℝ)) ^ m := by field_simp
      rw [hrearr]; gcongr; exact hK_bounds.2
    linarith
  have hvol : (K : ℝ) * ((w₀ : ℝ) / (v₀ : ℝ)) * (θ : ℝ) ^ m ≤ 1 / 2 := by
    have := grid_volume_le_half he hv₀_ge1 hCw_ge1 hθ0 m
    simpa [K, w₀, gridW0] using this
  set B_log : ℝ := max 0 (Real.log (4 * C_ε K * R_2 K))
  set W_min : ℝ := max 1 (10 * (1 + C_cheb + B_log) / γ + 1)
  have hW_min_ge1 : 1 ≤ W_min := le_max_left _ _
  set δ_W : ℝ := min ((m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)) (γ / (4 * ν))
  have hδ_W_pos : 0 < δ_W := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact lt_min (by positivity) (div_pos hγ_pos (by positivity))
  refine ⟨{
    θ := θ, A := A, η := η, κ₀ := κ₀, ρ₀ := ρ₀, v₀ := v₀, C_w := C_w, m := m, L := L, K := K,
    w₀ := w₀, W_min := W_min, δ_W := δ_W,
    hθ0 := hθ0, hθ1 := hθ1, hθA := hθA, hA1 := hA1, hη0 := hη0, hη1 := hη1, hκ₀ := hκ₀_pos,
    hρ₀_pos := hρ₀_pos, hρ₀_le_half := hρ₀_le_half, hρ₀_le_rE := hρ₀_le_rE, hρ₀_tau := hρ₀_tau,
    hv₀_ge1 := hv₀_ge1, hv₀_κ₀ := hv₀_κ₀, hCw_ge1 := hCw_ge1, hm_ge1 := hm_ge1,
    hK_ge4 := hK_bounds.1, hL_eq := rfl, hK_eq := rfl, hw₀_eq := rfl, hvol := hvol,
    hW_min_ge1 := hW_min_ge1, hδ_W_pos := hδ_W_pos,
    hstep6 := fun w₁ W_H hw₁ hWH => by
      dsimp only
      have hw₁_pos : 0 < w₁ := lt_of_lt_of_le (by norm_num) (le_trans hW_min_ge1 hw₁)
      have hw₁_gt : 10 * (1 + C_cheb + B_log) / γ < w₁ := by
        have h1 : 10 * (1 + C_cheb + B_log) / γ + 1 ≤ W_min := le_max_right _ _; linarith
      have hsum_w₁ : (1 + C_cheb + B_log) / w₁ < γ / 10 := by
        rw [div_lt_iff₀ hγ_pos] at hw₁_gt; rw [div_lt_iff₀ hw₁_pos]; linarith
      have hB_log_nn : 0 ≤ B_log := le_max_left _ _
      have hlog_le_Blog : Real.log (4 * C_ε K * R_2 K) ≤ B_log := le_max_right _ _
      have hcheb_w₁ : (1 + C_cheb) / w₁ < γ / 10 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hw₁_pos.le) hsum_w₁
      have hlog_w₁ : Real.log (4 * C_ε K * R_2 K) / w₁ < γ / 10 :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hw₁_pos.le) hsum_w₁
      have hE_err_lt : C_tot / (C_w : ℝ) + 2 * Real.log (1 / ρ₀) / (v₀ : ℝ) +
          Real.log (4 * C_ε K * R_2 K) / w₁ < 3 * γ / 10 := by linarith
      have hWH_pos : 0 < W_H := by
        have h1 : |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| < (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ) :=
          lt_of_lt_of_le hWH (min_le_left _ _)
        linarith [(abs_lt.mp h1).1]
      have hWH_diff : |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| < γ / (4 * ν) :=
        lt_of_lt_of_le hWH (min_le_right _ _)
      have hneg_eq :
          -η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
            ((θ : ℝ) / (A : ℝ)) ^ m =
          -(η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
            ((θ : ℝ) / (A : ℝ)) ^ m) := by ring
      rw [hneg_eq]
      exact step6_contradiction_ineq_local hν_gt1 hθ0 hγ_def hγ_pos hκ₀_C hcheb_w₁ hE_err_lt
        hcase2_gt hWH_pos hWH_diff
  }, hm_ge2⟩

/-- **Unconditional Non-Torsion Separated-Weight Surjectivity Closure
(`nonTorsion_sep_surj_unconditional`):** -/
theorem nonTorsion_sep_surj_unconditional
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hΔ : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    (hgrid_inj : ∀ {ν : ℝ}
      (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
      let grid := concreteGridAt_of_pkg he pkg hx0 P
      Function.Injective fun l : Fin P.K => (grid.X l / grid.Z l, grid.Y l / grid.Z l))
    (ν : ℝ) (_hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (_happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (_hp_ne : ∃ i : Fin P.m, p i ≠ 0) :
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
    (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
    SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
      (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K) →
    (∀ hm2 : 2 ≤ P.m,
      2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
    (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
    (∀ i : Fin P.m,
      sepOracleThresholds pkg (fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K)
        ν _hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
    ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
      let grid := concreteGridAt_of_pkg he pkg hx0 P
      let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
      let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
      let I_V := weightedSimplex v hv H
      let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
      Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
        grid.lam grid.X grid.Y grid.Z p q idx) := by
  intro w wR _ _ hsep _ _ _ H_min
  let grid := concreteGridAt_of_pkg he pkg hx0 P
  have hw_ge1 : ∀ i : Fin P.m, 1 ≤ w i := fun i => one_le_ceil_log_of_ge2_local (hq2 i)
  have hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
  let σ : ℚ := nonCircularSigma P
  have hσ_pos : 0 < σ := nonCircularSigma_pos P
  let q_s : ℚ := 1 + σ / 2
  have hqs_gt1 : (1 : ℝ) < (q_s : ℝ) := by
    have : (1 : ℚ) < q_s := by dsimp [q_s]; linarith
    exact_mod_cast this
  have hqs_pos : (0 : ℝ) < (q_s : ℝ) := lt_trans zero_lt_one hqs_gt1
  let σ' : ℚ := (σ / 2) / q_s
  have hσ'_pos : 0 < σ' := div_pos (by linarith) (by dsimp [q_s]; linarith)
  have hσ'_mul : (1 + (σ' : ℝ)) * (q_s : ℝ) = 1 + (σ : ℝ) := by
    have hq : (1 + σ') * q_s = 1 + σ := by
      dsimp only [σ', q_s]; field_simp [show (1 + σ / 2 : ℚ) ≠ 0 by linarith]; ring
    exact_mod_cast hq
  obtain ⟨R, hR_pos, hR0_big, hRw_big, hk0_div, hki_div, ⟨d₀_val, hd₀_ge1, hd₀_eq⟩, hd_aff_ex⟩ :=
    exists_scaled_common_multiple (one_le_w0_of_params_local P) P.hv₀_ge1 P.hθ0 hqs_gt1 w hw_ge1
  choose d_aff_val hd_aff_ge1 hd_aff_eq using hd_aff_ex
  let w₀_big : ℝ := (q_s : ℝ) * (P.w₀ : ℝ)
  let w_big : Fin P.m → ℝ := fun i => (q_s : ℝ) * wR i
  have hw₀_big : 0 < w₀_big := mul_pos hqs_pos (nonCircular_hw₀_pos P)
  have hw_big : ∀ i, 0 < w_big i := fun i => mul_pos hqs_pos (hwR_pos i)
  have hcurve_l : ∀ l : Fin P.K,
      (grid.Y l / grid.Z l) ^ 2 = (grid.X l / grid.Z l) ^ 3 + (A : ℂ) * (grid.X l / grid.Z l) + (B : ℂ) := by
    intro l
    rw [grid.hX_eq l, grid.hY_eq l]
    have hsq := L.derivWeierstrassP_sq (grid.z_Q l) (grid.hz_not l)
    rw [hg₂, hg₃] at hsq
    linear_combination hsq / 4
  let Pt : Fin P.K → AffinePoint ℂ (A : ℂ) (B : ℂ) P.m := fun l =>
    { x₀ := grid.X l / grid.Z l
      y₀ := grid.Y l / grid.Z l
      c := fun i => grid.lam l * ((p i : ℂ) / (q i : ℂ))
      onCurve := hcurve_l l }
  have hP_ell_inj : Function.Injective fun l : Fin P.K => ((Pt l).x₀, (Pt l).y₀) := hgrid_inj P
  have hP_inj : Function.Injective Pt := fun l₁ l₂ h => hP_ell_inj (by dsimp only; rw [h])
  have hy₀ : ∀ l : Fin P.K, (Pt l).y₀ ≠ 0 := fun l =>
    div_ne_zero (grid.hYZ l).1 (grid.hYZ l).2
  let N_g : Fin P.m → ℕ := fun i => Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) + 1
  have hN_g : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N_g i + 1 : ℕ) : ℝ) := by
    intro i
    have h1 : wR i / ((P.θ : ℝ) * (P.v₀ : ℝ)) ≤ (Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) : ℝ) < ((N_g i + 1 : ℕ) : ℝ) := by
      dsimp only [N_g]; push_cast; linarith
    have h3 : wR i / ((P.θ : ℝ) * (P.v₀ : ℝ)) < ((N_g i + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
    have h4 := (div_lt_iff₀ (mul_pos P.hθ0 P.hv₀_pos)).mp h3
    rw [div_lt_iff₀ P.hθ0]; linarith
  have hg_ex : ∀ (l : Fin P.K) (i : Fin P.m),
      ∃ g : Polynomial ℂ,
        g.eval 0 = 0 ∧
        g.coeff 1 ≠ 0 ∧
        (∀ j ≤ N_g i, PowerSeries.coeff j (ellSeriesComplex A B -
          g.eval₂ PowerSeries.C (bosmaTSeries A B (grid.X l) (grid.Y l) (grid.Z l))) = 0) ∧
        (∀ j < N_g i, PowerSeries.coeff j (1 - 2 * yPowerSeries (A : ℂ) (Pt l).x₀ (Pt l).y₀ *
          (g.derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0) := fun l i =>
    exists_g_poly_with_ode A B (grid.hYZ l).1 (grid.hYZ l).2 (hcurve_l l) (by dsimp [N_g]; omega)
  choose g_cent hg_cent _hg_c1 hg_trunc hg_ode_raw using hg_ex
  have hg_ode : ∀ l i, ∃ N : ℕ,
      wR i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N + 1 : ℕ) : ℝ) ∧
      ∀ j < N, PowerSeries.coeff j (1 - 2 * yPowerSeries (A : ℂ) (Pt l).x₀ (Pt l).y₀ *
        ((g_cent l i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0 :=
    fun l i => ⟨N_g i, (hN_g i).le, hg_ode_raw l i⟩
  let M_big := ConcreteProjectiveModel.mkCanonical (A : ℂ) (B : ℂ) P.m w₀_big hw₀_big w_big hw_big R hR_pos
  have hphi_big : Function.Surjective M_big.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective (A : ℂ) (B : ℂ) P.m w₀_big hw₀_big w_big hw_big R hR_pos hR0_big hRw_big
  let d₀ : Fin P.K → ℕ := fun _ => d₀_val
  let d_aff : Fin P.K → Fin P.m → ℕ := fun _ => d_aff_val
  let J₁ := concreteCentreIdeal M_big Pt d₀ d_aff g_cent 1
  have hJ₁_gr : IsGradedSubmodule (GradedSModule.polyModule ℂ M_big.N) J₁ :=
    concreteCentreIdeal_isGradedSubmodule M_big Pt d₀ d_aff g_cent 1
  have hJ₁_ne : J₁ ≠ ⊥ := by
    let prod_x : R_EA (A : ℂ) (B : ℂ) P.m :=
      ∏ l : Fin P.K, (MvPolynomial.C (WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
        WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) (Pt l).x₀)) ^ (d₀ l)
    have hprod_ne : prod_x ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ ?_
      intro h0
      have h0' := MvPolynomial.C_eq_zero.mp h0
      have hc := congrArg (fun f : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) => f.p.natDegree) h0'
      have hdeg1 : ((WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
          WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) (Pt l).x₀).p).natDegree = 1 := by
        change (Polynomial.X - Polynomial.C (Pt l).x₀).natDegree = 1
        exact Polynomial.natDegree_X_sub_C _
      have hdeg0 : ((0 : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ)).p).natDegree = 0 := by simp
      rw [hdeg1, hdeg0] at hc; omega
    obtain ⟨f_lift, hf_lift⟩ := hphi_big prod_x
    intro hbot
    let D := f_lift.totalDegree
    let f_hom : PolyRing ℂ M_big.N :=
      ∑ d ∈ Finset.range (D + 1),
        (MvPolynomial.X 0 : PolyRing ℂ M_big.N) ^ (D - d) * MvPolynomial.homogeneousComponent d f_lift
    have hf_hom_deg : f_hom.IsHomogeneous D := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
      have h1 : ((MvPolynomial.X 0 : PolyRing ℂ M_big.N) ^ (D - d)).IsHomogeneous (D - d) := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M_big.N + 1))).pow (D - d)
      have h2 := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous d f_lift)
      have hadd : D - d + d = D := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
      rwa [hadd] at h2
    have hf_hom_phi : M_big.phi f_hom = prod_x := by
      rw [← hf_lift]
      dsimp only [f_hom]
      rw [map_sum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f_lift, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_pow, M_big.phi_X_zero, one_pow, one_mul]
    have hf_hom_mem : f_hom ∈ J₁ := by
      change f_hom ∈ homogeneousPreimageIdeal M_big.phi _
      rw [mem_homogeneousPreimageIdeal_of_isHomogeneous M_big.phi _ hf_hom_deg,
        hf_hom_phi, Submodule.mem_iInf]
      intro l
      rw [pow_one]
      have hfac : prod_x = (∏ l' ∈ Finset.univ.erase l,
          (MvPolynomial.C (WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
            WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) (Pt l').x₀)) ^ (d₀ l')) *
          (MvPolynomial.C (WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
            WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) (Pt l).x₀)) ^ (d₀ l) := by
        dsimp only [prod_x]; rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl rfl)))
    rw [hbot, Ideal.mem_bot] at hf_hom_mem
    exact hprod_ne (by rw [← hf_hom_phi, hf_hom_mem, map_zero])
  let k₀_min : ℕ := ∑ l : Fin P.K, (2 * d₀ l + (∑ i : Fin P.m, d_aff l i) + 1)
  obtain ⟨k₀_gen, M_gen, gens, hk₀_pos, hk₀_ge, hgens_hom, _, hspan⟩ :=
    exists_equal_deg_homog_gens_ge J₁ hJ₁_gr hJ₁_ne k₀_min
  let M_orig := unscaleProjectiveModel (nonCircular_hw₀_pos P) hwR_pos hqs_gt1.le hR_pos M_big
  have hlocal : ∀ Γ : ConcreteCurveModel (A : ℂ) (B : ℂ) P.m,
      (1 + (σ' : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) ≤
        curveWeightedDegree Γ w₀_big w_big := by
    intro Γ
    have h1 := nonTorsion_local_curve_ineq_unconditional P hwR_pos hR_pos M_orig hphi_big
      Pt hP_ell_inj hy₀ d₀ (fun _ => hd₀_ge1) (fun _ => hd₀_eq.le) d_aff (fun _ => hd_aff_ge1)
      (fun _ i => (hd_aff_eq i).le) g_cent hg_cent hg_ode gens hspan hsep Γ
    rw [curveWeightedDegree_scale_eq Γ (nonCircular_hw₀_pos P) hwR_pos hqs_pos, le_div_iff₀ hqs_pos]
    calc (1 + (σ' : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) * (q_s : ℝ)
        = ((1 + (σ' : ℝ)) * (q_s : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) := by ring
      _ = (1 + (σ : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_orig gens Γ v) := by
          rw [hσ'_mul]; rfl
      _ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) wR := h1
  let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
  have hv_nn : ∀ a : Fin (P.m + 1), 0 ≤ v a :=
    Fin.cases P.hv₀_pos.le (fun i => (div_pos (hwR_pos i) P.hθ0).le)
  let d_all : Fin P.K → Fin (P.m + 1) → ℕ := fun l => Fin.cons (d₀ l) (d_aff l)
  have hd_all : ∀ l a, R ≤ v a * (d_all l a : ℝ) := fun l a =>
    Fin.cases (by simpa [v, d_all, d₀] using hd₀_eq.ge)
      (fun i => by simpa [v, d_all, d_aff] using (hd_aff_eq i).ge) a
  let ev_formal : ∀ n : ℕ,
      polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_big hw₀_big.le w_big ((n : ℝ) * R) →
        (Fin P.K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) := fun n s l =>
    jetTrunc v ((n : ℝ) * R) (formalExpand (Pt l) (hy₀ l) (g_cent l) s.1)
  have hev_formal : ∀ (n : ℕ)
      (s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_big hw₀_big.le w_big ((n : ℝ) * R))
      (l : Fin P.K),
      ev_formal n s l =
        centreIdealPowQuotientToJet v hv_nn R (d_all l) (hd_all l) n
          (concreteLocalToFormal (Pt l) (hy₀ l) (d₀ l) (d_aff l) (g_cent l)
            (d_all l) le_rfl (fun _ => le_rfl) n
            (Ideal.Quotient.mk (centreWeightedIdeal (Pt l) (d₀ l) (d_aff l) (g_cent l) ^ n) s.1)) :=
    fun _ _ _ => rfl
  obtain ⟨n₁, hn₁⟩ := fixed_g_jet_surjective_of_local_curve_ineq
    (k_seg := 1) le_rfl hk₀_pos hσ'_pos hΔ hR0_big hRw_big hk0_div hki_div
    Pt hP_inj hy₀ d₀ d_aff g_cent hg_cent v hv_nn d_all
    (fun _ => le_rfl) (fun _ _ => le_rfl) hd_all gens hgens_hom hspan hk₀_ge hlocal
    ev_formal hev_formal
  let n : ℕ := max (max n₁ 1) (Nat.ceil (max 1 H_min * (q_s : ℝ) / R) + 1)
  have hn_ge : n₁ ≤ n := le_trans (le_max_left n₁ 1) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right n₁ 1) (le_max_left _ _)
    exact_mod_cast (by omega : 0 < n)
  let H_jet : ℝ := (n : ℝ) * R
  let H : ℝ := H_jet / (q_s : ℝ)
  have hH_jet_pos : 0 < H_jet := mul_pos hn_pos hR_pos
  have hH_pos : 0 < H := div_pos hH_jet_pos hqs_pos
  have hH_lt : H < H_jet := by
    dsimp only [H]
    exact (div_lt_iff₀ hqs_pos).mpr (by nlinarith)
  have hH_min : H_min ≤ H := by
    have hceil : max 1 H_min * (q_s : ℝ) / R ≤ (n : ℝ) := by
      have h1 : Nat.ceil (max 1 H_min * (q_s : ℝ) / R) ≤ n :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h2 : max 1 H_min * (q_s : ℝ) ≤ (n : ℝ) * R := (div_le_iff₀ hR_pos).mp hceil
    have h3 : max 1 H_min ≤ H := (le_div_iff₀ hqs_pos).mpr h2
    exact le_trans (le_max_right 1 H_min) h3
  have hsub_eq := polarSectionSubmodule_scale_eq (A_c := (A : ℂ)) (B_c := (B : ℂ))
    (nonCircular_hw₀_pos P) (w := wR) (H_jet := H_jet) hqs_pos
  have hsurj_n : Function.Surjective
      (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le wR H =>
        fun l : Fin P.K => jetTrunc v H_jet (formalExpand (Pt l) (hy₀ l) (g_cent l) s.1)) := by
    intro y
    obtain ⟨s, hs⟩ := hn₁ n hn_ge y
    refine ⟨⟨s.1, hsub_eq ▸ s.2⟩, hs⟩
  refine ⟨H, hH_min, ?_⟩
  exact surjective_concreteEvFormal_of_strict_jet_surjective
    (nonCircular_hw₀_pos P) (nonCircular_hw₀_pos P) (by linarith [nonCircular_hw₀_pos P])
    P.hv₀_pos P.hθ0 hH_pos hH_lt wR hwR_pos A B grid.lam grid.X grid.Y grid.Z
    (fun l => (grid.hYZ l).1) (fun l => (grid.hYZ l).2) p q Pt
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) N_g hN_g g_cent hg_trunc hsurj_n

/-- **Unconditional Origin-Period Separated-Weight Surjectivity Closure for `2 ≤ P.m`:** -/
theorem originPeriod_sep_surj_unconditional_m_ge2
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hΔ : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0)
    (pkg : OriginPeriodGridPackage A B L u e)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (hm2 : 2 ≤ P.m)
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (hp_ne : ∃ i : Fin P.m, p i ≠ 0) :
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
    (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
    SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
      (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ)))
      (C_star_final P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K) →
    2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩ →
    (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
    (∀ i : Fin P.m,
      sepOriginThresholds pkg (fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K)
        ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
    ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
      let lam := originLamOfParams he pkg P
      let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
        (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
      let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
      Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx) := by
  intro w wR _ _ hsep hsep2 hw₀_le hthr H_min
  have he_ge1 : 1 ≤ e := by rcases he with rfl | rfl <;> omega
  have hν1 : 1 < ν := by
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge1
    linarith
  have hu : u ≠ 0 := u_ne_zero_of_approx hν1 hq2 happrox hp_ne
  have hr_ne : ∀ i : Fin P.m, ((p i : ℂ) / (q i : ℂ)) ≠ 0 :=
    r_vec_ne_zero_of_sepOriginThresholds pkg hu
      (fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K)
      hν P p q hq2 happrox hthr
  let lam := originLamOfParams he pkg P
  have hlam_inj : Function.Injective lam := by
    unfold lam originLamOfParams
    intro l₁ l₂ h
    exact (finCongr _).injective (pkg.hlam_inj P.L _ h)
  have hw_ge1 : ∀ i : Fin P.m, 1 ≤ w i := fun i => one_le_ceil_log_of_ge2_local (hq2 i)
  have hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
  let σ : ℚ := nonCircularSigma P
  have hσ_pos : 0 < σ := nonCircularSigma_pos P
  let q_s : ℚ := 1 + σ / 2
  have hqs_gt1 : (1 : ℝ) < (q_s : ℝ) := by
    have : (1 : ℚ) < q_s := by dsimp [q_s]; linarith
    exact_mod_cast this
  have hqs_pos : (0 : ℝ) < (q_s : ℝ) := lt_trans zero_lt_one hqs_gt1
  let σ' : ℚ := (σ / 2) / q_s
  have hσ'_pos : 0 < σ' := div_pos (by linarith) (by dsimp [q_s]; linarith)
  have hσ'_mul : (1 + (σ' : ℝ)) * (q_s : ℝ) = 1 + (σ : ℝ) := by
    have hq : (1 + σ') * q_s = 1 + σ := by
      dsimp only [σ', q_s]; field_simp [show (1 + σ / 2 : ℚ) ≠ 0 by linarith]; ring
    exact_mod_cast hq
  obtain ⟨R, hR_pos, hR0_big, hRw_big, hk0_div, hki_div, ⟨d₀_val, hd₀_ge1, hd₀_eq⟩, hd_aff_ex⟩ :=
    exists_scaled_common_multiple (one_le_w0_of_params_local P) P.hv₀_ge1 P.hθ0 hqs_gt1 w hw_ge1
  choose d_aff_val hd_aff_ge1 hd_aff_eq using hd_aff_ex
  let w₀_big : ℝ := (q_s : ℝ) * (P.w₀ : ℝ)
  let w_big : Fin P.m → ℝ := fun i => (q_s : ℝ) * wR i
  have hw₀_big : 0 < w₀_big := mul_pos hqs_pos (nonCircular_hw₀_pos P)
  have hw_big : ∀ i, 0 < w_big i := fun i => mul_pos hqs_pos (hwR_pos i)
  obtain ⟨x₀, y₀, hcurve0, hy₀_ne⟩ := exists_nonTwoTorsion_complex_point (A : ℂ) (B : ℂ)
  let r_vec : Fin P.m → ℂ := fun i => (p i : ℂ) / (q i : ℂ)
  let Pt : Fin P.K → AffinePoint ℂ (A : ℂ) (B : ℂ) P.m := fun l =>
    { x₀ := x₀, y₀ := y₀, c := fun i => lam l * r_vec i, onCurve := hcurve0 }
  have hP_inj : Function.Injective Pt := fun l₁ l₂ h => by
    have hc : (Pt l₁).c ⟨0, P.hm_pos⟩ = (Pt l₂).c ⟨0, P.hm_pos⟩ := by rw [h]
    exact hlam_inj (mul_right_cancel₀ (hr_ne ⟨0, P.hm_pos⟩) hc)
  have hy₀ : ∀ l : Fin P.K, (Pt l).y₀ ≠ 0 := fun _ => hy₀_ne
  let N_g : Fin P.m → ℕ := fun i => Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) + 1
  have hN_g : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N_g i + 1 : ℕ) : ℝ) := by
    intro i
    have h1 : wR i / ((P.θ : ℝ) * (P.v₀ : ℝ)) ≤ (Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (wR i / ((P.θ : ℝ) * (P.v₀ : ℝ))) : ℝ) < ((N_g i + 1 : ℕ) : ℝ) := by
      dsimp only [N_g]; push_cast; linarith
    have h3 : wR i / ((P.θ : ℝ) * (P.v₀ : ℝ)) < ((N_g i + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
    have h4 := (div_lt_iff₀ (mul_pos P.hθ0 P.hv₀_pos)).mp h3
    rw [div_lt_iff₀ P.hθ0]; linarith
  have hcurve0_div : (y₀ / 1) ^ 2 = (x₀ / 1) ^ 3 + (A : ℂ) * (x₀ / 1) + (B : ℂ) := by
    simpa using hcurve0
  have hg_ex : ∀ (l : Fin P.K) (i : Fin P.m),
      ∃ g : Polynomial ℂ,
        g.eval 0 = 0 ∧
        g.coeff 1 ≠ 0 ∧
        (∀ j ≤ N_g i, PowerSeries.coeff j (ellSeriesComplex A B -
          g.eval₂ PowerSeries.C (bosmaTSeries A B x₀ y₀ 1)) = 0) ∧
        (∀ j < N_g i, PowerSeries.coeff j (1 - 2 * yPowerSeries (A : ℂ) x₀ y₀ *
          (g.derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0) := fun _ i => by
    obtain ⟨g, h0, h1, ht, ho⟩ :=
      exists_g_poly_with_ode (N := N_g i) A B hy₀_ne one_ne_zero hcurve0_div (Nat.le_add_left 1 _)
    exact ⟨g, h0, h1, ht, by simpa using ho⟩
  choose g_cent hg_cent hg_c1_all hg_trunc hg_ode_raw using hg_ex
  have hg_ode : ∀ l i, ∃ N : ℕ,
      wR i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N + 1 : ℕ) : ℝ) ∧
      ∀ j < N, PowerSeries.coeff j (1 - 2 * yPowerSeries (A : ℂ) (Pt l).x₀ (Pt l).y₀ *
        ((g_cent l i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0 :=
    fun l i => ⟨N_g i, (hN_g i).le, hg_ode_raw l i⟩
  let M_big := ConcreteProjectiveModel.mkCanonical (A : ℂ) (B : ℂ) P.m w₀_big hw₀_big w_big hw_big R hR_pos
  have hphi_big : Function.Surjective M_big.phi :=
    ConcreteProjectiveModel.mkCanonical_phi_surjective (A : ℂ) (B : ℂ) P.m w₀_big hw₀_big w_big hw_big R hR_pos hR0_big hRw_big
  let d₀ : Fin P.K → ℕ := fun _ => d₀_val
  let d_aff : Fin P.K → Fin P.m → ℕ := fun _ => d_aff_val
  let J₁ := concreteCentreIdeal M_big Pt d₀ d_aff g_cent 1
  have hJ₁_gr : IsGradedSubmodule (GradedSModule.polyModule ℂ M_big.N) J₁ :=
    concreteCentreIdeal_isGradedSubmodule M_big Pt d₀ d_aff g_cent 1
  have hJ₁_ne : J₁ ≠ ⊥ := by
    let prod_x : R_EA (A : ℂ) (B : ℂ) P.m :=
      (MvPolynomial.C (WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
        WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) x₀)) ^ d₀_val
    have hprod_ne : prod_x ≠ 0 := by
      refine pow_ne_zero _ ?_
      intro h0
      have h0' := MvPolynomial.C_eq_zero.mp h0
      have hc := congrArg (fun f : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ) => f.p.natDegree) h0'
      have hdeg1 : ((WeierstrassCoordRing.xGen (A : ℂ) (B : ℂ) -
          WeierstrassCoordRing.ofBase (A : ℂ) (B : ℂ) x₀).p).natDegree = 1 := by
        change (Polynomial.X - Polynomial.C x₀).natDegree = 1
        exact Polynomial.natDegree_X_sub_C _
      have hdeg0 : ((0 : WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ)).p).natDegree = 0 := by simp
      rw [hdeg1, hdeg0] at hc; omega
    obtain ⟨f_lift, hf_lift⟩ := hphi_big prod_x
    intro hbot
    let D := f_lift.totalDegree
    let f_hom : PolyRing ℂ M_big.N :=
      ∑ d ∈ Finset.range (D + 1),
        (MvPolynomial.X 0 : PolyRing ℂ M_big.N) ^ (D - d) * MvPolynomial.homogeneousComponent d f_lift
    have hf_hom_deg : f_hom.IsHomogeneous D := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
      have h1 : ((MvPolynomial.X 0 : PolyRing ℂ M_big.N) ^ (D - d)).IsHomogeneous (D - d) := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M_big.N + 1))).pow (D - d)
      have h2 := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous d f_lift)
      have hadd : D - d + d = D := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
      rwa [hadd] at h2
    have hf_hom_phi : M_big.phi f_hom = prod_x := by
      rw [← hf_lift]
      dsimp only [f_hom]
      rw [map_sum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f_lift, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_pow, M_big.phi_X_zero, one_pow, one_mul]
    have hf_hom_mem : f_hom ∈ J₁ := by
      change f_hom ∈ homogeneousPreimageIdeal M_big.phi _
      rw [mem_homogeneousPreimageIdeal_of_isHomogeneous M_big.phi _ hf_hom_deg,
        hf_hom_phi, Submodule.mem_iInf]
      intro l; rw [pow_one]; exact Ideal.subset_span (Or.inl (Or.inl rfl))
    rw [hbot, Ideal.mem_bot] at hf_hom_mem
    exact hprod_ne (by rw [← hf_hom_phi, hf_hom_mem, map_zero])
  let k₀_min : ℕ := ∑ l : Fin P.K, (2 * d₀ l + (∑ i : Fin P.m, d_aff l i) + 1)
  obtain ⟨k₀_gen, M_gen, gens, hk₀_pos, hk₀_ge, hgens_hom, _, hspan⟩ :=
    exists_equal_deg_homog_gens_ge J₁ hJ₁_gr hJ₁_ne k₀_min
  let M_orig := unscaleProjectiveModel (nonCircular_hw₀_pos P) hwR_pos hqs_gt1.le hR_pos M_big
  have hlocal : ∀ Γ : ConcreteCurveModel (A : ℂ) (B : ℂ) P.m,
      (1 + (σ' : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) ≤
        curveWeightedDegree Γ w₀_big w_big := by
    intro Γ
    have h1 := originPeriod_local_curve_ineq_unconditional he_ge1
      C_cheb_uncond_pos.le pkg.hC_tot.le P hwR_pos
      (hwR_pos ⟨0, P.hm_pos⟩) (hwR_pos ⟨P.m - 1, by omega⟩)
      hw₀_le hsep2 ⟨0, P.hm_pos⟩ ⟨P.m - 1, by omega⟩ le_rfl le_rfl
      hR_pos M_orig hphi_big lam hlam_inj r_vec hr_ne Pt (fun _ _ => rfl) hy₀
      d₀ (fun _ => hd₀_ge1) (fun _ => hd₀_eq.le) d_aff (fun _ => hd_aff_ge1)
      (fun _ i => (hd_aff_eq i).le) g_cent hg_cent (fun l => hg_c1_all l ⟨P.m - 1, by omega⟩)
      hg_ode gens hspan hsep Γ
    rw [curveWeightedDegree_scale_eq Γ (nonCircular_hw₀_pos P) hwR_pos hqs_pos, le_div_iff₀ hqs_pos]
    calc (1 + (σ' : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) * (q_s : ℝ)
        = ((1 + (σ' : ℝ)) * (q_s : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_big gens Γ v) := by ring
      _ = (1 + (σ : ℝ)) * (∑ v ∈ centresPlaceFinset Γ Pt, localMult M_orig gens Γ v) := by
          rw [hσ'_mul]; rfl
      _ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) wR := h1
  let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
  have hv_nn : ∀ a : Fin (P.m + 1), 0 ≤ v a :=
    Fin.cases P.hv₀_pos.le (fun i => (div_pos (hwR_pos i) P.hθ0).le)
  let d_all : Fin P.K → Fin (P.m + 1) → ℕ := fun l => Fin.cons (d₀ l) (d_aff l)
  have hd_all : ∀ l a, R ≤ v a * (d_all l a : ℝ) := fun l a =>
    Fin.cases (by simpa [v, d_all, d₀] using hd₀_eq.ge)
      (fun i => by simpa [v, d_all, d_aff] using (hd_aff_eq i).ge) a
  let ev_formal : ∀ n : ℕ,
      polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_big hw₀_big.le w_big ((n : ℝ) * R) →
        (Fin P.K → WeightedJetIdx v ((n : ℝ) * R) → ℂ) := fun n s l =>
    jetTrunc v ((n : ℝ) * R) (formalExpand (Pt l) (hy₀ l) (g_cent l) s.1)
  have hev_formal : ∀ (n : ℕ)
      (s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_big hw₀_big.le w_big ((n : ℝ) * R))
      (l : Fin P.K),
      ev_formal n s l =
        centreIdealPowQuotientToJet v hv_nn R (d_all l) (hd_all l) n
          (concreteLocalToFormal (Pt l) (hy₀ l) (d₀ l) (d_aff l) (g_cent l)
            (d_all l) le_rfl (fun _ => le_rfl) n
            (Ideal.Quotient.mk (centreWeightedIdeal (Pt l) (d₀ l) (d_aff l) (g_cent l) ^ n) s.1)) :=
    fun _ _ _ => rfl
  obtain ⟨n₁, hn₁⟩ := fixed_g_jet_surjective_of_local_curve_ineq
    (k_seg := 1) le_rfl hk₀_pos hσ'_pos hΔ hR0_big hRw_big hk0_div hki_div
    Pt hP_inj hy₀ d₀ d_aff g_cent hg_cent v hv_nn d_all
    (fun _ => le_rfl) (fun _ _ => le_rfl) hd_all gens hgens_hom hspan hk₀_ge hlocal
    ev_formal hev_formal
  let n : ℕ := max (max n₁ 1) (Nat.ceil (max 1 H_min * (q_s : ℝ) / R) + 1)
  have hn_ge : n₁ ≤ n := le_trans (le_max_left n₁ 1) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right n₁ 1) (le_max_left _ _)
    exact_mod_cast (by omega : 0 < n)
  let H_jet : ℝ := (n : ℝ) * R
  let H : ℝ := H_jet / (q_s : ℝ)
  have hH_jet_pos : 0 < H_jet := mul_pos hn_pos hR_pos
  have hH_pos : 0 < H := div_pos hH_jet_pos hqs_pos
  have hH_lt : H < H_jet := by
    dsimp only [H]
    exact (div_lt_iff₀ hqs_pos).mpr (by nlinarith)
  have hH_min : H_min ≤ H := by
    have hceil : max 1 H_min * (q_s : ℝ) / R ≤ (n : ℝ) := by
      have h1 : Nat.ceil (max 1 H_min * (q_s : ℝ) / R) ≤ n :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h2 : max 1 H_min * (q_s : ℝ) ≤ (n : ℝ) * R := (div_le_iff₀ hR_pos).mp hceil
    have h3 : max 1 H_min ≤ H := (le_div_iff₀ hqs_pos).mpr h2
    exact le_trans (le_max_right 1 H_min) h3
  have hsub_eq := polarSectionSubmodule_scale_eq (A_c := (A : ℂ)) (B_c := (B : ℂ))
    (nonCircular_hw₀_pos P) (w := wR) (H_jet := H_jet) hqs_pos
  have hsurj_n : Function.Surjective
      (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le wR H =>
        fun l : Fin P.K => jetTrunc v H_jet (formalExpand (Pt l) (hy₀ l) (g_cent l) s.1)) := by
    intro y
    obtain ⟨s, hs⟩ := hn₁ n hn_ge y
    refine ⟨⟨s.1, hsub_eq ▸ s.2⟩, hs⟩
  refine ⟨H, hH_min, ?_⟩
  exact surjective_originEvFormal_of_strict_jet_surjective
    (nonCircular_hw₀_pos P) (nonCircular_hw₀_pos P) le_rfl
    P.hv₀_pos P.hθ0 hH_pos hH_lt wR hwR_pos A B lam x₀ y₀ hy₀_ne p q Pt
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) N_g hN_g g_cent hg_trunc hsurj_n

/-- Diophantine bound for the origin-period branch using `exists_nonCircularParams_m_ge2`. -/
private theorem diophantine_bound_of_origin_m_ge2
    {A B : ℤ} {L : PeriodPair} {u : ℝ} (hu : u ≠ 0) {e : ℕ} (he : e = 1 ∨ e = 2)
    (hΔ : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : OriginPeriodGridPackage A B L u e) :
    ∀ ν : ℝ, (e : ℝ) + 1 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  by_contra hinf
  have hν_pos : 0 < ν := by
    have : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  have hν1 : 1 < ν := by
    have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e; linarith
  have hC_ε_pos : ∀ k, 0 < pkg.C_ε k := fun k => lt_of_lt_of_le zero_lt_one (pkg.hC_ε_ge1 k)
  have hR_2_ge1 : ∀ k, 1 ≤ pkg.R_2 k := fun k => by
    rw [pkg.hR_2_eq k]
    have : 0 ≤ pkg.C_0 * (k : ℝ) ^ ((e : ℝ) / 2) :=
      mul_nonneg pkg.hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith
  obtain ⟨P, hm2⟩ := exists_nonCircularParams_m_ge2 e he hν C_cheb_uncond_pos pkg.hC_tot pkg.hr_E'
    pkg.C_ε pkg.R_2 hC_ε_pos hR_2_ge1
  let C_star_fn : ∀ (ν' : ℝ) (_ : (e : ℝ) + 1 < ν'),
      NonCircularParams e ν' C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ :=
    fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K
  let T := sepOriginThresholds pkg C_star_fn ν hν P
  obtain ⟨p, q, hq2, happrox, hw_min_all, hw_mono, hw_sep⟩ :=
    exists_separated_approx_of_infinite hinf P.m P.W_min T
  let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
  have hw_min : P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) := hw_min_all P.hm_pos
  let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
  have hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
  let w₁ : ℝ := wR ⟨0, P.hm_pos⟩
  let W_lim : ℝ := (P.m : ℝ) / ((P.m : ℝ) + 2) * (P.θ : ℝ)
  let E_err : ℝ := pkg.C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
    Real.log (4 * pkg.C_ε P.K * pkg.R_2 P.K) / w₁
  let case2_lim : ℝ := P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) *
    ((P.K : ℝ) / (P.v₀ : ℝ)) * ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m
  let L_lim : ℝ := E_err + max (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)
  let R_lim : ℝ := -(1 - W_lim) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / w₁
  have hstrict : L_lim < R_lim := by
    have h6 := P.hstep6 w₁ W_lim hw_min (by simpa [W_lim] using P.hδ_W_pos)
    dsimp only at h6
    have hneg : -P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) *
        ((P.K : ℝ) / (P.v₀ : ℝ)) * ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m = -case2_lim := by
      dsimp only [case2_lim]; ring
    rw [hneg] at h6; exact h6
  set gap : ℝ := R_lim - L_lim
  have hgap_pos : 0 < gap := sub_pos.mpr hstrict
  let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
  let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
  let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
  let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
  let WH_fn : ℝ → ℝ := fun H =>
    (∑ idx ∈ weightedSimplex v hv H, ∑ i : Fin P.m, wR i * (idx i.succ : ℝ)) /
      (((weightedSimplex v hv H).card : ℝ) * H)
  let ratio_fn : ℝ → ℝ := fun H =>
    ((P.K : ℝ) * ((weightedSimplex v hv H).card : ℝ)) /
      (((weightedSimplex wA hwA H).card : ℝ) * H)
  have hWH_lim : Tendsto WH_fn atTop (nhds W_lim) := by
    have h := MomentAsymptotic.WH_tendsto P.m wR hwR_pos P.hv₀_pos P.hθ0
    have hlim_eq : ((P.m : ℝ) / ((P.m + 2 : ℕ) : ℝ)) * (P.θ : ℝ) = W_lim := by
      dsimp only [W_lim]; push_cast; rfl
    rwa [hlim_eq] at h
  let R_ratio : ℝ := ((P.K : ℝ) / (((P.m + 1 : ℕ) : ℝ) * (P.v₀ : ℝ))) *
    ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m
  have hR_ratio_pos : 0 < R_ratio := by
    dsimp only [R_ratio]
    have : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
    have := P.hv₀_pos; have := P.hθ0; have := P.hA_pos; positivity
  have hratio_lim : Tendsto ratio_fn atTop (nhds R_ratio) :=
    MomentAsymptotic.MH_div_BA_tendsto P.m wR hwR_pos P.hK_ge1 P.hA_pos P.hθ0 P.hv₀_pos
  have hδ_pos : 0 < gap / (4 * (ν + 1)) := by positivity
  have hev1 : ∀ᶠ H in atTop, |WH_fn H - W_lim| < gap / (4 * (ν + 1)) := by
    filter_upwards [hWH_lim.eventually (Metric.ball_mem_nhds W_lim hδ_pos)] with H hH
    simpa [Metric.mem_ball, Real.dist_eq] using hH
  let f2 : ℝ → ℝ := fun H => P.η ^ 2 * ratio_fn H / 2 - 1 / (2 * H)
  have hf2_lim : Tendsto f2 atTop (nhds (P.η ^ 2 * R_ratio / 2)) := by
    have h1 := ((tendsto_const_nhds (x := P.η ^ 2)).mul hratio_lim).div_const 2
    have h2 : Tendsto (fun H : ℝ => 1 / (2 * H)) atTop (nhds 0) := by
      have hinv : Tendsto (fun H : ℝ => (1 / 2 : ℝ) * H⁻¹) atTop (nhds ((1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      rw [mul_zero] at hinv
      exact hinv.congr fun H => by ring
    simpa only [sub_zero] using h1.sub h2
  have hlt_f2 : P.η ^ 2 * R_ratio / 4 < P.η ^ 2 * R_ratio / 2 := by
    have : 0 < P.η ^ 2 * R_ratio := mul_pos (pow_pos P.hη0 2) hR_ratio_pos; linarith
  have hev2 : ∀ᶠ H in atTop, P.η ^ 2 * R_ratio / 4 < f2 H :=
    hf2_lim.eventually (Ioi_mem_nhds hlt_f2)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hev1.and hev2)
  have hw_sep_origin : ∀ i : Fin P.m,
      originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
    fun i => lt_of_le_of_lt (originThresholds_le_sepOriginThresholds pkg C_star_fn ν hν P i _) (hw_sep i)
  have hw_sep_wt : ∀ i : Fin P.m,
      sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star_fn ν hν P) i
        (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
    fun i => lt_of_le_of_lt (sepWeightThreshold_le_sepOriginThresholds pkg C_star_fn ν hν P i _) (hw_sep i)
  have hp_ne : ∃ i : Fin P.m, p i ≠ 0 := by
    refine ⟨⟨0, P.hm_pos⟩, p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1
      (hq2 ⟨0, P.hm_pos⟩) (happrox ⟨0, P.hm_pos⟩) ?_⟩
    exact lt_of_le_of_lt (nonzeroThreshold_le_sepOriginThresholds pkg C_star_fn ν hν P ⟨0, P.hm_pos⟩ _)
      (hw_sep ⟨0, P.hm_pos⟩)
  have hsep_W := separatedWeights_of_sepThresholds (one_le_w0_of_params_local P) P.hv₀_ge1
    P.hθ0 P.hθ1 (one_le_C_star_final P.m P.K (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ))
    w (fun i => one_le_ceil_log_of_ge2_local (hq2 i)) hw_sep_wt
  have hsep2 := hsep2_of_sepThresholds hm2 w hw_sep_wt
  have hw₀_le := hw₀_le_of_sepWeightThreshold P.hm_pos w hw_sep_wt
  have hsurj_all := originPeriod_sep_surj_unconditional_m_ge2 he hΔ pkg ν hν P hm2 p q hq2 happrox
    hp_ne hw_min hw_mono hsep_W hsep2 hw₀_le hw_sep
  obtain ⟨H, Δ_H, hH_ge, _hΔ_ne, harith, hana⟩ :=
    origin_contradiction_step_of_surjectivity he hg₂ hg₃ pkg hν P p q hq2 happrox
      hw_min hw_mono hw_sep_origin (gap / 4) H₀ (by linarith) hsurj_all
  have hH_ge_H₀ : H₀ ≤ H := le_trans (le_max_right _ _) hH_ge
  obtain ⟨hWH_close, hf2_gt⟩ := hH₀ H hH_ge_H₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf2_eq :
      P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
          (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H) = f2 H := by
    dsimp only [f2, ratio_fn]; push_cast; ring
  have hcase2_le :
      -Real.log 2 *
          (P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
            (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H)) ≤
        -case2_lim := by
    rw [hf2_eq]
    have hmul := mul_le_mul_of_nonneg_left hf2_gt.le hlog2_pos.le
    have hcase2_eq : Real.log 2 * (P.η ^ 2 * R_ratio / 4) = case2_lim := by
      dsimp only [R_ratio, case2_lim]
      have hm1 : ((P.m : ℝ) + 1) ≠ 0 := by positivity
      have hv0 : (P.v₀ : ℝ) ≠ 0 := P.hv₀_pos.ne'
      push_cast; field_simp [hm1, hv0]
    linarith
  have hWH_abs_le : |WH_fn H - W_lim| < gap / 4 := by
    have h1 : gap / (4 * (ν + 1)) < gap / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hν_WH_abs : ν * |WH_fn H - W_lim| < gap / 4 := by
    have h1 : ν * (gap / (4 * (ν + 1))) < gap / 4 := by
      have hν1' : 0 < 4 * (ν + 1) := by positivity
      have heq : ν * (gap / (4 * (ν + 1))) = (ν * gap) / (4 * (ν + 1)) := by ring
      rw [heq, div_lt_div_iff₀ hν1' (by norm_num)]; nlinarith
    linarith [mul_lt_mul_of_pos_left hWH_close hν_pos]
  have hR_gt : R_lim - gap / 4 <
      -(1 - WH_fn H) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / w₁ := by
    have hlo : -(gap / 4) < WH_fn H - W_lim := (abs_lt.mp hWH_abs_le).1
    dsimp only [R_lim]; linarith
  have hcase1_lt :
      -ν * ((1 - P.η) * (P.A : ℝ) - WH_fn H) <
        -ν * ((1 - P.η) * (P.A : ℝ) - W_lim) + gap / 4 := by
    have hmul : ν * (WH_fn H - W_lim) < gap / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) hν_pos.le) hν_WH_abs
    linarith
  have hmax_lt :
      max (-ν * ((1 - P.η) * (P.A : ℝ) - WH_fn H))
          (-Real.log 2 *
            (P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
              (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H))) <
        max (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim) + gap / 4 := by
    rw [max_lt_iff]
    exact ⟨by linarith [le_max_left (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)],
      by linarith [le_max_right (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)]⟩
  have hana_lt :
      Real.log ‖Δ_H‖ / (((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) * H) <
        L_lim + gap / 2 := by
    dsimp only [L_lim, E_err, w₁] at hmax_lt ⊢
    dsimp only [WH_fn] at hmax_lt
    linarith
  have harith_gt : R_lim - gap / 4 <
      Real.log ‖Δ_H‖ / (((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) * H) := by
    dsimp only [WH_fn, w₁] at hR_gt
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1 (`thm_cm_proved`):** Unconditional proof of `Challenge.thm_cm`. -/
theorem thm_cm_proved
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
  obtain ⟨L₀, hL₀, hexp⟩ := hlog
  obtain ⟨hF, hα_ex⟩ := hCM
  obtain ⟨α, hαF, hαim, hαL₀⟩ := hα_ex L₀ hL₀
  obtain ⟨d, hd, A, B, hdisc, hg₂, hg₃⟩ :=
    WeierstrassPeriodScaling.exists_short_weierstrass_periodPair E L₀ hL₀
  have hΔ : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hdisc
  have hd_ne_nat : d ≠ 0 := by omega
  have hd_ne_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne_nat
  have hd_ne_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne_nat
  let dc : ℂ := ((d : ℂ))⁻¹
  have hdc : dc ≠ 0 := inv_ne_zero hd_ne_c
  let L : PeriodPair := WeierstrassPeriodScaling.scalePeriodPair L₀ dc hdc
  have hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice :=
    scalePeriodPair_preserves_mul_local L₀ hdc hαL₀
  let c₀ : ℚ := (d : ℚ)⁻¹ * ((ω.scale : ℚ))⁻¹
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne_q) (inv_ne_zero ω.scale.ne_zero)
  let u' : ℝ := (c₀ : ℝ) * u
  let z₀ : ℂ := ((ω.scale : ℚ) : ℂ)⁻¹ * (u : ℂ)
  have hu'_eq : (u' : ℂ) = dc * z₀ := by
    dsimp [u', c₀, dc, z₀]; push_cast; ring
  rcases PeriodReduction.torsion_or_non_torsion L u' with ⟨N, hN, hNu'⟩ | hnontors
  · have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      have h1 : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by dsimp [c, u']; push_cast; ring
      rw [h1]; exact hNu'
    let pkg := OriginPeriodEval.originPeriodGridPackage_CM A B L F hF α hαF hαim hαL ((c : ℝ) * u) hcu_lat
    have hbd_cu : ∀ ν : ℝ, 2 < ν →
        ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
          ((q : ℝ)) ^ (-ν) < |(c : ℝ) * u - (p : ℝ) / (q : ℝ)| := fun ν hν =>
      diophantine_bound_of_origin_m_ge2 hcu (Or.inl rfl) hΔ hg₂ hg₃ pkg ν (by norm_num; exact hν)
    have hbound := ReductionToShortWeierstrass.diophantine_bound_of_rat_mul hc hbd_cu
    exact ⟨hbound, DirichletLower.conclude_cm_exponent hbound⟩
  · have hu'_ne : u' ≠ 0 := mul_ne_zero (by exact_mod_cast hc₀) hu
    have hu'_not : (u' : ℂ) ∉ L.lattice := by simpa using hnontors 1 one_ne_zero
    have hz₀_not : z₀ ∉ L₀.lattice := fun h => hu'_not (by
      rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice, hu'_eq]; simpa [hdc] using h)
    cases P with
    | zero => exact False.elim (hz₀_not hexp)
    | some x y hns =>
      dsimp [pointToComplex, ExpEq] at hexp
      rcases hexp with ⟨_, hx, hy⟩
      have hP_z₀ : L₀.weierstrassP z₀ = (x : ℂ) + (E.b₂ : ℂ) / 12 := by
        change (x : ℂ) = L₀.weierstrassP z₀ - (E.b₂ : ℂ) / 12 at hx; linear_combination -hx
      have hP'_z₀ : L₀.derivWeierstrassP z₀ / 2 =
          (y : ℂ) + ((E.a₁ : ℂ) * (x : ℂ) + (E.a₃ : ℂ)) / 2 := by
        change (y : ℂ) = (L₀.derivWeierstrassP z₀ - (E.a₁ : ℂ) * (x : ℂ) - (E.a₃ : ℂ)) / 2 at hy
        linear_combination -hy
      let x_P : F := (d : F) ^ 2 * (x + (E.b₂ : F) / ((12 : ℚ) : F))
      let y_P : F := (d : F) ^ 3 * (y + ((E.a₁ : F) * x + (E.a₃ : F)) / ((2 : ℚ) : F))
      have hx_P : (x_P : ℂ) = L.weierstrassP (u' : ℂ) := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_weierstrassP L₀ hdc z₀, hP_z₀]
        dsimp [x_P, dc]; push_cast; rw [inv_pow, inv_inv]
      have hy_P : (y_P : ℂ) = L.derivWeierstrassP (u' : ℂ) / 2 := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_derivWeierstrassP L₀ hdc z₀,
          mul_div_assoc, hP'_z₀]
        dsimp [y_P, dc]; push_cast; rw [inv_pow, inv_inv]
      obtain ⟨pkg, hpkgF, hx0⟩ :=
        gridPackage_CM_nontors_x0_zero A B L hg₂ hg₃ F hF α hαF hαim hαL u' hnontors x_P y_P hx_P hy_P
      have hgrid_inj : ∀ {ν : ℝ}
          (P' : NonCircularParams 1 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
          let grid := concreteGridAt_of_pkg (Or.inl rfl) pkg hx0 P'
          Function.Injective fun l : Fin P'.K => (grid.X l / grid.Z l, grid.Y l / grid.Z l) := by
        intro ν P' grid l₁ l₂ heq
        have hx_eq : L.weierstrassP (grid.z_Q l₁) = L.weierstrassP (grid.z_Q l₂) := by
          rw [← grid.hX_eq l₁, ← grid.hX_eq l₂]; exact congrArg Prod.fst heq
        have hy_eq : L.derivWeierstrassP (grid.z_Q l₁) / 2 = L.derivWeierstrassP (grid.z_Q l₂) / 2 := by
          rw [← grid.hY_eq l₁, ← grid.hY_eq l₂]; exact congrArg Prod.snd heq
        have hy_ne : L.derivWeierstrassP (grid.z_Q l₁) / 2 ≠ 0 := by
          rw [← grid.hY_eq l₁]; exact div_ne_zero (grid.hYZ l₁).1 (grid.hYZ l₁).2
        have hsub_lat : grid.z_Q l₁ - grid.z_Q l₂ ∈ L.lattice :=
          sub_mem_lattice_of_weierstrass_eq (grid.hz_not l₁) (grid.hz_not l₂) hx_eq hy_eq hy_ne
        rw [grid.hz_eq l₁, grid.hz_eq l₂, ← sub_mul] at hsub_lat
        have hlam_eq : grid.lam l₁ = grid.lam l₂ := by
          by_contra hne
          have hdiff_ne : grid.lam l₁ - grid.lam l₂ ≠ 0 := sub_ne_zero.mpr hne
          have hdiff_F : grid.lam l₁ - grid.lam l₂ ∈ F := by
            have h1 : grid.lam l₁ ∈ pkg.F := by
              have ho := grid.hlam_O l₁; simp [pkgORing] at ho; exact ho.1
            have h2 : grid.lam l₂ ∈ pkg.F := by
              have ho := grid.hlam_O l₂; simp [pkgORing] at ho; exact ho.1
            rw [hpkgF] at h1 h2
            exact F.sub_mem h1 h2
          have hval_smul : ∀ (q : ℚ) (z : F), ((q • z : F) : ℂ) = (q : ℂ) * (z : ℂ) := by
            intro q z
            simp [Algebra.smul_def]
          have hli : LinearIndependent ℚ ![ (1 : F), ⟨α, hαF⟩ ] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            rw [Fin.sum_univ_two] at hg
            have hval := congrArg Subtype.val hg
            simp only [Subfield.coe_add, AddSubmonoid.coe_add, ZeroMemClass.coe_zero, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hval
            rw [hval_smul, hval_smul, Subfield.coe_one, mul_one] at hval
            have him := congrArg Complex.im hval
            simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
              zero_mul, add_zero, zero_add, Complex.zero_im] at him
            have hg1 : g 1 = 0 := by
              have : (g 1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hαim
              exact_mod_cast this
            rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hval
            have hg0 : g 0 = 0 := by exact_mod_cast hval
            intro i; fin_cases i <;> assumption
          have hspan_F : Submodule.span ℚ (Set.range ![ (1 : F), ⟨α, hαF⟩ ]) = ⊤ :=
            hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hF.1])
          have hα_quad : ∃ a b : ℚ, α ^ 2 = (a : ℂ) * α + (b : ℂ) := by
            have hmem : (⟨α ^ 2, F.pow_mem hαF 2⟩ : F) ∈ Submodule.span ℚ (Set.range ![ (1 : F), ⟨α, hαF⟩ ]) := by
              rw [hspan_F]; trivial
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem
            obtain ⟨c, hc⟩ := hmem
            rw [Fin.sum_univ_two] at hc
            have hval := congrArg Subtype.val hc
            simp only [Subfield.coe_add, AddSubmonoid.coe_add, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons] at hval
            rw [hval_smul, hval_smul, Subfield.coe_one, mul_one] at hval
            exact ⟨c 1, c 0, by linear_combination -hval⟩
          obtain ⟨a_q, b_q, hα2⟩ := hα_quad
          have hdiff_lin : ∃ r_q s_q : ℚ, grid.lam l₁ - grid.lam l₂ = (r_q : ℂ) + (s_q : ℂ) * α := by
            have hmem : (⟨grid.lam l₁ - grid.lam l₂, hdiff_F⟩ : F) ∈
                Submodule.span ℚ (Set.range ![ (1 : F), ⟨α, hαF⟩ ]) := by
              rw [hspan_F]; trivial
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem
            obtain ⟨c, hc⟩ := hmem
            rw [Fin.sum_univ_two] at hc
            have hval := congrArg Subtype.val hc
            simp only [Subfield.coe_add, AddSubmonoid.coe_add, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons] at hval
            rw [hval_smul, hval_smul, Subfield.coe_one, mul_one] at hval
            exact ⟨c 0, c 1, hval.symm⟩
          obtain ⟨r_q, s_q, hdiff_eq⟩ := hdiff_lin
          let D : ℤ := (a_q.den * b_q.den * r_q.den * s_q.den : ℕ)
          have hD_pos : (0 : ℤ) < D := by
            have := a_q.pos; have := b_q.pos; have := r_q.pos; have := s_q.pos
            exact Int.natCast_pos.mpr (by positivity)
          let c_r : ℤ := r_q.num * (a_q.den * b_q.den * s_q.den : ℕ)
          let c_s : ℤ := s_q.num * (a_q.den * b_q.den * r_q.den : ℕ)
          let c_a : ℤ := a_q.num * (b_q.den * r_q.den * s_q.den : ℕ)
          let c_b : ℤ := b_q.num * (a_q.den * r_q.den * s_q.den : ℕ)
          have hD_ne : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
          have hmul_r : (D : ℂ) * (r_q : ℂ) = (c_r : ℂ) := by
            rw [Rat.cast_def]; dsimp only [D, c_r]; push_cast
            have hrp : (r_q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r_q.pos.ne'
            field_simp [hrp]
          have hmul_s : (D : ℂ) * (s_q : ℂ) = (c_s : ℂ) := by
            rw [Rat.cast_def]; dsimp only [D, c_s]; push_cast
            have hsp : (s_q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s_q.pos.ne'
            field_simp [hsp]
          have hmul_a : (D : ℂ) * (a_q : ℂ) = (c_a : ℂ) := by
            rw [Rat.cast_def]; dsimp only [D, c_a]; push_cast
            have hap : (a_q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a_q.pos.ne'
            field_simp [hap]
          have hmul_b : (D : ℂ) * (b_q : ℂ) = (c_b : ℂ) := by
            rw [Rat.cast_def]; dsimp only [D, c_b]; push_cast
            have hbp : (b_q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b_q.pos.ne'
            field_simp [hbp]
          let M₁ : ℤ := D * (D * c_r + c_a * c_s)
          let M₂ : ℤ := -(D * D * c_s)
          have hlin_lat : (M₁ : ℂ) * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ)) +
              (M₂ : ℂ) * (α * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ))) ∈ L.lattice := by
            have h1 : (M₁ : ℂ) * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ)) ∈ L.lattice := by
              simpa [zsmul_eq_mul] using L.lattice.smul_mem M₁ hsub_lat
            have h2 : (M₂ : ℂ) * (α * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ))) ∈ L.lattice := by
              simpa [zsmul_eq_mul] using L.lattice.smul_mem M₂ (hαL _ hsub_lat)
            exact L.lattice.add_mem h1 h2
          let N_int : ℤ := D * c_r ^ 2 + c_a * c_r * c_s - c_b * c_s ^ 2
          have hnorm_eq : (M₁ : ℂ) * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ)) +
              (M₂ : ℂ) * (α * ((grid.lam l₁ - grid.lam l₂) * (u' : ℂ))) =
              (N_int : ℂ) * (u' : ℂ) := by
            rw [hdiff_eq]
            dsimp only [M₁, M₂, N_int]
            push_cast
            have h1 : (D : ℂ) * ((r_q : ℂ) + (s_q : ℂ) * α) = (c_r : ℂ) + (c_s : ℂ) * α := by
              rw [mul_add, hmul_r, ← mul_assoc, hmul_s]
            have h2 : (D : ℂ) * α ^ 2 = (c_a : ℂ) * α + (c_b : ℂ) := by
              rw [hα2, mul_add, ← mul_assoc, hmul_a, hmul_b]
            linear_combination ((D : ℂ) * (c_r : ℂ) + (c_a : ℂ) * (c_s : ℂ) - (D : ℂ) * (c_s : ℂ) * α) * (u' : ℂ) * h1 -
              (c_s : ℂ) ^ 2 * (u' : ℂ) * h2
          have hN_ne : N_int ≠ 0 := by
            intro h0
            have hprod : ((c_r : ℂ) + (c_s : ℂ) * α) *
                ((D : ℂ) * (c_r : ℂ) + (c_a : ℂ) * (c_s : ℂ) - (D : ℂ) * (c_s : ℂ) * α) = 0 := by
              have h2 : (D : ℂ) * α ^ 2 = (c_a : ℂ) * α + (c_b : ℂ) := by
                rw [hα2, mul_add, ← mul_assoc, hmul_a, hmul_b]
              have hN0 : (N_int : ℂ) = 0 := by exact_mod_cast h0
              dsimp only [N_int] at hN0; push_cast at hN0
              linear_combination hN0 - (c_s : ℂ) ^ 2 * h2
            rcases mul_eq_zero.mp hprod with hf1 | hf2
            · have h1 : (D : ℂ) * (grid.lam l₁ - grid.lam l₂) = (c_r : ℂ) + (c_s : ℂ) * α := by
                rw [hdiff_eq, mul_add, hmul_r, ← mul_assoc, hmul_s]
              rw [← h1] at hf1
              exact mul_ne_zero hD_ne hdiff_ne hf1
            · have him := congrArg Complex.im hf2
              simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
                Complex.intCast_im, Complex.intCast_re, zero_mul, mul_zero, add_zero, zero_add,
                sub_zero, Complex.zero_im] at him
              have hcs0 : c_s = 0 := by
                have h1 : (D : ℝ) * (c_s : ℝ) * α.im = 0 := by linarith
                have h2 : (D : ℝ) * (c_s : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_right hαim
                have h3 : (c_s : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hD_pos.ne')
                exact_mod_cast h3
              rw [hcs0, Int.cast_zero, mul_zero, add_zero, mul_zero, zero_mul, sub_zero] at hf2
              have hcr0 : c_r = 0 := by
                have := (mul_eq_zero.mp hf2).resolve_left hD_ne
                exact_mod_cast this
              have h1 : (D : ℂ) * (grid.lam l₁ - grid.lam l₂) = (c_r : ℂ) + (c_s : ℂ) * α := by
                rw [hdiff_eq, mul_add, hmul_r, ← mul_assoc, hmul_s]
              rw [hcr0, hcs0, Int.cast_zero, zero_mul, add_zero] at h1
              exact mul_ne_zero hD_ne hdiff_ne h1
          rw [hnorm_eq] at hlin_lat
          exact hnontors N_int hN_ne hlin_lat
        exact concreteGridAt_of_pkg_lam_inj (Or.inl rfl) pkg hx0 P' hlam_eq
      exact cm_conclusion_of_rat_mul_formal_surjectivity hc₀
        (sepNonTorsionFormalOracle_of_surj hu'_ne (Or.inl rfl) hg₂ hg₃ pkg hx0
          (fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K)
          (fun _ _ P' => one_le_C_star_final P'.m P'.K (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ))
          (nonTorsion_sep_surj_unconditional (Or.inl rfl) hΔ hg₂ hg₃ pkg hx0 hgrid_inj))

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2 (`thm_general_proved`):** Unconditional proof of `Challenge.thm_general`. -/
theorem thm_general_proved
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
  obtain ⟨L₀, hL₀, hexp⟩ := hlog
  obtain ⟨d, hd, A, B, hdisc, hg₂, hg₃⟩ :=
    WeierstrassPeriodScaling.exists_short_weierstrass_periodPair E L₀ hL₀
  have hΔ : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hdisc
  have hd_ne_nat : d ≠ 0 := by omega
  have hd_ne_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne_nat
  have hd_ne_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne_nat
  let dc : ℂ := ((d : ℂ))⁻¹
  have hdc : dc ≠ 0 := inv_ne_zero hd_ne_c
  let L : PeriodPair := WeierstrassPeriodScaling.scalePeriodPair L₀ dc hdc
  let c₀ : ℚ := (d : ℚ)⁻¹ * ((ω.scale : ℚ))⁻¹
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne_q) (inv_ne_zero ω.scale.ne_zero)
  let u' : ℝ := (c₀ : ℝ) * u
  let z₀ : ℂ := ((ω.scale : ℚ) : ℂ)⁻¹ * (u : ℂ)
  have hu'_eq : (u' : ℂ) = dc * z₀ := by
    dsimp [u', c₀, dc, z₀]; push_cast; ring
  rcases PeriodReduction.torsion_or_non_torsion L u' with ⟨N, hN, hNu'⟩ | hnontors
  · have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      have h1 : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by dsimp [c, u']; push_cast; ring
      rw [h1]; exact hNu'
    let pkg := OriginPeriodEval.originPeriodGridPackage_nonCM A B L ((c : ℝ) * u) hcu_lat
    have hbd_cu : ∀ ν : ℝ, 3 < ν →
        ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
          ((q : ℝ)) ^ (-ν) < |(c : ℝ) * u - (p : ℝ) / (q : ℝ)| := fun ν hν =>
      diophantine_bound_of_origin_m_ge2 hcu (Or.inr rfl) hΔ hg₂ hg₃ pkg ν (by norm_num; exact hν)
    have hbound := ReductionToShortWeierstrass.diophantine_bound_of_rat_mul hc hbd_cu
    exact ⟨hbound, DirichletLower.conclude_general_exponent hbound⟩
  · have hu'_ne : u' ≠ 0 := mul_ne_zero (by exact_mod_cast hc₀) hu
    have hu'_not : (u' : ℂ) ∉ L.lattice := by simpa using hnontors 1 one_ne_zero
    have hz₀_not : z₀ ∉ L₀.lattice := fun h => hu'_not (by
      rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice, hu'_eq]; simpa [hdc] using h)
    cases P with
    | zero => exact False.elim (hz₀_not hexp)
    | some x y hns =>
      dsimp [pointToComplex, ExpEq] at hexp
      rcases hexp with ⟨_, hx, hy⟩
      have hP_z₀ : L₀.weierstrassP z₀ = (x : ℂ) + (E.b₂ : ℂ) / 12 := by
        change (x : ℂ) = L₀.weierstrassP z₀ - (E.b₂ : ℂ) / 12 at hx; linear_combination -hx
      have hP'_z₀ : L₀.derivWeierstrassP z₀ / 2 =
          (y : ℂ) + ((E.a₁ : ℂ) * (x : ℂ) + (E.a₃ : ℂ)) / 2 := by
        change (y : ℂ) = (L₀.derivWeierstrassP z₀ - (E.a₁ : ℂ) * (x : ℂ) - (E.a₃ : ℂ)) / 2 at hy
        linear_combination -hy
      let x_P : ℚ := (d : ℚ) ^ 2 * (x + E.b₂ / 12)
      let y_P : ℚ := (d : ℚ) ^ 3 * (y + (E.a₁ * x + E.a₃) / 2)
      have hx_P : (x_P : ℂ) = L.weierstrassP (u' : ℂ) := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_weierstrassP L₀ hdc z₀, hP_z₀]
        dsimp [x_P, dc]; push_cast; rw [inv_pow, inv_inv]
      have hy_P : (y_P : ℂ) = L.derivWeierstrassP (u' : ℂ) / 2 := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_derivWeierstrassP L₀ hdc z₀,
          mul_div_assoc, hP'_z₀]
        dsimp [y_P, dc]; push_cast; rw [inv_pow, inv_inv]
      obtain ⟨pkg, _, hx0⟩ :=
        gridPackage_nonCM_nontors_x0_zero A B L hg₂ hg₃ u' hnontors x_P y_P hx_P hy_P
      have hgrid_inj : ∀ {ν : ℝ}
          (P' : NonCircularParams 2 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
          let grid := concreteGridAt_of_pkg (Or.inr rfl) pkg hx0 P'
          Function.Injective fun l : Fin P'.K => (grid.X l / grid.Z l, grid.Y l / grid.Z l) := by
        intro ν P' grid l₁ l₂ heq
        have hx_eq : L.weierstrassP (grid.z_Q l₁) = L.weierstrassP (grid.z_Q l₂) := by
          rw [← grid.hX_eq l₁, ← grid.hX_eq l₂]; exact congrArg Prod.fst heq
        have hy_eq : L.derivWeierstrassP (grid.z_Q l₁) / 2 = L.derivWeierstrassP (grid.z_Q l₂) / 2 := by
          rw [← grid.hY_eq l₁, ← grid.hY_eq l₂]; exact congrArg Prod.snd heq
        have hy_ne : L.derivWeierstrassP (grid.z_Q l₁) / 2 ≠ 0 := by
          rw [← grid.hY_eq l₁]; exact div_ne_zero (grid.hYZ l₁).1 (grid.hYZ l₁).2
        have hsub_lat : grid.z_Q l₁ - grid.z_Q l₂ ∈ L.lattice :=
          sub_mem_lattice_of_weierstrass_eq (grid.hz_not l₁) (grid.hz_not l₂) hx_eq hy_eq hy_ne
        rw [grid.hz_eq l₁, grid.hz_eq l₂, ← sub_mul] at hsub_lat
        have h1 : ∃ n₁ : ℤ, (n₁ : ℂ) = grid.lam l₁ := by
          have ho := grid.hlam_O l₁; simpa [pkgORing] using ho
        have h2 : ∃ n₂ : ℤ, (n₂ : ℂ) = grid.lam l₂ := by
          have ho := grid.hlam_O l₂; simpa [pkgORing] using ho
        obtain ⟨n₁, hn₁⟩ := h1; obtain ⟨n₂, hn₂⟩ := h2
        have hlam_eq : grid.lam l₁ = grid.lam l₂ := by
          rw [← hn₁, ← hn₂]
          by_contra hne
          have hn_ne : n₁ - n₂ ≠ 0 := fun h => hne (by exact_mod_cast sub_eq_zero.mp h)
          rw [← hn₁, ← hn₂, ← Int.cast_sub] at hsub_lat
          exact hnontors (n₁ - n₂) hn_ne hsub_lat
        exact concreteGridAt_of_pkg_lam_inj (Or.inr rfl) pkg hx0 P' hlam_eq
      exact general_conclusion_of_rat_mul_formal_surjectivity hc₀
        (sepNonTorsionFormalOracle_of_surj hu'_ne (Or.inr rfl) hg₂ hg₃ pkg hx0
          (fun _ _ P' => C_star_final P'.m (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ) P'.K)
          (fun _ _ P' => one_le_C_star_final P'.m P'.K (P'.w₀ : ℝ) (P'.v₀ : ℝ) (P'.θ : ℝ))
          (nonTorsion_sep_surj_unconditional (Or.inr rfl) hΔ hg₂ hg₃ pkg hx0 hgrid_inj))

end BranchClosures

end EllipticLog.MainClosure
