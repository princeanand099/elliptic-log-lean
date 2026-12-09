import EllipticLog.SmoothChainAndWeightedBezout
import EllipticLog.SeparatedThresholdUpgrade
import EllipticLog.ConcreteLocalCurveData
import EllipticLog.WeightedBezout
import EllipticLog.NormalBasis

/-!
# Pure-Affine Fiber Off-Line Closure (`hfiber_off_line` Discharge)

This module discharges the `hfiber_off_line` hypothesis of
`SmoothChainAndWeightedBezout.originPeriod_local_curve_ineq_smooth_chain` strictly on top of
Mathlib (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):

1. **Part 1 — Pure-Affine Volume Inequality (`nonCircular_one_le_w0_div_v0`, `nonCircular_affine_hvol`):**
   From `P.hstep6` and `P.hvol` of `NonCircularParams` (for `1 ≤ e`, `0 ≤ C_cheb`, `0 ≤ C_tot`),
   proves `1 ≤ (P.w₀ : ℝ) / (P.v₀ : ℝ)` and hence the pure-affine simplex volume inequality
   `(1 + 3 * (nonCircularSigma P : ℝ)) ^ P.m * (P.K : ℝ) * (P.θ : ℝ) ^ P.m < 1`.

2. **Part 2 — Pure-Affine Auxiliary Polynomial & Taylor Vanishing (`exists_nonzero_affine_aux_poly`,
   `affine_deriv_vanishes_on_curve`):**
   - Constructs a nonzero polynomial `F_N ∈ MvPolynomial (Fin m) ℂ` of `w`-weighted degree `≤ N₀`
     whose iterated partial derivatives `∂^a F_N` vanish at all `K` centres `c_pts lam` for every
     `a` with `∑ (w i / θ) * a i < (1 + 3 * σ) * N₀`.
   - On any constant-elliptic-fiber curve `Γ ⊂ {Q₀} × 𝔸^m` (`IsConstOnCurve Γ`) violating
     `(1 + σ) * H_sum ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`, proves that every low-order partial
     derivative `∂^γ F_N` (`∑ (w i / θ) * γ i ≤ τ_aff * N₀`, `τ_aff ≤ 2 * σ`) vanishes on `Γ`
     (`pderivIterAff γ F_N ∈ affCurvePrime Γ`).

3. **Part 3 — Pure-Affine Jacobian-Augmented Smooth Prime Chain (`not_affJacobianIdeal_le_prime`,
   `aff_smooth_prime_chain_exists`):**
   - Proves characteristic-0 generic smoothness in `MvPolynomial (Fin m) ℂ`.
   - Constructs a prime ideal `Z ≤ affCurvePrime Γ` containing `F_N` (`1 ≤ Z.height.toNat ≤ m`)
     with finite generators `g` such that `Z` is generically smooth along `Γ`
     (`Z.height.toNat ≤ finrank Γ.FuncField (span (range (affCurveJacobian Γ g)))`, hence
     rowspace `≠ ⊥` unconditionally) AND `affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ)`.

4. **Part 4 — Pure-Affine Normal-Basis Contradiction & `hfiber_off_line` Closure:**
   - Under `SeparatedWeights`, any descending-column RREF `M_mat` of `affCurveJacobian Γ g`
     satisfying the transverse Weighted Bézout bound on `𝔸^m` has EVERY row equal to a standard
     basis vector `Pi.single (piv r) 1` (`affNormalBasis_all_unit`).
   - Any standard basis vector `e_i` in the rowspace of `affCurveJacobian Γ g` forces
     `Γ.d_ext (Γ.XCoord i) = 0`, hence `X_i` is constant on `Γ` (`aff_row_unit_forces_coord_const`).
   - Because `∀ i, r_vec i ≠ 0` (which follows automatically from `nonzeroThreshold_le_sepOriginThresholds`
     via `r_vec_ne_zero_of_sepOriginThresholds`), hitting `≥ 2` distinct centres `P_pts lam` with
     `(P_pts lam).c j = lam_val lam * r_vec j` implies NO affine coordinate `X_i` is constant on `Γ`
     (`no_coord_const_of_ge_two_centres`), yielding a direct contradiction!
   - Discharges `hfiber_off_line` (`affine_fiber_off_line_ineq`) and plugs directly into
     `SmoothChainAndWeightedBezout.originPeriod_local_curve_ineq_smooth_chain`
     (`originPeriod_local_curve_ineq_all_cases`).
-/

noncomputable section

open scoped BigOperators Classical Matrix
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.SimplexAsymptotics
open EllipticLog.SimplexMomentAsymptotics
open EllipticLog.EllipticCurveInequality
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveBridge
open EllipticLog.ConcreteLocalCurveData
open EllipticLog.ConcreteColengthAndOffLine
open EllipticLog.Section567Pipeline
open EllipticLog.OriginPeriodEval
open EllipticLog.EllipticInterpolation
open EllipticLog.SeparatedThresholdUpgrade
open EllipticLog.SmoothChainAndWeightedBezout

namespace EllipticLog.AffineFiberOffLineClosure

/-! ### Part 1: Pure-Affine Volume Inequality from `NonCircularParams` -/

section AffineVolume

/-- From `P.hstep6` at `W_H = m / (m + 2) * θ` and sufficiently large `w₁`, every
`NonCircularParams` with `1 ≤ e`, `0 ≤ C_cheb`, `0 ≤ C_tot` satisfies
`1 ≤ (P.w₀ : ℝ) / (P.v₀ : ℝ)`. -/
theorem nonCircular_one_le_w0_div_v0
    {e : ℕ} (he : 1 ≤ e) {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hC_cheb : 0 ≤ C_cheb) (hC_tot : 0 ≤ C_tot)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    1 ≤ (P.w₀ : ℝ) / (P.v₀ : ℝ) := by
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast P.hm_pos
  have hm1_pos : (0 : ℝ) < (P.m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (P.m : ℝ) + 2 := by positivity
  set W_H : ℝ := (P.m : ℝ) / ((P.m : ℝ) + 2) * (P.θ : ℝ)
  have hWH_diff : |W_H - (P.m : ℝ) / ((P.m : ℝ) + 2) * (P.θ : ℝ)| < P.δ_W := by
    simp [W_H, P.hδ_W_pos]
  set B_err : ℝ := |Real.log (4 * C_ε P.K * R_2 P.K)| + (1 + C_cheb)
  have hB_err_pos : 0 < B_err := by
    have : 0 ≤ |Real.log (4 * C_ε P.K * R_2 P.K)| := abs_nonneg _
    linarith
  set w₁ : ℝ := max P.W_min (B_err * ((P.m : ℝ) + 2) + 1)
  have hw₁_ge : P.W_min ≤ w₁ := le_max_left _ _
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le (by norm_num) (le_trans P.hW_min_ge1 hw₁_ge)
  have hw₁_big : B_err * ((P.m : ℝ) + 2) < w₁ := by
    have : B_err * ((P.m : ℝ) + 2) + 1 ≤ w₁ := le_max_right _ _
    linarith
  have hstep := P.hstep6 w₁ W_H hw₁_ge hWH_diff
  dsimp only at hstep
  have hmax_ge :
      -P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
        ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m ≤
      max (-ν * ((1 - P.η) * (P.A : ℝ) - W_H))
        (-P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
          ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m) := le_max_right _ _
  have hCw_pos : (0 : ℝ) < (P.C_w : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hCw_ge1
  have hCtot_nn : 0 ≤ C_tot / (P.C_w : ℝ) := div_nonneg hC_tot hCw_pos.le
  have hlog_ρ_nn : 0 ≤ 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 / P.ρ₀ := by
      rw [one_le_div P.hρ₀_pos]
      linarith [P.hρ₀_le_half]
    have hlog : 0 ≤ Real.log (1 / P.ρ₀) := Real.log_nonneg h1
    exact div_nonneg (by linarith) P.hv₀_pos.le
  have hκ_nn : 0 ≤ (P.κ₀ : ℝ) * C_cheb := mul_nonneg P.hκ₀.le hC_cheb
  have hlog_ge : -(|Real.log (4 * C_ε P.K * R_2 P.K)| / w₁) ≤
      Real.log (4 * C_ε P.K * R_2 P.K) / w₁ := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) hw₁_pos.le
  have hB_div_lt : B_err / w₁ < 1 / ((P.m : ℝ) + 2) := by
    rw [div_lt_div_iff₀ hw₁_pos hm2_pos]
    linarith
  have h1mWH : 2 / ((P.m : ℝ) + 2) < 1 - W_H := by
    have hlt : W_H < (P.m : ℝ) / ((P.m : ℝ) + 2) := by
      dsimp only [W_H]
      have hpos : 0 < (P.m : ℝ) / ((P.m : ℝ) + 2) := div_pos hm_pos hm2_pos
      nlinarith [P.hθ1]
    have heq : 1 - (P.m : ℝ) / ((P.m : ℝ) + 2) = 2 / ((P.m : ℝ) + 2) := by
      field_simp
      ring
    linarith
  have hterm_gt :
      1 / ((P.m : ℝ) + 2) <
        P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
          ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m := by
    have hneg_eq :
        -P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
          ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m =
        -(P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
          ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m) := by ring
    have h1c_nn : 0 ≤ (1 + C_cheb) / w₁ := div_nonneg (by linarith) hw₁_pos.le
    have hlog_le_B : |Real.log (4 * C_ε P.K * R_2 P.K)| / w₁ ≤ B_err / w₁ := by
      apply div_le_div_of_nonneg_right _ hw₁_pos.le
      dsimp only [B_err]; linarith
    have h2div : 2 / ((P.m : ℝ) + 2) = 1 / ((P.m : ℝ) + 2) + 1 / ((P.m : ℝ) + 2) := by ring
    linarith
  have hη2_le : P.η ^ 2 ≤ 1 := by nlinarith [P.hη0, P.hη1]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h1
  have hθA_le : ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m ≤ 1 := by
    refine pow_le_one₀ (div_nonneg P.hθ0.le P.hA_pos.le) ?_
    rw [div_le_one P.hA_pos]
    exact P.hθA.le
  have hcoeff_le :
      P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
        ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m ≤
      (1 / (4 * ((P.m : ℝ) + 1))) * ((P.K : ℝ) / (P.v₀ : ℝ)) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hηlog : P.η ^ 2 * Real.log 2 ≤ 1 := by
      calc P.η ^ 2 * Real.log 2 ≤ 1 * 1 := mul_le_mul hη2_le hlog2_le hlog2_nn zero_le_one
        _ = 1 := one_mul 1
    have hKv_nn : 0 ≤ (P.K : ℝ) / (P.v₀ : ℝ) := div_nonneg (Nat.cast_nonneg _) P.hv₀_pos.le
    calc P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) *
          ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m
        ≤ P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) * ((P.K : ℝ) / (P.v₀ : ℝ)) * 1 := by
          gcongr
      _ = (P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1))) * ((P.K : ℝ) / (P.v₀ : ℝ)) := mul_one _
      _ ≤ (1 / (4 * ((P.m : ℝ) + 1))) * ((P.K : ℝ) / (P.v₀ : ℝ)) := by gcongr
  have hKv_gt1 : 1 ≤ (P.K : ℝ) / (P.v₀ : ℝ) := by
    have h1 : 1 / ((P.m : ℝ) + 2) < (1 / (4 * ((P.m : ℝ) + 1))) * ((P.K : ℝ) / (P.v₀ : ℝ)) :=
      lt_of_lt_of_le hterm_gt hcoeff_le
    have h2 : (4 * ((P.m : ℝ) + 1)) / ((P.m : ℝ) + 2) < (P.K : ℝ) / (P.v₀ : ℝ) := by
      have hpos : (0 : ℝ) < 4 * ((P.m : ℝ) + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_left h1 hpos
      have hlhs : 4 * ((P.m : ℝ) + 1) * (1 / ((P.m : ℝ) + 2)) =
          (4 * ((P.m : ℝ) + 1)) / ((P.m : ℝ) + 2) := by ring
      have hrhs : 4 * ((P.m : ℝ) + 1) * ((1 / (4 * ((P.m : ℝ) + 1))) * ((P.K : ℝ) / (P.v₀ : ℝ))) =
          (P.K : ℝ) / (P.v₀ : ℝ) := by field_simp
      linarith
    have hge1 : 1 ≤ (4 * ((P.m : ℝ) + 1)) / ((P.m : ℝ) + 2) := by
      rw [one_le_div hm2_pos]
      linarith
    linarith
  have hK_le_w0 : (P.K : ℝ) ≤ (P.w₀ : ℝ) := by
    rw [P.hw₀_eq]
    have hnat : P.K ≤ P.C_w * P.K ^ e := by
      calc P.K = 1 * P.K ^ 1 := by simp
        _ ≤ P.C_w * P.K ^ e :=
            Nat.mul_le_mul P.hCw_ge1 (Nat.pow_le_pow_right P.hK_ge1 he)
    exact_mod_cast hnat
  exact le_trans hKv_gt1 (div_le_div_of_nonneg_right hK_le_w0 P.hv₀_pos.le)

/-- Pure-affine volume inequality:
`(1 + 3 * nonCircularSigma P) ^ P.m * P.K * P.θ ^ P.m < 1`. -/
theorem nonCircular_affine_hvol
    {e : ℕ} (he : 1 ≤ e) {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hC_cheb : 0 ≤ C_cheb) (hC_tot : 0 ≤ C_tot)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) :
    (1 + 3 * (nonCircularSigma P : ℝ)) ^ P.m * (P.K : ℝ) * (P.θ : ℝ) ^ P.m < 1 := by
  have hvol := nonCircular_hvol P
  have hwv := nonCircular_one_le_w0_div_v0 he hC_cheb hC_tot P
  have hσ_pos : 0 < (nonCircularSigma P : ℝ) := nonCircularSigma_pos_real P
  have h13σ : 1 ≤ 1 + 3 * (nonCircularSigma P : ℝ) := by linarith
  have hpow : (1 + 3 * (nonCircularSigma P : ℝ)) ^ P.m ≤
      (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith) P.m) h13σ
  have hθm_nn : 0 ≤ (P.θ : ℝ) ^ P.m := pow_nonneg P.hθ0.le P.m
  have hKθ_nn : 0 ≤ (P.K : ℝ) * (P.θ : ℝ) ^ P.m := mul_nonneg (Nat.cast_nonneg _) hθm_nn
  calc (1 + 3 * (nonCircularSigma P : ℝ)) ^ P.m * (P.K : ℝ) * (P.θ : ℝ) ^ P.m
      = (1 + 3 * (nonCircularSigma P : ℝ)) ^ P.m * ((P.K : ℝ) * (P.θ : ℝ) ^ P.m) := by ring
    _ ≤ (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) *
          ((P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m) := by
        refine mul_le_mul hpow ?_ hKθ_nn (pow_nonneg (by linarith) (P.m + 1))
        calc (P.K : ℝ) * (P.θ : ℝ) ^ P.m
            = (P.K : ℝ) * 1 * (P.θ : ℝ) ^ P.m := by ring
          _ ≤ (P.K : ℝ) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m := by gcongr
    _ = (1 + 3 * (nonCircularSigma P : ℝ)) ^ (P.m + 1) * (P.K : ℝ) *
          ((P.w₀ : ℝ) / (P.v₀ : ℝ)) * (P.θ : ℝ) ^ P.m := by ring
    _ < 1 := hvol

end AffineVolume

/-! ### Part 2: Pure-Affine Auxiliary Polynomial, Taylor Shift & Vanishing on `Γ` -/

section AffineAuxPoly

/-- Pure-affine weighted section subspace `{f ∈ ℂ[X_0, ..., X_{m-1}] | ∀ d ∈ supp(f), ∑ w_i d_i ≤ N}`. -/
def affSectionSubmodule {m : ℕ} (w : Fin m → ℝ) (N : ℝ) :
    Submodule ℂ (MvPolynomial (Fin m) ℂ) where
  carrier := {f | ∀ d ∈ f.support, ∑ i : Fin m, w i * (d i : ℝ) ≤ N}
  zero_mem' := fun d hd => by simp at hd
  add_mem' := fun {f g} hf hg d hd => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact hf d h
    · exact hg d h
  smul_mem' := fun c {f} hf d hd => by
    have hsub : d ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro h0; apply hd
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    exact hf d hsub

/-- Iterated pure-affine partial derivative `∂_0^{a 0} ... ∂_{m-1}^{a (m-1)} f`. -/
def pderivIterAff {m : ℕ} (a : Fin m → ℕ) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (List.finRange m).foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) f

/-- `pderivIterAff` is `ℂ`-linear. -/
def pderivIterAffLin {m : ℕ} (a : Fin m → ℕ) :
    MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
  (List.finRange m).foldr
    (fun i acc => ((MvPolynomial.pderiv (R := ℂ) i).toLinearMap ^ a i).comp acc)
    LinearMap.id

lemma pderivIterAffLin_apply {m : ℕ} (a : Fin m → ℕ) (f : MvPolynomial (Fin m) ℂ) :
    pderivIterAffLin a f = pderivIterAff a f := by
  unfold pderivIterAffLin pderivIterAff
  suffices h : ∀ l : List (Fin m),
      (l.foldr (fun i acc => ((MvPolynomial.pderiv (R := ℂ) i).toLinearMap ^ a i).comp acc)
        LinearMap.id) f =
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) f from h (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih]
    have hpow : ∀ (k : ℕ) (g : MvPolynomial (Fin m) ℂ),
        ((MvPolynomial.pderiv (R := ℂ) i).toLinearMap ^ k) g =
          (MvPolynomial.pderiv i)^[k] g := by
      intro k
      induction k with
      | zero => intro g; rfl
      | succ k ihk =>
        intro g
        rw [pow_succ', Module.End.mul_apply, ihk, Function.iterate_succ_apply']
        rfl
    exact hpow (a i) _

lemma pderivIterAff_zero {m : ℕ} (f : MvPolynomial (Fin m) ℂ) :
    pderivIterAff (0 : Fin m → ℕ) f = f := by
  unfold pderivIterAff
  suffices h : ∀ l : List (Fin m), l.foldr (fun _ acc => acc) f = f by
    simpa only [Pi.zero_apply, Function.iterate_zero, id_eq] using h (List.finRange m)
  intro l; induction l with | nil => rfl | cons _ _ ih => exact ih

/-- Commutativity of `MvPolynomial.pderiv i` and `MvPolynomial.pderiv j`. -/
lemma pderiv_comm_aff {m : ℕ} (i j : Fin m) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
      hp, Pi.single_apply]
    by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki] <;>
      split_ifs <;> simp <;> ring

lemma pderiv_iterate_comm {m : ℕ} (i j : Fin m) (n : ℕ) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.pderiv i ((MvPolynomial.pderiv j)^[n] f) =
      (MvPolynomial.pderiv j)^[n] (MvPolynomial.pderiv i f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pderiv_comm_aff]

lemma pderiv_iterate_iterate_comm {m : ℕ} (i j : Fin m) (n₁ n₂ : ℕ) (f : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.pderiv i)^[n₁] ((MvPolynomial.pderiv j)^[n₂] f) =
      (MvPolynomial.pderiv j)^[n₂] ((MvPolynomial.pderiv i)^[n₁] f) := by
  induction n₁ generalizing f with
  | zero => rfl
  | succ n₁ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_iterate_comm]

lemma pderivIterAff_add_idx {m : ℕ} (a b : Fin m → ℕ) (f : MvPolynomial (Fin m) ℂ) :
    pderivIterAff (a + b) f = pderivIterAff a (pderivIterAff b f) := by
  unfold pderivIterAff
  suffices h : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i + b i] acc) f =
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc)
        (l.foldr (fun i acc => (MvPolynomial.pderiv i)^[b i] acc) f) by
    simpa [Pi.add_apply] using h (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldr_cons]
    rw [ih, Function.iterate_add_apply]
    have hcomm : ∀ (l' : List (Fin m)) (g : MvPolynomial (Fin m) ℂ),
        (MvPolynomial.pderiv i)^[b i] (l'.foldr (fun j acc => (MvPolynomial.pderiv j)^[a j] acc) g) =
        l'.foldr (fun j acc => (MvPolynomial.pderiv j)^[a j] acc) ((MvPolynomial.pderiv i)^[b i] g) := by
      intro l'
      induction l' with
      | nil => intro g; rfl
      | cons j t' iht' =>
        intro g
        simp only [List.foldr_cons]
        rw [pderiv_iterate_iterate_comm, iht']
    rw [← hcomm t]

/-- `MvPolynomial.pderiv i` preserves `affSectionSubmodule w N` (for nonnegative weights `w`). -/
lemma pderiv_mem_affSectionSubmodule {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {N : ℝ}
    {f : MvPolynomial (Fin m) ℂ} (hf : f ∈ affSectionSubmodule w N) (i : Fin m) :
    MvPolynomial.pderiv i f ∈ affSectionSubmodule w N := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hd_supp : d + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; apply hd; rw [h0, zero_mul]
  have hle := hf (d + Finsupp.single i 1) hd_supp
  have hsum : ∑ j : Fin m, w j * (((d + Finsupp.single i 1 : Fin m →₀ ℕ) j : ℕ) : ℝ) =
      (∑ j : Fin m, w j * (d j : ℝ)) + w i := by
    have hpt : ∀ j : Fin m,
        w j * (((d + Finsupp.single i 1 : Fin m →₀ ℕ) j : ℕ) : ℝ) =
          w j * (d j : ℝ) + (if j = i then w i else 0) := by
      intro j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp [mul_add]
      · simp [hji, Ne.symm hji]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  linarith [hw i]

lemma pderivIterAff_mem_affSectionSubmodule {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {N : ℝ}
    (a : Fin m → ℕ) {f : MvPolynomial (Fin m) ℂ} (hf : f ∈ affSectionSubmodule w N) :
    pderivIterAff a f ∈ affSectionSubmodule w N := by
  unfold pderivIterAff
  suffices h : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) f ∈ affSectionSubmodule w N from
    h (List.finRange m)
  intro l
  induction l with
  | nil => exact hf
  | cons i t ih =>
    simp only [List.foldr_cons]
    have hiter : ∀ (k : ℕ) (g : MvPolynomial (Fin m) ℂ),
        g ∈ affSectionSubmodule w N → (MvPolynomial.pderiv i)^[k] g ∈ affSectionSubmodule w N := by
      intro k
      induction k with
      | zero => intro g hg; exact hg
      | succ k ihk =>
        intro g hg
        rw [Function.iterate_succ_apply']
        exact pderiv_mem_affSectionSubmodule hw (ihk g hg) i
    exact hiter (a i) _ ih

/-- Translation algebra homomorphism `shiftPoly c : f(X) ↦ f(X + c)` on `MvPolynomial (Fin m) ℂ`. -/
def shiftPoly {m : ℕ} (c : Fin m → ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i))

lemma shiftPoly_neg_comp {m : ℕ} (c : Fin m → ℂ) (f : MvPolynomial (Fin m) ℂ) :
    shiftPoly (-c) (shiftPoly c f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    have hX : shiftPoly (-c) (shiftPoly c (MvPolynomial.X i)) = MvPolynomial.X i := by
      simp [shiftPoly, MvPolynomial.algebraMap_eq]
    rw [hX]

lemma pderiv_shiftPoly {m : ℕ} (c : Fin m → ℂ) (i : Fin m) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.pderiv i (shiftPoly c f) = shiftPoly c (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    have hX : shiftPoly c (MvPolynomial.X j) = MvPolynomial.X j + MvPolynomial.C (c j) := by
      simp [shiftPoly]
    have hpdX : MvPolynomial.pderiv i (shiftPoly c (MvPolynomial.X j)) =
        shiftPoly c (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [hX, map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hji]
    simp only [hpdX]

lemma pderivIterAff_shiftPoly {m : ℕ} (c : Fin m → ℂ) (a : Fin m → ℕ)
    (f : MvPolynomial (Fin m) ℂ) :
    pderivIterAff a (shiftPoly c f) = shiftPoly c (pderivIterAff a f) := by
  unfold pderivIterAff
  suffices h : ∀ l : List (Fin m),
      l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) (shiftPoly c f) =
      shiftPoly c (l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) f) from
    h (List.finRange m)
  intro l
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.foldr_cons, ih]
    have hiter : ∀ (k : ℕ) (g : MvPolynomial (Fin m) ℂ),
        (MvPolynomial.pderiv i)^[k] (shiftPoly c g) = shiftPoly c ((MvPolynomial.pderiv i)^[k] g) := by
      intro k
      induction k with
      | zero => intro g; rfl
      | succ k ihk =>
        intro g
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, pderiv_shiftPoly]
    exact hiter (a i) _

lemma eval_zero_shiftPoly {m : ℕ} (c : Fin m → ℂ) (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval (0 : Fin m → ℂ) (shiftPoly c f) = MvPolynomial.eval c f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    have hX : MvPolynomial.eval (0 : Fin m → ℂ) (shiftPoly c (MvPolynomial.X i)) = c i := by
      simp [shiftPoly]
    rw [hX, MvPolynomial.eval_X]

/-- Computing `eval 0 (pderivIterAff a g)` extracts `(∏ i, (a i)!) * g.coeff a`. -/
lemma eval_zero_pderivIterAff {m : ℕ} (a : Fin m → ℕ) (g : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval (0 : Fin m → ℂ) (pderivIterAff a g) =
      g.coeff (Finsupp.equivFunOnFinite.symm a) * ∏ i : Fin m, ((a i).factorial : ℂ) := by
  have hcoeff_iter : ∀ (i : Fin m) (k : ℕ) (h : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ),
      ((MvPolynomial.pderiv i)^[k] h).coeff d =
        h.coeff (d + Finsupp.single i k) * ((d i + k).descFactorial k : ℂ) := by
    intro i k
    induction k with
    | zero => intro h d; simp
    | succ k ih =>
      intro h d
      rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih]
      have hidx : d + Finsupp.single i 1 + Finsupp.single i k = d + Finsupp.single i (k + 1) := by
        ext j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Ne.symm hji]
      rw [hidx]
      have hdi : (d + Finsupp.single i 1 : Fin m →₀ ℕ) i = d i + 1 := by simp
      rw [hdi]
      have hdesc : (d i + 1 + k).descFactorial k * (d i + 1) = (d i + (k + 1)).descFactorial (k + 1) := by
        have h1 : d i + 1 + k = d i + (k + 1) := by omega
        rw [h1]
        have h2 := Nat.descFactorial_succ (d i + (k + 1)) k
        have h3 : d i + (k + 1) - k = d i + 1 := by omega
        rw [h3] at h2
        linarith
      have hcast : (((d i + 1 + k).descFactorial k : ℕ) : ℂ) * (((d i : ℕ) : ℂ) + 1) =
          (((d i + (k + 1)).descFactorial (k + 1) : ℕ) : ℂ) := by
        exact_mod_cast hdesc
      rw [mul_assoc, hcast]
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      ∀ (d : Fin m →₀ ℕ) (h : MvPolynomial (Fin m) ℂ),
        (∀ i ∈ l, d i = 0) →
        (l.foldr (fun i acc => (MvPolynomial.pderiv i)^[a i] acc) h).coeff d =
          h.coeff (d + ∑ i ∈ l.toFinset, Finsupp.single i (a i)) *
            ∏ i ∈ l.toFinset, ((a i).factorial : ℂ) := by
    intro l hl
    induction l with
    | nil => intro d h _; simp
    | cons i t ih =>
      intro d h hd0
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons]
      rw [hcoeff_iter i (a i)]
      have hdi0 : d i = 0 := hd0 i (by simp)
      have hdt0 : ∀ j ∈ t, (d + Finsupp.single i (a i)) j = 0 := by
        intro j hj
        have hji : i ≠ j := fun heq => hl.1 (heq ▸ hj)
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hji),
          hd0 j (by simp [hj]), add_zero]
      rw [ih hl.2 (d + Finsupp.single i (a i)) h hdt0]
      have hi_not : i ∉ t.toFinset := by simpa using hl.1
      rw [List.toFinset_cons, Finset.sum_insert hi_not, Finset.prod_insert hi_not]
      have hdesc : (d i + a i).descFactorial (a i) = (a i).factorial := by
        rw [hdi0, zero_add, Nat.descFactorial_self]
      rw [hdesc]
      have hadd_eq : d + Finsupp.single i (a i) + ∑ x ∈ t.toFinset, Finsupp.single x (a x) =
          d + (Finsupp.single i (a i) + ∑ x ∈ t.toFinset, Finsupp.single x (a x)) := by
        abel
      rw [hadd_eq]
      ring
  have heval0 : MvPolynomial.eval (0 : Fin m → ℂ) (pderivIterAff a g) =
      (pderivIterAff a g).coeff 0 := by
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single (0 : Fin m →₀ ℕ)]
    · simp
    · intro b _ hb
      have hex : ∃ i : Fin m, b i ≠ 0 := by
        by_contra hall; push Not at hall; exact hb (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      have hprod0 : (∏ j : Fin m, (0 : Fin m → ℂ) j ^ b j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
      rw [hprod0, mul_zero]
    · intro h0
      rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]
  rw [heval0]
  unfold pderivIterAff
  rw [hfold (List.finRange m) (List.nodup_finRange m) 0 g (fun _ _ => rfl)]
  have htoFin : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [htoFin, zero_add]
  have hsum_eq : ∑ i : Fin m, Finsupp.single i (a i) = Finsupp.equivFunOnFinite.symm a := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hsum_eq]

/-- Coefficient of `shiftPoly c f` vanishes iff `eval c (pderivIterAff a f) = 0`. -/
lemma shiftPoly_coeff_eq_zero_iff {m : ℕ} (c : Fin m → ℂ) (a : Fin m → ℕ)
    (f : MvPolynomial (Fin m) ℂ) :
    (shiftPoly c f).coeff (Finsupp.equivFunOnFinite.symm a) = 0 ↔
      MvPolynomial.eval c (pderivIterAff a f) = 0 := by
  have h := eval_zero_pderivIterAff a (shiftPoly c f)
  rw [pderivIterAff_shiftPoly, eval_zero_shiftPoly] at h
  have hfac_ne : (∏ i : Fin m, ((a i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i))
  rw [h, mul_eq_zero]
  exact ⟨fun h0 => Or.inl h0, fun h0 => h0.resolve_right hfac_ne⟩

/-- **Pure-Affine Auxiliary Polynomial Existence (`exists_nonzero_affine_aux_poly`):**
Under `(1 + 3 * σ)^m * K * θ^m < 1`, there exists `N₀ > 0` and a nonzero polynomial
`F_N ∈ affSectionSubmodule w N₀` vanishing to `(w / θ)`-weighted order `≥ (1 + 3 * σ) * N₀`
at every centre `c_pts lam` (`lam : Fin K`). -/
theorem exists_nonzero_affine_aux_poly {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {θ σ : ℝ} (hθ0 : 0 < θ) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol_aff : (1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m < 1)
    (c_pts : Fin K → Fin m → ℂ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧
      ∃ F_N : MvPolynomial (Fin m) ℂ,
        F_N ≠ 0 ∧ F_N ∈ affSectionSubmodule w N₀ ∧
        ∀ (lam : Fin K) (a : Fin m → ℕ),
          ∑ i : Fin m, (w i / θ) * (a i : ℝ) < (1 + 3 * σ) * N₀ →
            MvPolynomial.eval (c_pts lam) (pderivIterAff a F_N) = 0 := by
  let v : Fin m → ℝ := fun i => w i / θ
  have hv : ∀ i, 0 < v i := fun i => div_pos (hw i) hθ0
  obtain ⟨Cv, hCv_nn, hCv⟩ := weightedSimplex_card_le_add m v hv
  have hprod_w_pos : 0 < ∏ i : Fin m, w i := Finset.prod_pos fun i _ => hw i
  have hprod_v_eq : ∏ i : Fin m, v i = (∏ i : Fin m, w i) / θ ^ m := by
    simp only [v, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfact_pos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hD_pos : 0 < ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i := mul_pos hfact_pos hprod_w_pos
  set δ : ℝ := 1 - (1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m
  have hδ_pos : 0 < δ := by linarith
  have hm_ne0 : m ≠ 0 := by omega
  set D : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i
  set C_err : ℝ := (K : ℝ) * Cv * (2 + 3 * σ) ^ (m - 1)
  set N₀ : ℝ := max 1 (D * (C_err + 1) / δ + 1)
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN₀_ge1
  have hM_nn : 0 ≤ (1 + 3 * σ) * N₀ := by positivity
  have hlow := weightedSimplex_card_ge m w hw hN₀_pos.le
  have hstrict_le : (strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card ≤
      (weightedSimplex v hv ((1 + 3 * σ) * N₀)).card := by
    refine Finset.card_le_card fun a ha => ?_
    rw [mem_weightedSimplex hM_nn]
    exact ((mem_strictWeightedSimplex a).mp ha).le
  have hup_v := hCv ((1 + 3 * σ) * N₀) hM_nn
  rw [ite_eq_right_iff.mpr (fun h => absurd h hm_ne0)] at hup_v
  have hlead_eq :
      (K : ℝ) * (((1 + 3 * σ) * N₀) ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, v i)) =
      ((1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m) * (N₀ ^ m / D) := by
    rw [hprod_v_eq, mul_pow]
    dsimp only [D]
    have hθm_ne : θ ^ m ≠ 0 := pow_ne_zero m hθ0.ne'
    field_simp [hfact_pos.ne', hprod_w_pos.ne', hθm_ne]
  have herr_le :
      (K : ℝ) * (Cv * ((1 + 3 * σ) * N₀ + 1) ^ (m - 1)) ≤ C_err * N₀ ^ (m - 1) := by
    have h1 : (1 + 3 * σ) * N₀ + 1 ≤ (2 + 3 * σ) * N₀ := by nlinarith
    have h2 : ((1 + 3 * σ) * N₀ + 1) ^ (m - 1) ≤ ((2 + 3 * σ) * N₀) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) h1 (m - 1)
    rw [mul_pow] at h2
    calc (K : ℝ) * (Cv * ((1 + 3 * σ) * N₀ + 1) ^ (m - 1))
        ≤ (K : ℝ) * (Cv * ((2 + 3 * σ) ^ (m - 1) * N₀ ^ (m - 1))) := by gcongr
      _ = C_err * N₀ ^ (m - 1) := by dsimp only [C_err]; ring
  have hN₀_split : N₀ ^ m = N₀ * N₀ ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hcard_lt_real :
      ((K * (strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℕ) : ℝ) <
        ((weightedSimplex w hw N₀).card : ℝ) := by
    have hstrict_real : ((strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℝ) ≤
        ((weightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℝ) := by exact_mod_cast hstrict_le
    have hN₀_big : D * (C_err + 1) / δ < N₀ := by
      have : D * (C_err + 1) / δ + 1 ≤ N₀ := le_max_right _ _
      linarith
    have hCerr_lt : C_err < δ / D * N₀ := by
      have h1 : D * (C_err + 1) < N₀ * δ := (div_lt_iff₀ hδ_pos).mp hN₀_big
      have h2 : C_err < (δ * N₀) / D := by
        rw [lt_div_iff₀ hD_pos]
        linarith
      linarith [show (δ * N₀) / D = δ / D * N₀ by ring]
    have hCerr_pow : C_err * N₀ ^ (m - 1) < δ * (N₀ ^ m / D) := by
      have hpow_pos : 0 < N₀ ^ (m - 1) := pow_pos hN₀_pos (m - 1)
      have hmul := mul_lt_mul_of_pos_right hCerr_lt hpow_pos
      have hrhs : δ / D * N₀ * N₀ ^ (m - 1) = δ * (N₀ ^ m / D) := by
        rw [hN₀_split]; ring
      linarith
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    calc ((K * (strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℕ) : ℝ)
        = (K : ℝ) * ((strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℝ) := by push_cast; ring
      _ ≤ (K : ℝ) * ((weightedSimplex v hv ((1 + 3 * σ) * N₀)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hstrict_real hK_nn
      _ ≤ (K : ℝ) * (((1 + 3 * σ) * N₀) ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, v i) +
            Cv * ((1 + 3 * σ) * N₀ + 1) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hup_v hK_nn
      _ = ((1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m) * (N₀ ^ m / D) +
            (K : ℝ) * (Cv * ((1 + 3 * σ) * N₀ + 1) ^ (m - 1)) := by rw [mul_add, hlead_eq]
      _ ≤ ((1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m) * (N₀ ^ m / D) + C_err * N₀ ^ (m - 1) := by linarith
      _ < ((1 + 3 * σ) ^ m * (K : ℝ) * θ ^ m) * (N₀ ^ m / D) + δ * (N₀ ^ m / D) := by linarith
      _ = N₀ ^ m / D := by dsimp only [δ]; ring
      _ ≤ ((weightedSimplex w hw N₀).card : ℝ) := hlow
  have hcard_lt : K * (strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)).card <
      (weightedSimplex w hw N₀).card := by exact_mod_cast hcard_lt_real
  let Dom := {d : Fin m → ℕ // d ∈ weightedSimplex w hw N₀} → ℂ
  let Cod := Fin K × {a : Fin m → ℕ // a ∈ strictWeightedSimplex v hv ((1 + 3 * σ) * N₀)} → ℂ
  let toPoly : Dom →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
    { toFun := fun c => ∑ d : {d : Fin m → ℕ // d ∈ weightedSimplex w hw N₀},
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (c d)
      map_add' := fun c₁ c₂ => by
        change ∑ d : {d : Fin m → ℕ // d ∈ weightedSimplex w hw N₀},
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (c₁ d + c₂ d) = _
        simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        change ∑ d : {d : Fin m → ℕ // d ∈ weightedSimplex w hw N₀},
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) ((r • c) d) =
          r • ∑ d : {d : Fin m → ℕ // d ∈ weightedSimplex w hw N₀},
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (c d)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.smul_monomial]; rfl }
  have htoPoly_inj : Function.Injective toPoly := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext d
    have hd := congrArg (fun p : MvPolynomial (Fin m) ℂ =>
      p.coeff (Finsupp.equivFunOnFinite.symm d.1)) hc
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hd
    rw [Finset.sum_eq_single d] at hd
    · change c d = 0
      simpa using hd
    · intro b _ hbd
      have hne : Finsupp.equivFunOnFinite.symm b.1 ≠ Finsupp.equivFunOnFinite.symm d.1 :=
        fun h => hbd (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ d) h
  have htoPoly_mem : ∀ c : Dom, toPoly c ∈ affSectionSubmodule w N₀ := by
    intro c d hd
    rw [MvPolynomial.mem_support_iff] at hd
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hd
    by_contra hgt
    apply hd
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : Finsupp.equivFunOnFinite.symm b.1 ≠ d := by
      intro heq
      apply hgt
      have hb := (mem_weightedSimplex hN₀_pos.le b.1).mp b.2
      rw [← heq]
      simpa using hb
    simp [hne]
  let evMap : Dom →ₗ[ℂ] Cod :=
    { toFun := fun c p => MvPolynomial.eval (c_pts p.1) (pderivIterAffLin p.2.1 (toPoly c))
      map_add' := fun c₁ c₂ => by ext p; simp [map_add]; rfl
      map_smul' := fun r c => by ext p; simp [map_smul]; rfl }
  have hfr_lt : Module.finrank ℂ Cod < Module.finrank ℂ Dom := by
    simp only [Cod, Dom, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe]
    exact hcard_lt
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evMap
    have hle := Submodule.finrank_le (LinearMap.range evMap)
    omega
  have hker_ne : LinearMap.ker evMap ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨N₀, hN₀_pos, toPoly c, ?_, htoPoly_mem c, ?_⟩
  · intro h0
    exact hc_ne (htoPoly_inj (h0.trans (map_zero toPoly).symm))
  · intro lam a ha
    have ha_mem : a ∈ strictWeightedSimplex v hv ((1 + 3 * σ) * N₀) :=
      (mem_strictWeightedSimplex a).mpr ha
    have h0 := congrFun (LinearMap.mem_ker.mp hc_ker) (lam, ⟨a, ha_mem⟩)
    simpa [evMap, pderivIterAffLin_apply] using h0

/-- Canonical embedding `MvPolynomial (Fin m) ℂ →ₐ[ℂ] EllipticAffineRing ℂ A_c B_c m`. -/
def affToEll (A_c B_c : ℂ) (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] EllipticAffineRing ℂ A_c B_c m :=
  MvPolynomial.mapAlgHom (Algebra.ofId ℂ (WeierstrassCoordRing ℂ A_c B_c))

lemma affToEll_X (A_c B_c : ℂ) (m : ℕ) (i : Fin m) :
    affToEll A_c B_c m (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [affToEll]

lemma affToEll_C (A_c B_c : ℂ) (m : ℕ) (c : ℂ) :
    affToEll A_c B_c m (MvPolynomial.C c) =
      MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) := by
  simp [affToEll]; rfl

lemma affToEll_inPolarSectionSpace {A_c B_c : ℂ} {m : ℕ}
    {w₀ : ℝ} {w : Fin m → ℝ} {N : ℝ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f ∈ affSectionSubmodule w N) :
    InPolarSectionSpace w₀ w N (affToEll A_c B_c m f) := by
  intro d hd
  have hcoeff : (affToEll A_c B_c m f).coeff d = WeierstrassCoordRing.ofBase A_c B_c (f.coeff d) := by
    simp [affToEll, MvPolynomial.coeff_map]; rfl
  rw [hcoeff] at hd ⊢
  have hf_d : d ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; apply hd; rw [h0, map_zero]
  have hpw : WeierstrassCoordRing.polarWeight (WeierstrassCoordRing.ofBase A_c B_c (f.coeff d)) = 0 := by
    unfold WeierstrassCoordRing.polarWeight; simp [WeierstrassCoordRing.ofBase]
  rw [hpw, Nat.cast_zero, mul_zero, zero_add]
  exact hf d hf_d

/-- The prime ideal of `Γ` pulled back to `MvPolynomial (Fin m) ℂ`. -/
def affCurvePrime {A_c B_c : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A_c B_c m) :
    Ideal (MvPolynomial (Fin m) ℂ) :=
  Γ.p.comap (affToEll A_c B_c m).toRingHom

instance affCurvePrime_isPrime {A_c B_c : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A_c B_c m) :
    (affCurvePrime Γ).IsPrime :=
  Ideal.IsPrime.comap _

/-- On a constant-elliptic-fiber curve `Γ` (`IsConstOnCurve Γ`), if `f ∈ MvPolynomial (Fin m) ℂ`
vanishes to `(w / θ)`-weighted order `≥ M_ord` at `(P_pts lam).c`, then at any place `v` over
`P_pts lam` with `affToEll f ∉ Γ.p`, we have `M_ord * localMult M gens Γ v ≤ zeroOrd Γ v f`. -/
theorem affine_orderTop_ge_of_vanishing
    {A_c B_c : ℂ} {m M_gen k₀_gen : ℕ}
    {w₀ v₀ θ : ℝ} {hw₀ : 0 < w₀} (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (hP_inj : Function.Injective P_pts)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, v₀ * (d₀ lam : ℝ) ≤ R)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / θ) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Λ → Fin m → Polynomial ℂ) (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    (hx_const : IsConstOnCurve Γ)
    {v : ProjPlace Γ} {lam : Λ} (hv_over : LiesOverCentre Γ v (P_pts lam))
    {M_ord : ℝ} (_hM_ord : 0 ≤ M_ord)
    {f : MvPolynomial (Fin m) ℂ}
    (hf_van : ∀ a : Fin m → ℕ, ∑ i : Fin m, (w i / θ) * (a i : ℝ) < M_ord →
      MvPolynomial.eval ((P_pts lam).c) (pderivIterAff a f) = 0)
    (hf_not : affToEll A_c B_c m f ∉ Γ.p) :
    M_ord * localMult M gens Γ v ≤
      (zeroOrd Γ v (Γ.toFuncField (affToEll A_c B_c m f)) : ℝ) := by
  rcases hx_const with ⟨cx, hcx⟩
  rcases hv_over with ⟨haff, hx_v, hy_v, hX_v⟩
  have hx0_eq : (P_pts lam).x₀ = cx := by
    have hx_eq : placePowerSeries Γ v haff (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
        PowerSeries.C cx := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      rw [ofPowerSeries_placePowerSeries]
      change projEmbed Γ v Γ.xCoord = algebraMap ℂ (LaurentSeries ℂ) cx
      rw [hcx, AlgHom.commutes]
    rw [← hx_v, placeResidue_apply, hx_eq]; simp
  have hxShift_zero : Γ.toFuncField (xShift (P_pts lam)) = 0 := by
    have hxs : xShift (P_pts lam) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀) := by simp [xShift, map_sub]
    rw [hxs, map_sub]
    change Γ.xCoord - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀)) = 0
    rw [hcx, hx0_eq]
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c cx)) =
        algebraMap ℂ Γ.FuncField cx := Γ.toFuncField.commutes cx
    rw [hC, sub_self]
  have hcoord_eq : ∀ i : Fin m, Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) i) =
      Γ.toFuncField (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam).c i))) := by
    intro i
    unfold coordShift
    have hpoly0 : Γ.toFuncField (polyOfXShift (P_pts lam) (g_cent lam i)) = 0 := by
      unfold polyOfXShift
      change Γ.toFuncField.toRingHom (Polynomial.eval₂ _ _ _) = 0
      rw [Polynomial.hom_eval₂]
      have hcomp : Γ.toFuncField.toRingHom.comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A_c B_c)) =
          algebraMap ℂ Γ.FuncField := by ext c; exact Γ.toFuncField.commutes c
      have hx0' : Γ.toFuncField.toRingHom (xShift (P_pts lam)) = 0 := hxShift_zero
      rw [hcomp, hx0', Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hg_cent lam i, map_zero]
    rw [map_sub, hpoly0, sub_zero]
  have hbd_all := (vWeight_mul_localMult_le_orderTop hv₀ hθ0 M hphi P_pts hP_inj
    d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ ⟨haff, hx_v, hy_v, hX_v⟩).2
  set c := (P_pts lam).c
  set q := shiftPoly c f
  have hf_expand : f = ∑ a ∈ q.support,
      MvPolynomial.C (q.coeff a) * ∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ a i := by
    conv_lhs => rw [← shiftPoly_neg_comp c f]
    change shiftPoly (-c) q = _
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, shiftPoly, MvPolynomial.aeval_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · rw [map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.aeval_X, Pi.neg_apply, map_neg, sub_eq_add_neg]
    · intro i _; simp
  have hceil_bound :
      ((Nat.ceil (M_ord * localMult M gens Γ v) : ℤ) : WithTop ℤ) ≤
        (projEmbed Γ v (Γ.toFuncField (affToEll A_c B_c m f))).orderTop := by
    have hle_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → LaurentSeries ℂ) (k : WithTop ℤ),
        (∀ a ∈ s, k ≤ (f a).orderTop) → k ≤ (∑ a ∈ s, f a).orderTop := by
      intro ι s f k h
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (le_min (h a (Finset.mem_insert_self a s))
          (ih fun b hb => h b (Finset.mem_insert_of_mem hb))) (HahnSeries.min_orderTop_le_orderTop_add)
    rw [hf_expand, map_sum, map_sum, map_sum]
    refine hle_sum _ _ _ ?_
    intro a ha
    have hcoeff_ne : q.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    have hwt_ge : M_ord ≤ ∑ i : Fin m, (w i / θ) * (a i : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hvan := hf_van (fun i => a i) hlt
      have heq0 : q.coeff a = 0 := by
        have h1 := (shiftPoly_coeff_eq_zero_iff c (fun i => a i) f).mpr hvan
        have ha_eq : Finsupp.equivFunOnFinite.symm (fun i => a i) = a := by ext i; rfl
        rw [ha_eq] at h1
        exact h1
      exact hcoeff_ne heq0
    by_cases hterm0 : Γ.toFuncField (affToEll A_c B_c m (MvPolynomial.C (q.coeff a) *
        ∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ a i)) = 0
    · rw [hterm0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · have hXi_not : ∀ i : Fin m, 0 < a i →
          MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)) ∉ Γ.p := by
        intro i hai hmem
        apply hterm0
        rw [map_mul, map_mul, map_prod, map_prod]
        have hzero : Γ.toFuncField (affToEll A_c B_c m ((MvPolynomial.X i - MvPolynomial.C (c i)) ^ a i)) = 0 := by
          rw [map_pow, map_pow, map_sub, map_sub, affToEll_X, affToEll_C]
          have h0 := (toFuncField_eq_zero_iff_mem Γ _).mpr hmem
          rw [map_sub] at h0
          rw [h0, zero_pow hai.ne']
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
      have hterm_ord :
          ∑ i : Fin m, (a i) • (projEmbed Γ v (Γ.toFuncField
            (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))).orderTop ≤
          (projEmbed Γ v (Γ.toFuncField (affToEll A_c B_c m (MvPolynomial.C (q.coeff a) *
            ∏ i : Fin m, (MvPolynomial.X i - MvPolynomial.C (c i)) ^ a i)))).orderTop := by
        rw [map_mul, map_mul, map_mul, map_prod, map_prod, map_prod, HahnSeries.orderTop_mul]
        have hC_nn : (0 : WithTop ℤ) ≤
            (projEmbed Γ v (Γ.toFuncField (affToEll A_c B_c m (MvPolynomial.C (q.coeff a))))).orderTop :=
          isAffinePlace_orderTop_nonneg Γ haff _
        have hprod_ord : ∀ (s : Finset (Fin m)),
            (∏ i ∈ s, projEmbed Γ v (Γ.toFuncField (affToEll A_c B_c m
              ((MvPolynomial.X i - MvPolynomial.C (c i)) ^ a i)))).orderTop =
            ∑ i ∈ s, (a i) • (projEmbed Γ v (Γ.toFuncField
              (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))).orderTop := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, HahnSeries.orderTop_mul, ih]
            congr 1
            rw [map_pow, map_pow, map_pow, map_sub, affToEll_X, affToEll_C,
              SmoothCurveModel.orderTop_pow_eq]
        rw [hprod_ord Finset.univ]
        simpa using add_le_add_left hC_nn _
      refine le_trans ?_ hterm_ord
      have hterm_ge_real :
          M_ord * localMult M gens Γ v ≤
            ∑ i : Fin m, (a i : ℝ) *
              (if h : 0 < a i then
                (zeroOrd Γ v (Γ.toFuncField
                  (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)))) : ℝ)
              else 0) := by
        calc M_ord * localMult M gens Γ v
            ≤ (∑ i : Fin m, (w i / θ) * (a i : ℝ)) * localMult M gens Γ v :=
              mul_le_mul_of_nonneg_right hwt_ge (localMult_nonneg M gens Γ v)
          _ = ∑ i : Fin m, (a i : ℝ) * ((w i / θ) * localMult M gens Γ v) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ _ := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hai : 0 < a i
              · simp only [hai, ↓reduceDIte]
                have hnot_c : coordShift (P_pts lam) (g_cent lam) i ∉ Γ.p := by
                  intro hm
                  have h0 := (toFuncField_eq_zero_iff_mem Γ _).mpr hm
                  rw [hcoord_eq i] at h0
                  exact hXi_not i hai ((toFuncField_eq_zero_iff_mem Γ _).mp h0)
                have hbi := hbd_all i hnot_c
                rw [hcoord_eq i] at hbi
                exact mul_le_mul_of_nonneg_left hbi (Nat.cast_nonneg _)
              · have hai0 : a i = 0 := by omega
                simp [hai0]
      have hsum_eq :
          ∑ i : Fin m, (a i) • (projEmbed Γ v (Γ.toFuncField
            (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))).orderTop =
          ∑ i : Fin m, (((a i *
            (if h : 0 < a i then
              zeroOrd Γ v (Γ.toFuncField
                (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))
            else 0) : ℕ) : ℤ) : WithTop ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hai : 0 < a i
        · simp only [hai, ↓reduceDIte]
          have hne : Γ.toFuncField (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))) ≠ 0 :=
            mt (toFuncField_eq_zero_iff_mem Γ _).mp (hXi_not i hai)
          have hnn := isAffinePlace_orderTop_nonneg Γ haff
            (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)))
          rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at hnn ⊢
          have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField
              (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)))) :=
            WithTop.coe_le_coe.mp hnn
          have hz : (zeroOrd Γ v (Γ.toFuncField
              (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)))) : ℤ) =
              placeOrder Γ v (Γ.toFuncField
                (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i)))) :=
            Int.toNat_of_nonneg hord_nn
          rw [Nat.cast_mul, hz, ← WithTop.coe_nsmul, nsmul_eq_mul]
        · have hai0 : a i = 0 := by omega
          simp [hai0]
      rw [hsum_eq, ← WithTop.coe_sum, WithTop.coe_le_coe]
      have hceil_le : (Nat.ceil (M_ord * localMult M gens Γ v) : ℤ) ≤
          ∑ i : Fin m, ((a i *
            (if h : 0 < a i then
              zeroOrd Γ v (Γ.toFuncField
                (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))
            else 0) : ℕ) : ℤ) := by
        have hnat : Nat.ceil (M_ord * localMult M gens Γ v) ≤
            ∑ i : Fin m, a i *
              (if h : 0 < a i then
                zeroOrd Γ v (Γ.toFuncField
                  (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c i))))
              else 0) := by
          refine Nat.ceil_le.mpr ?_
          refine hterm_ge_real.trans_eq ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        exact_mod_cast hnat
      exact hceil_le
  have hf_ne : Γ.toFuncField (affToEll A_c B_c m f) ≠ 0 :=
    mt (toFuncField_eq_zero_iff_mem Γ _).mp hf_not
  have hf_nn := isAffinePlace_orderTop_nonneg Γ haff (affToEll A_c B_c m f)
  rw [projEmbed_orderTop_eq_placeOrder Γ v hf_ne] at hf_nn hceil_bound
  have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField (affToEll A_c B_c m f)) :=
    WithTop.coe_le_coe.mp hf_nn
  have hz_eq : (zeroOrd Γ v (Γ.toFuncField (affToEll A_c B_c m f)) : ℤ) =
      placeOrder Γ v (Γ.toFuncField (affToEll A_c B_c m f)) := Int.toNat_of_nonneg hord_nn
  have hle_int : (Nat.ceil (M_ord * localMult M gens Γ v) : ℤ) ≤
      (zeroOrd Γ v (Γ.toFuncField (affToEll A_c B_c m f)) : ℤ) := by
    rw [hz_eq]; exact WithTop.coe_le_coe.mp hceil_bound
  have hle_real : (Nat.ceil (M_ord * localMult M gens Γ v) : ℝ) ≤
      (zeroOrd Γ v (Γ.toFuncField (affToEll A_c B_c m f)) : ℝ) := by exact_mod_cast hle_int
  exact (Nat.le_ceil _).trans hle_real

/-- **Step 2 (Pure-Affine Derivative Vanishing on `Γ`):**
If `curveWeightedDegree Γ (P.w₀ : ℝ) w < (1 + σ) * H_sum` and `F_N ∈ affSectionSubmodule w N₀`
vanishes to `(w / θ)`-weighted order `≥ (1 + 3 * σ) * N₀` at all `P_pts lam`, then for EVERY
`γ : Fin P.m → ℕ` with `∑ i, (w i / θ) * γ i ≤ τ_aff * N₀` (for any `0 < τ_aff ≤ 2 * σ`),
we have `pderivIterAff γ F_N ∈ affCurvePrime Γ`. -/
theorem affine_deriv_vanishes_on_curve
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP_inj : Function.Injective P_pts)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ) (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hx_const : IsConstOnCurve Γ)
    (hlt : curveWeightedDegree Γ (P.w₀ : ℝ) w <
      (1 + (nonCircularSigma P : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v))
    {N₀ τ_aff : ℝ} (hN₀ : 0 < N₀) (hτ_le : τ_aff ≤ 2 * (nonCircularSigma P : ℝ))
    {F_N : MvPolynomial (Fin P.m) ℂ} (hF_mem : F_N ∈ affSectionSubmodule w N₀)
    (hF_van : ∀ (lam : Fin P.K) (a : Fin P.m → ℕ),
      ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (a i : ℝ) < (1 + 3 * (nonCircularSigma P : ℝ)) * N₀ →
        MvPolynomial.eval ((P_pts lam).c) (pderivIterAff a F_N) = 0)
    (γ : Fin P.m → ℕ) (hγ : ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ) ≤ τ_aff * N₀) :
    pderivIterAff γ F_N ∈ affCurvePrime Γ := by
  by_contra hnot
  set σ : ℝ := (nonCircularSigma P : ℝ)
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  have hd_nn : 0 ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  have hG_mem : pderivIterAff γ F_N ∈ affSectionSubmodule w N₀ :=
    pderivIterAff_mem_affSectionSubmodule (fun i => (hw i).le) γ hF_mem
  have hG_pol : InPolarSectionSpace (P.w₀ : ℝ) w N₀ (affToEll A_c B_c P.m (pderivIterAff γ F_N)) :=
    affToEll_inPolarSectionSpace hG_mem
  have hM_ord_nn : 0 ≤ (1 + 3 * σ - τ_aff) * N₀ := by
    have h1 : 1 + σ ≤ 1 + 3 * σ - τ_aff := by linarith
    have h2 : 0 < 1 + σ := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  have hsum_le :
      ((1 + 3 * σ - τ_aff) * N₀) * H_sum ≤
        ∑ v ∈ S_cent, (zeroOrd Γ v (Γ.toFuncField (affToEll A_c B_c P.m (pderivIterAff γ F_N))) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv
    refine affine_orderTop_ge_of_vanishing P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
      d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hx_const hv_over
      hM_ord_nn ?_ hnot
    intro a ha
    rw [← pderivIterAff_add_idx]
    apply hF_van lam (a + γ)
    have hsum_add : ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * ((a + γ) i : ℝ) =
        (∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (a i : ℝ)) +
        (∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Nat.cast_add]; ring
    linarith
  have hzp := concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw hN₀.le S_cent
    hG_pol hnot hsum_le
  have h1 : (1 + σ) * N₀ * H_sum ≤ N₀ * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
    have hle : (1 + σ) * N₀ * H_sum ≤ ((1 + 3 * σ - τ_aff) * N₀) * H_sum := by
      nlinarith [mul_pos hN₀ hH_pos]
    exact hle.trans hzp
  have h2 : (1 + σ) * H_sum ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w := by
    nlinarith
  linarith

end AffineAuxPoly

/-! ### Part 3: Pure-Affine Jacobian-Augmented Smooth Prime Chain in `MvPolynomial (Fin m) ℂ` -/

section AffineSmoothChain

variable {m : ℕ}

/-- Ring-level Jacobian matrix of `g : Fin n → MvPolynomial (Fin m) ℂ`. -/
def affRingJacobian {n : ℕ} (g : Fin n → MvPolynomial (Fin m) ℂ) :
    Matrix (Fin n) (Fin m) (MvPolynomial (Fin m) ℂ) :=
  Matrix.of fun r j => MvPolynomial.pderiv j (g r)

/-- The `k`-th Jacobian ideal in `MvPolynomial (Fin m) ℂ`, generated by all `k × k` minors
of `affRingJacobian g`. -/
def affJacobianIdeal {n : ℕ} (g : Fin n → MvPolynomial (Fin m) ℂ) (k : ℕ) :
    Ideal (MvPolynomial (Fin m) ℂ) :=
  Ideal.span {d | ∃ (row : Fin k → Fin n) (col : Fin k → Fin m),
    d = ((affRingJacobian g).submatrix row col).det}

/-- One step of the pure-affine derivation-vanishing chain:
`Z ↦ Z ⊔ ⟨∂_i f | f ∈ Z, i : Fin m⟩`. -/
def affDerivStep (Z : Ideal (MvPolynomial (Fin m) ℂ)) : Ideal (MvPolynomial (Fin m) ℂ) :=
  Z ⊔ Ideal.span {h | ∃ (i : Fin m) (f : MvPolynomial (Fin m) ℂ), f ∈ Z ∧ h = MvPolynomial.pderiv i f}

lemma affJacobianIdeal_le_prime_iff_finrank_lt {n : ℕ}
    (g : Fin n → MvPolynomial (Fin m) ℂ) (k : ℕ)
    (q : Ideal (MvPolynomial (Fin m) ℂ)) [q.IsPrime] :
    affJacobianIdeal g k ≤ q ↔
      Module.finrank (FractionRing (MvPolynomial (Fin m) ℂ ⧸ q))
        (Submodule.span (FractionRing (MvPolynomial (Fin m) ℂ ⧸ q))
          (Set.range ((affRingJacobian g).map
            ((algebraMap (MvPolynomial (Fin m) ℂ ⧸ q)
              (FractionRing (MvPolynomial (Fin m) ℂ ⧸ q))).comp (Ideal.Quotient.mk q))))) < k := by
  let toK : MvPolynomial (Fin m) ℂ →+* FractionRing (MvPolynomial (Fin m) ℂ ⧸ q) :=
    (algebraMap (MvPolynomial (Fin m) ℂ ⧸ q) _).comp (Ideal.Quotient.mk q)
  have hker : ∀ r : MvPolynomial (Fin m) ℂ, toK r = 0 ↔ r ∈ q := fun r => by
    constructor
    · intro h0
      have hmk : Ideal.Quotient.mk q r = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin m) ℂ ⧸ q)
          (FractionRing (MvPolynomial (Fin m) ℂ ⧸ q)) (by
          change algebraMap (MvPolynomial (Fin m) ℂ ⧸ q) _ (Ideal.Quotient.mk q r) =
            algebraMap (MvPolynomial (Fin m) ℂ ⧸ q) _ 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    · intro hr; simp [toK, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  rw [← not_le, ← exists_minor_ne_zero_iff_finrank_ge]
  unfold affJacobianIdeal
  rw [Ideal.span_le]
  have hsubmap : ∀ (row : Fin k → Fin n) (col : Fin k → Fin m),
      ((affRingJacobian g).map toK).submatrix row col =
        ((affRingJacobian g).submatrix row col).map toK := fun _ _ => rfl
  constructor
  · intro hle ⟨row, col, hdet⟩
    apply hdet
    have hmem : ((affRingJacobian g).submatrix row col).det ∈ q := hle ⟨row, col, rfl⟩
    have hmap : (((affRingJacobian g).map toK).submatrix row col).det =
        toK (((affRingJacobian g).submatrix row col).det) := by
      rw [hsubmap]; exact (RingHom.map_det toK _).symm
    rw [hmap]
    exact (hker _).mpr hmem
  · intro hnot
    push Not at hnot
    rintro _ ⟨row, col, rfl⟩
    change ((affRingJacobian g).submatrix row col).det ∈ q
    rw [← hker]
    have hmap : (((affRingJacobian g).map toK).submatrix row col).det =
        toK (((affRingJacobian g).submatrix row col).det) := by
      rw [hsubmap]; exact (RingHom.map_det toK _).symm
    rw [← hmap]
    exact hnot row col

lemma ringKrullDim_mvPolynomial_complex (m : ℕ) :
    ringKrullDim (MvPolynomial (Fin m) ℂ) = (m : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

lemma aff_prime_height_add_noether_dim_le {Z : Ideal (MvPolynomial (Fin m) ℂ)} [Z.IsPrime]
    {s : ℕ} (φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ ⧸ Z))
    (hφ_inj : Function.Injective φ) (hφ_int : φ.toRingHom.IsIntegral) :
    Z.height.toNat + s ≤ m := by
  let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin m) ℂ ⧸ Z) := φ.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin m) ℂ ⧸ Z) := ⟨hφ_int⟩
  let P : Fin (s + 1) → Ideal (MvPolynomial (Fin s) ℂ) := fun j =>
    Ideal.span {f | ∃ i : Fin s, i.val < j.val ∧ f = MvPolynomial.X i}
  have hP_prime : ∀ j : Fin (s + 1), (P j).IsPrime := by
    intro j
    let ev : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
      MvPolynomial.aeval fun i : Fin s => if i.val < j.val then 0 else MvPolynomial.X i
    have hP_ker : P j = RingHom.ker ev.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; simp [RingHom.mem_ker, ev, hi]
      · intro f hf
        rw [RingHom.mem_ker] at hf
        have hdiff : ∀ p : MvPolynomial (Fin s) ℂ, p - ev p ∈ P j := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => simp [ev]
          | add a b ha hb => rw [map_add, add_sub_add_comm]; exact (P j).add_mem ha hb
          | mul_X a i ha =>
            rw [map_mul]
            have hXi : MvPolynomial.X i - ev (MvPolynomial.X i) ∈ P j := by
              by_cases hi : i.val < j.val
              · simp only [ev, MvPolynomial.aeval_X, hi, ↓reduceIte, sub_zero]
                exact Ideal.subset_span ⟨i, hi, rfl⟩
              · simp [ev, hi]
            have hdecomp : a * MvPolynomial.X i - ev a * ev (MvPolynomial.X i) =
                (a - ev a) * MvPolynomial.X i + ev a * (MvPolynomial.X i - ev (MvPolynomial.X i)) := by ring
            rw [hdecomp]
            exact (P j).add_mem ((P j).mul_mem_right _ ha) ((P j).mul_mem_left _ hXi)
        have hsub := hdiff f
        change f - ev.toRingHom f ∈ P j at hsub
        rw [hf, sub_zero] at hsub; exact hsub
    rw [hP_ker]; exact RingHom.ker_isPrime ev.toRingHom
  have hP_lt : ∀ j : Fin s, P j.castSucc < P j.succ := by
    intro j
    refine lt_of_le_of_ne (Ideal.span_mono ?_) ?_
    · rintro f ⟨i, hi, rfl⟩
      exact ⟨i, by simp only [Fin.val_castSucc, Fin.val_succ] at hi ⊢; omega, rfl⟩
    · intro heq
      have hmem : MvPolynomial.X j ∈ P j.castSucc := by
        rw [heq]; exact Ideal.subset_span ⟨j, by simp, rfl⟩
      let evj : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ :=
        MvPolynomial.aeval fun i : Fin s => if i = j then (1 : ℂ) else 0
      have hker_le : P j.castSucc ≤ RingHom.ker evj.toRingHom := by
        rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
        have hne : i ≠ j := fun h => by subst h; simp at hi
        simp [RingHom.mem_ker, evj, hne]
      have h0 : evj (MvPolynomial.X j) = 0 := hker_le hmem
      simp [evj] at h0
  have hlift : ∀ k : ℕ, (hk : k ≤ s) →
      ∃ Q : Ideal (MvPolynomial (Fin m) ℂ ⧸ Z),
        Q.IsPrime ∧ Q.comap φ.toRingHom = P ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        Z.height + (k : ℕ∞) ≤ (Q.comap (Ideal.Quotient.mk Z)).height := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⊥, Ideal.isPrime_bot, ?_, ?_⟩
      · apply le_antisymm
        · intro x hx
          have hx0 : φ x = 0 := Ideal.mem_bot.mp hx
          rw [hφ_inj (hx0.trans (map_zero φ).symm)]; exact (P 0).zero_mem
        · rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact absurd hi (Nat.not_lt_zero _)
      · have hcomap : (⊥ : Ideal (MvPolynomial (Fin m) ℂ ⧸ Z)).comap (Ideal.Quotient.mk Z) = Z := by
          ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
        rw [hcomap]; simp
    | succ k ih =>
      intro hk
      obtain ⟨Q, hQ_prime, hQ_comap, hQ_ht⟩ := ih (Nat.le_of_succ_le hk)
      have hPk_lt : P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ <
          P ⟨k + 1, Nat.lt_succ_of_le hk⟩ := hP_lt ⟨k, hk⟩
      have _ : (P ⟨k + 1, Nat.lt_succ_of_le hk⟩).IsPrime := hP_prime ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hle_P : Q.comap φ.toRingHom ≤ P ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
        rw [hQ_comap]; exact hPk_lt.le
      obtain ⟨Q', hQ'_le, hQ'_prime, hQ'_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (P ⟨k + 1, Nat.lt_succ_of_le hk⟩) Q hle_P
      have hQ_lt_Q' : Q < Q' := by
        refine lt_of_le_of_ne hQ'_le fun heq => ?_
        have h1 : Q'.comap φ.toRingHom = P ⟨k + 1, Nat.lt_succ_of_le hk⟩ := hQ'_over
        rw [← heq, hQ_comap] at h1; exact hPk_lt.ne h1
      have hcomap_lt : Q.comap (Ideal.Quotient.mk Z) < Q'.comap (Ideal.Quotient.mk Z) := by
        refine lt_of_le_of_ne (Ideal.comap_mono hQ'_le) fun heq => hQ_lt_Q'.ne ?_
        ext y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; exact SetLike.ext_iff.mp heq x
      have _ : (Q.comap (Ideal.Quotient.mk Z)).IsPrime := Ideal.IsPrime.comap _
      have _ : (Q'.comap (Ideal.Quotient.mk Z)).IsPrime := Ideal.IsPrime.comap _
      have hstep : (Q.comap (Ideal.Quotient.mk Z)).height + 1 ≤
          (Q'.comap (Ideal.Quotient.mk Z)).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hcomap_lt
      refine ⟨Q', hQ'_prime, hQ'_over, ?_⟩
      calc Z.height + ((k + 1 : ℕ) : ℕ∞)
          = (Z.height + (k : ℕ∞)) + 1 := by push_cast; ring
        _ ≤ (Q.comap (Ideal.Quotient.mk Z)).height + 1 := add_le_add hQ_ht le_rfl
        _ ≤ (Q'.comap (Ideal.Quotient.mk Z)).height := hstep
  obtain ⟨Qs, hQs_prime, _, hQs_ht⟩ := hlift s le_rfl
  have _ : (Qs.comap (Ideal.Quotient.mk Z)).IsPrime := Ideal.IsPrime.comap _
  have hQs_le : ((Qs.comap (Ideal.Quotient.mk Z)).height : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := by
    rw [← ringKrullDim_mvPolynomial_complex m]
    exact Ideal.height_le_ringKrullDim_of_isPrime (I := Qs.comap (Ideal.Quotient.mk Z))
  have hsum : Z.height + (s : ℕ∞) ≤ (m : ℕ∞) := hQs_ht.trans (WithBot.coe_le_coe.mp hQs_le)
  cases hZ : Z.height with
  | top => rw [hZ] at hsum; simp at hsum
  | coe n =>
    rw [hZ] at hsum
    simp only [ENat.toNat_natCast]
    exact_mod_cast hsum

/-- Extend a `ℂ`-derivation `D : Derivation ℂ (MvPolynomial (Fin m) ℂ) K_Z` vanishing on `Z`
to `Derivation ℂ K_Z K_Z`. -/
private def extendAffDerivToFrac {Z : Ideal (MvPolynomial (Fin m) ℂ)} [Z.IsPrime]
    (D : Derivation ℂ (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)))
    (hDZ : ∀ f ∈ Z, D f = 0) :
    Derivation ℂ (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z))
      (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)) :=
  let dC_fun : (MvPolynomial (Fin m) ℂ ⧸ Z) → FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z) :=
    Quotient.lift D fun a b hab => by
      have hq : Ideal.Quotient.mk Z a = Ideal.Quotient.mk Z b := Quotient.sound hab
      have h0 : D (a - b) = 0 := hDZ (a - b) (Ideal.Quotient.eq.mp hq)
      rw [map_sub] at h0; exact sub_eq_zero.mp h0
  let D_C : Derivation ℂ (MvPolynomial (Fin m) ℂ ⧸ Z) (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)) :=
    { toFun := dC_fun
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add D a b
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact D.map_smul c a
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change D (a * b) = (Ideal.Quotient.mk Z a) • D b + (Ideal.Quotient.mk Z b) • D a
        rw [D.leibniz, Algebra.smul_def a (D b), Algebra.smul_def b (D a),
          Algebra.smul_def (Ideal.Quotient.mk Z a) (D b),
          Algebra.smul_def (Ideal.Quotient.mk Z b) (D a)]
        rfl }
  extendDerivToFracDomain D_C

private lemma extendAffDerivToFrac_apply {Z : Ideal (MvPolynomial (Fin m) ℂ)} [Z.IsPrime]
    (D : Derivation ℂ (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ ⧸ Z)))
    (hDZ : ∀ f ∈ Z, D f = 0) (r : MvPolynomial (Fin m) ℂ) :
    extendAffDerivToFrac D hDZ
      (algebraMap (MvPolynomial (Fin m) ℂ ⧸ Z) _ (Ideal.Quotient.mk Z r)) = D r :=
  extendDerivToFracDomain_apply _ (Ideal.Quotient.mk Z r)

/-- **Characteristic-0 Generic Smoothness in `MvPolynomial (Fin m) ℂ`:**
For any nonzero prime `Z` of `MvPolynomial (Fin m) ℂ` generated by `g`,
`¬ (affJacobianIdeal g Z.height.toNat ≤ Z)`. -/
theorem not_affJacobianIdeal_le_prime
    {Z : Ideal (MvPolynomial (Fin m) ℂ)} [Z.IsPrime] (_hZ_ne_bot : Z ≠ ⊥)
    {n : ℕ} (g : Fin n → MvPolynomial (Fin m) ℂ) (hg : Ideal.span (Set.range g) = Z) :
    ¬ (affJacobianIdeal g Z.height.toNat ≤ Z) := by
  let R := MvPolynomial (Fin m) ℂ
  let C_Z := R ⧸ Z
  let K_Z := FractionRing C_Z
  let toK : R →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ C_Z K_Z).comp (Ideal.Quotient.mkₐ ℂ Z)
  rw [affJacobianIdeal_le_prime_iff_finrank_lt g Z.height.toNat Z, not_lt]
  have _ : Algebra.FiniteType ℂ C_Z :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Z) Ideal.Quotient.mk_surjective
  obtain ⟨s, φ, hφ_inj, hφ_int⟩ := _root_.exists_integral_inj_algHom_of_fg ℂ C_Z
  have hdim_bound : Z.height.toNat + s ≤ m := aff_prime_height_add_noether_dim_le φ hφ_inj hφ_int
  let J_Z : Matrix (Fin n) (Fin m) K_Z := (affRingJacobian g).map toK.toRingHom
  let W : Submodule K_Z (Fin m → K_Z) := Submodule.span K_Z (Set.range J_Z)
  let T : (Fin m → K_Z) →ₗ[K_Z] (Fin n → K_Z) := J_Z.mulVecLin
  have hker_dim : Module.finrank K_Z (LinearMap.ker T) + Module.finrank K_Z W = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    have hrank_eq : Module.finrank K_Z (LinearMap.range T) = Module.finrank K_Z W := by
      have h1 : Module.finrank K_Z (LinearMap.range T) = J_Z.rank := rfl
      have h2 : Module.finrank K_Z W = J_Zᵀ.rank := by
        change Module.finrank K_Z (Submodule.span K_Z (Set.range J_Z)) =
          Module.finrank K_Z (LinearMap.range J_Zᵀ.mulVecLin)
        rw [Matrix.range_mulVecLin]; rfl
      rw [h1, h2, Matrix.rank_transpose]
    rw [hrank_eq, Module.finrank_fin_fun] at hrn
    omega
  let mkDeriv : (Fin m → K_Z) → Derivation ℂ R K_Z := fun v =>
    { toFun := fun f => ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f)
      map_add' := fun f₁ f₂ => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        change ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i (c • f)) =
          c • ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f)
        rw [Algebra.smul_def c (∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(MvPolynomial.pderiv i).map_smul, map_smul, Algebra.smul_def]
        ring
      map_one_eq_zero' := by simp
      leibniz' := fun f₁ f₂ => by
        change ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i (f₁ * f₂)) =
          f₁ • (∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f₂)) +
          f₂ • (∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f₁))
        rw [Algebra.smul_def f₁, Algebra.smul_def f₂]
        change ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i (f₁ * f₂)) =
          toK f₁ * (∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f₂)) +
          toK f₂ * (∑ i : Fin m, v i * toK (MvPolynomial.pderiv i f₁))
        simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring }
  have hker_van : ∀ v ∈ LinearMap.ker T, ∀ f ∈ Z, mkDeriv v f = 0 := by
    intro v hv f hf
    rw [← hg] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨r, rfl⟩
      have hr0 := congrFun (LinearMap.mem_ker.mp hv) r
      simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, J_Z, affRingJacobian,
        Matrix.map_apply, Matrix.of_apply] at hr0
      change ∑ i : Fin m, v i * toK (MvPolynomial.pderiv i (g r)) = 0
      simpa [mul_comm] using hr0
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a ha_mem ha
      rw [smul_eq_mul, (mkDeriv v).leibniz, ha, smul_zero, zero_add]
      have ha0 : algebraMap R K_Z a = 0 := by
        change algebraMap C_Z K_Z (Ideal.Quotient.mk Z a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hg ▸ ha_mem), map_zero]
      rw [Algebra.smul_def a, ha0, zero_mul]
  let ι : MvPolynomial (Fin s) ℂ →ₐ[ℂ] K_Z := (IsScalarTower.toAlgHom ℂ C_Z K_Z).comp φ
  have hι_inj : Function.Injective ι := (IsFractionRing.injective C_Z K_Z).comp hφ_inj
  have halg_K : ∀ u : K_Z, ∃ P : Polynomial (MvPolynomial (Fin s) ℂ), P ≠ 0 ∧
      Polynomial.eval₂ ι.toRingHom u P = 0 :=
    fun u => exists_annihilating_poly_of_isIntegral_frac φ.toRingHom hφ_inj hφ_int u
  let Ψ : LinearMap.ker T →ₗ[K_Z] (Fin s → K_Z) :=
    { toFun := fun v i => extendAffDerivToFrac (mkDeriv v.1) (hker_van v.1 v.2) (ι (MvPolynomial.X i))
      map_add' := fun u v => by
        ext i
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
        have hi : ι (MvPolynomial.X i) = algebraMap C_Z K_Z (Ideal.Quotient.mk Z r) := by
          change algebraMap C_Z K_Z (φ (MvPolynomial.X i)) = _; rw [hr]
        simp only [Pi.add_apply]
        rw [hi, extendAffDerivToFrac_apply, extendAffDerivToFrac_apply, extendAffDerivToFrac_apply]
        change ∑ j : Fin m, (u.1 + v.1) j * toK (MvPolynomial.pderiv j r) =
          (∑ j : Fin m, u.1 j * toK (MvPolynomial.pderiv j r)) +
          (∑ j : Fin m, v.1 j * toK (MvPolynomial.pderiv j r))
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext i
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
        have hi : ι (MvPolynomial.X i) = algebraMap C_Z K_Z (Ideal.Quotient.mk Z r) := by
          change algebraMap C_Z K_Z (φ (MvPolynomial.X i)) = _; rw [hr]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hi, extendAffDerivToFrac_apply, extendAffDerivToFrac_apply]
        change ∑ j : Fin m, (c • u.1) j * toK (MvPolynomial.pderiv j r) =
          c * ∑ j : Fin m, u.1 j * toK (MvPolynomial.pderiv j r)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, mul_assoc] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hD_zero : extendAffDerivToFrac (mkDeriv v.1) (hker_van v.1 v.2) = 0 :=
      derivation_eq_zero_of_vanish_on_transcendence_basis ι hι_inj halg_K _
        (fun i => congrFun hv i)
    have hmk_zero : ∀ r : R, mkDeriv v.1 r = 0 := fun r => by
      rw [← extendAffDerivToFrac_apply (mkDeriv v.1) (hker_van v.1 v.2) r, hD_zero]; rfl
    apply Subtype.ext
    ext i
    have hXi : ∑ k : Fin m, v.1 k * toK (MvPolynomial.pderiv k (MvPolynomial.X i)) = 0 :=
      hmk_zero (MvPolynomial.X i)
    rw [Finset.sum_eq_single i] at hXi
    · rw [MvPolynomial.pderiv_X, Pi.single_eq_same, map_one, mul_one] at hXi; exact hXi
    · intro k _ hki; rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hki.symm, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hker_le_s : Module.finrank K_Z (LinearMap.ker T) ≤ s := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    simpa [Module.finrank_fin_fun] using hle
  change Z.height.toNat ≤ Module.finrank K_Z W
  omega

/-- Pure-affine Jacobian matrix of `g : Fin n → MvPolynomial (Fin m) ℂ` evaluated in `Γ.FuncField`. -/
def affCurveJacobian {A_c B_c : ℂ} (Γ : ConcreteCurveModel A_c B_c m) {n : ℕ}
    (g : Fin n → MvPolynomial (Fin m) ℂ) : Matrix (Fin n) (Fin m) Γ.FuncField :=
  (affRingJacobian g).map (Γ.toFuncField.comp (affToEll A_c B_c m)).toRingHom

/-- `Γ.toFuncField ∘ affToEll` induces a field embedding
`FractionRing (MvPolynomial (Fin m) ℂ ⧸ affCurvePrime Γ) →+* Γ.FuncField`, preserving matrix rank. -/
private lemma affCurveJacobian_finrank_eq {A_c B_c : ℂ} (Γ : ConcreteCurveModel A_c B_c m) {n : ℕ}
    (g : Fin n → MvPolynomial (Fin m) ℂ) :
    Module.finrank Γ.FuncField
      (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) =
    Module.finrank (FractionRing (MvPolynomial (Fin m) ℂ ⧸ affCurvePrime Γ))
      (Submodule.span (FractionRing (MvPolynomial (Fin m) ℂ ⧸ affCurvePrime Γ))
        (Set.range ((affRingJacobian g).map
          ((algebraMap (MvPolynomial (Fin m) ℂ ⧸ affCurvePrime Γ)
            (FractionRing (MvPolynomial (Fin m) ℂ ⧸ affCurvePrime Γ))).comp
              (Ideal.Quotient.mk (affCurvePrime Γ)))))) := by
  let q := affCurvePrime Γ
  let C_q := MvPolynomial (Fin m) ℂ ⧸ q
  let K_q := FractionRing C_q
  let toK_q : MvPolynomial (Fin m) ℂ →+* K_q :=
    (algebraMap C_q K_q).comp (Ideal.Quotient.mk q)
  let toF : MvPolynomial (Fin m) ℂ →+* Γ.FuncField :=
    (Γ.toFuncField.comp (affToEll A_c B_c m)).toRingHom
  have hker_q : ∀ r ∈ q, toF r = 0 := fun r hr =>
    (toFuncField_eq_zero_iff_mem Γ _).mpr hr
  let liftC : C_q →+* Γ.FuncField := Ideal.Quotient.lift q toF hker_q
  have hliftC_inj : Function.Injective liftC := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change toF r = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((toFuncField_eq_zero_iff_mem Γ _).mp hx)
  let emb : K_q →+* Γ.FuncField := IsFractionRing.lift (K := K_q) hliftC_inj
  have hemb_comp : emb.comp toK_q = toF := by
    refine RingHom.ext fun r => ?_
    change IsFractionRing.lift (K := K_q) hliftC_inj (algebraMap C_q K_q (Ideal.Quotient.mk q r)) = toF r
    rw [IsFractionRing.lift_algebraMap hliftC_inj]
    rfl
  have hmat : affCurveJacobian Γ g = ((affRingJacobian g).map toK_q).map emb := by
    ext r j
    change toF (affRingJacobian g r j) = emb (toK_q (affRingJacobian g r j))
    rw [← hemb_comp]; rfl
  apply le_antisymm
  · set k := Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)))
    obtain ⟨row, col, hdet⟩ := (exists_minor_ne_zero_iff_finrank_ge (affCurveJacobian Γ g)).mpr (le_refl k)
    refine (exists_minor_ne_zero_iff_finrank_ge ((affRingJacobian g).map toK_q)).mp ⟨row, col, ?_⟩
    intro h0
    apply hdet
    have hsub : (affCurveJacobian Γ g).submatrix row col =
        (((affRingJacobian g).map toK_q).submatrix row col).map emb := by
      rw [hmat]; rfl
    rw [hsub]
    change (emb.mapMatrix (((affRingJacobian g).map toK_q).submatrix row col)).det = 0
    rw [← RingHom.map_det emb, h0, map_zero]
  · set k := Module.finrank K_q (Submodule.span K_q (Set.range ((affRingJacobian g).map toK_q)))
    obtain ⟨row, col, hdet⟩ := (exists_minor_ne_zero_iff_finrank_ge ((affRingJacobian g).map toK_q)).mpr (le_refl k)
    refine (exists_minor_ne_zero_iff_finrank_ge (affCurveJacobian Γ g)).mp ⟨row, col, ?_⟩
    have hsub : (affCurveJacobian Γ g).submatrix row col =
        (((affRingJacobian g).map toK_q).submatrix row col).map emb := by
      rw [hmat]; rfl
    rw [hsub]
    change (emb.mapMatrix (((affRingJacobian g).map toK_q).submatrix row col)).det ≠ 0
    rw [← RingHom.map_det emb]
    exact (_root_.map_ne_zero emb).mpr hdet

/-- **Part 3 Main Theorem — Pure-Affine Jacobian-Augmented Smooth Prime Chain
(`aff_smooth_prime_chain_exists`):**
Given `Γ : ConcreteCurveModel A_c B_c m` and a nonzero `F_N ∈ affCurvePrime Γ`, constructs a
prime ideal `Z ≤ affCurvePrime Γ` containing `F_N` with `1 ≤ Z.height.toNat ≤ m`,
`affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ)`, and finite generators `g` of `Z`
such that `Z.height.toNat ≤ finrank Γ.FuncField (span (range (affCurveJacobian Γ g)))`
(hence rowspace `≠ ⊥` unconditionally!). -/
theorem aff_smooth_prime_chain_exists {A_c B_c : ℂ}
    (Γ : ConcreteCurveModel A_c B_c m)
    {F_N : MvPolynomial (Fin m) ℂ} (hF_ne : F_N ≠ 0) (hF_mem : F_N ∈ affCurvePrime Γ) :
    ∃ (Z : Ideal (MvPolynomial (Fin m) ℂ)),
      Z.IsPrime ∧ F_N ∈ Z ∧ Z ≤ affCurvePrime Γ ∧
      1 ≤ Z.height.toNat ∧ Z.height.toNat ≤ m ∧
      (affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ)) ∧
      ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin m) ℂ),
        Ideal.span (Set.range g) = Z ∧
        (∀ j : Fin n, g j ∈ affCurvePrime Γ) ∧
        Z.height.toNat ≤
          Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) ∧
        Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) ≠ ⊥ := by
  have hp_ht_le : (affCurvePrime Γ).height ≤ (m : ℕ∞) := by
    have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := affCurvePrime Γ)
    rw [ringKrullDim_mvPolynomial_complex m] at h1
    exact WithBot.coe_le_coe.mp h1
  suffices hstep : ∀ d : ℕ, ∀ Z : Ideal (MvPolynomial (Fin m) ℂ), Z.IsPrime → F_N ∈ Z →
      Z ≤ affCurvePrime Γ → m - Z.height.toNat ≤ d →
      ∃ Z' : Ideal (MvPolynomial (Fin m) ℂ), Z'.IsPrime ∧ F_N ∈ Z' ∧ Z' ≤ affCurvePrime Γ ∧
        1 ≤ Z'.height.toNat ∧ Z'.height.toNat ≤ m ∧
        (affDerivStep Z' ≤ Z' ∨ ¬ (affDerivStep Z' ≤ affCurvePrime Γ)) ∧
        ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin m) ℂ),
          Ideal.span (Set.range g) = Z' ∧
          (∀ j : Fin n, g j ∈ affCurvePrime Γ) ∧
          Z'.height.toNat ≤
            Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) ∧
          Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) ≠ ⊥ by
    obtain ⟨Z₀, hZ₀_min, hZ₀_le⟩ := @Ideal.exists_minimalPrimes_le _ _
      (Ideal.span {F_N}) (affCurvePrime Γ) (affCurvePrime_isPrime Γ)
      ((Ideal.span_singleton_le_iff_mem (affCurvePrime Γ)).mpr hF_mem)
    exact hstep (m - Z₀.height.toNat) Z₀ hZ₀_min.1.1
      (hZ₀_min.1.2 (Ideal.subset_span (Set.mem_singleton _))) hZ₀_le le_rfl
  intro d
  induction d with
  | zero =>
    intro Z hZ_prime hF_Z hZ_le hd0
    have _ : Z.IsPrime := hZ_prime
    have hZ_ne_bot : Z ≠ ⊥ := fun h => hF_ne (Ideal.mem_bot.mp (h ▸ hF_Z))
    have hZ_ht_le : Z.height ≤ (m : ℕ∞) := (Ideal.height_mono hZ_le).trans hp_ht_le
    have hZ_ht_ne_top : Z.height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hZ_ht_le
    have hZ_ht_pos : 1 ≤ Z.height := by
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hZ_ne_bot)
    have hZ_toNat_pos : 1 ≤ Z.height.toNat := by
      cases h : Z.height with
      | top => exact absurd h hZ_ht_ne_top
      | coe k => rw [h] at hZ_ht_pos; simp only [ENat.toNat_natCast]; exact_mod_cast hZ_ht_pos
    have hZ_toNat_le : Z.height.toNat ≤ m := by
      cases h : Z.height with
      | top => exact absurd h hZ_ht_ne_top
      | coe k => rw [h] at hZ_ht_le; simp only [ENat.toNat_natCast]; exact_mod_cast hZ_ht_le
    have hZ_eq_p : Z = affCurvePrime Γ := by
      by_contra hne
      have hlt : Z < affCurvePrime Γ := lt_of_le_of_ne hZ_le hne
      have _ : (affCurvePrime Γ).FiniteHeight :=
        ⟨Or.inr (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hp_ht_le)⟩
      have hlt_h : Z.height < (affCurvePrime Γ).height :=
        Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
      have hZ_m : Z.height.toNat = m := by omega
      have hZ_eq_m : Z.height = (m : ℕ∞) := by rw [← ENat.natCast_toNat hZ_ht_ne_top, hZ_m]
      rw [hZ_eq_m] at hlt_h
      exact not_lt_of_ge hp_ht_le hlt_h
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian Z
    let e := S.equivFin
    let g : Fin S.card → MvPolynomial (Fin m) ℂ := fun j => (e.symm j).1
    have hrange : Set.range g = (S : Set (MvPolynomial (Fin m) ℂ)) := by
      ext x; simp only [Set.mem_range, g]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    have hg_span : Ideal.span (Set.range g) = Z := by rw [hrange]; exact hS
    have hnot_jac : ¬ (affJacobianIdeal g Z.height.toNat ≤ affCurvePrime Γ) := by
      rw [← hZ_eq_p]
      exact not_affJacobianIdeal_le_prime hZ_ne_bot g hg_span
    have hrank_ge : Z.height.toNat ≤
        Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) := by
      rw [affCurveJacobian_finrank_eq Γ g]
      have hiff := affJacobianIdeal_le_prime_iff_finrank_lt g Z.height.toNat (affCurvePrime Γ)
      exact not_lt.mp fun h => hnot_jac (hiff.mpr h)
    have hW_ne : Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hrank_ge; omega
    refine ⟨Z, hZ_prime, hF_Z, hZ_le, hZ_toNat_pos, hZ_toNat_le, ?_, S.card, g, hg_span,
      fun j => hZ_le (hS ▸ Ideal.subset_span (e.symm j).2), hrank_ge, hW_ne⟩
    by_cases hder : affDerivStep Z ≤ affCurvePrime Γ
    · left; rw [hZ_eq_p] at hder ⊢; exact hder
    · right; exact hder
  | succ d ih =>
    intro Z hZ_prime hF_Z hZ_le hd
    have _ : Z.IsPrime := hZ_prime
    have hZ_ne_bot : Z ≠ ⊥ := fun h => hF_ne (Ideal.mem_bot.mp (h ▸ hF_Z))
    have hZ_ht_le : Z.height ≤ (m : ℕ∞) := (Ideal.height_mono hZ_le).trans hp_ht_le
    have hZ_ht_ne_top : Z.height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hZ_ht_le
    have hZ_ht_pos : 1 ≤ Z.height := by
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hZ_ne_bot)
    have hZ_toNat_pos : 1 ≤ Z.height.toNat := by
      cases h : Z.height with
      | top => exact absurd h hZ_ht_ne_top
      | coe k => rw [h] at hZ_ht_pos; simp only [ENat.toNat_natCast]; exact_mod_cast hZ_ht_pos
    have hZ_toNat_le : Z.height.toNat ≤ m := by
      cases h : Z.height with
      | top => exact absurd h hZ_ht_ne_top
      | coe k => rw [h] at hZ_ht_le; simp only [ENat.toNat_natCast]; exact_mod_cast hZ_ht_le
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian Z
    let e := S.equivFin
    let g : Fin S.card → MvPolynomial (Fin m) ℂ := fun j => (e.symm j).1
    have hrange : Set.range g = (S : Set (MvPolynomial (Fin m) ℂ)) := by
      ext x; simp only [Set.mem_range, g]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    have hg_span : Ideal.span (Set.range g) = Z := by rw [hrange]; exact hS
    by_cases hjac : affJacobianIdeal g Z.height.toNat ≤ affCurvePrime Γ
    · obtain ⟨Z', hZ'_min, hZ'_le⟩ :=
        @Ideal.exists_minimalPrimes_le _ _ (Z ⊔ affJacobianIdeal g Z.height.toNat)
          (affCurvePrime Γ) (affCurvePrime_isPrime Γ) (sup_le hZ_le hjac)
      have _ : Z'.IsPrime := hZ'_min.1.1
      have hZ_le_Z' : Z ≤ Z' := le_sup_left.trans hZ'_min.1.2
      have hZ_lt_Z' : Z < Z' := lt_of_le_of_ne hZ_le_Z' fun heq => by
        have hle' : affJacobianIdeal g Z.height.toNat ≤ Z :=
          le_sup_right.trans (hZ'_min.1.2.trans heq.symm.le)
        exact not_affJacobianIdeal_le_prime hZ_ne_bot g hg_span hle'
      have hZ'_ht_ne_top : Z'.height ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top m) ((Ideal.height_mono hZ'_le).trans hp_ht_le)
      have _ : Z'.FiniteHeight := ⟨Or.inr hZ'_ht_ne_top⟩
      have hht_lt : Z.height < Z'.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hZ_lt_Z'
      have htoNat_lt : Z.height.toNat < Z'.height.toNat := by
        rw [← ENat.natCast_toNat hZ_ht_ne_top, ← ENat.natCast_toNat hZ'_ht_ne_top] at hht_lt
        exact_mod_cast hht_lt
      exact ih Z' hZ'_min.1.1 (hZ_le_Z' hF_Z) hZ'_le (by omega)
    · by_cases hder : affDerivStep Z ≤ affCurvePrime Γ ∧ ¬ (affDerivStep Z ≤ Z)
      · obtain ⟨Z', hZ'_min, hZ'_le⟩ :=
          @Ideal.exists_minimalPrimes_le _ _ (affDerivStep Z)
            (affCurvePrime Γ) (affCurvePrime_isPrime Γ) hder.1
        have _ : Z'.IsPrime := hZ'_min.1.1
        have hZ_le_Z' : Z ≤ Z' := le_sup_left.trans hZ'_min.1.2
        have hZ_lt_Z' : Z < Z' := lt_of_le_of_ne hZ_le_Z' fun heq => hder.2 (heq ▸ hZ'_min.1.2)
        have hZ'_ht_ne_top : Z'.height ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top m) ((Ideal.height_mono hZ'_le).trans hp_ht_le)
        have _ : Z'.FiniteHeight := ⟨Or.inr hZ'_ht_ne_top⟩
        have hht_lt : Z.height < Z'.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hZ_lt_Z'
        have htoNat_lt : Z.height.toNat < Z'.height.toNat := by
          rw [← ENat.natCast_toNat hZ_ht_ne_top, ← ENat.natCast_toNat hZ'_ht_ne_top] at hht_lt
          exact_mod_cast hht_lt
        exact ih Z' hZ'_min.1.1 (hZ_le_Z' hF_Z) hZ'_le (by omega)
      · have hrank_ge : Z.height.toNat ≤
            Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) := by
          rw [affCurveJacobian_finrank_eq Γ g]
          have hiff := affJacobianIdeal_le_prime_iff_finrank_lt g Z.height.toNat (affCurvePrime Γ)
          exact not_lt.mp fun h => hjac (hiff.mpr h)
        have hW_ne : Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hrank_ge; omega
        have hpers : affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ) := by
          by_cases h1 : affDerivStep Z ≤ affCurvePrime Γ
          · left; by_contra h2; exact hder ⟨h1, h2⟩
          · right; exact h1
        exact ⟨Z, hZ_prime, hF_Z, hZ_le, hZ_toNat_pos, hZ_toNat_le, hpers, S.card, g, hg_span,
          fun j => hZ_le (hS ▸ Ideal.subset_span (e.symm j).2), hrank_ge, hW_ne⟩

end AffineSmoothChain

/-! ### Part 4: Pure-Affine Normal-Basis Contradiction & `hfiber_off_line` Closure -/

section AffineNormalBasisAndClosure

/-- Descending-column RREF on `Fin m` (columns ordered `m - 1, ..., 0`). -/
structure IsAffDescRREF {K : Type*} [Field K] {m k : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (piv : Fin k → Fin m) : Prop where
  piv_injective : Function.Injective piv
  pivot_one : ∀ r : Fin k, M r (piv r) = 1
  pivot_col_zero : ∀ r s : Fin k, r ≠ s → M r (piv s) = 0
  left_of_pivot_zero : ∀ r : Fin k, ∀ j : Fin m, piv r < j → M r j = 0

/-- A subset `B ⊆ Fin m` of cardinality `k` is a pure-affine normal basis for `M` if the
corresponding `k` columns of `M` are linearly independent over `K`. -/
def IsAffNormalBasis {K : Type*} [Field K] {m k : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (B : Finset (Fin m)) : Prop :=
  B.card = k ∧ LinearIndependent K (fun b : B => fun r : Fin k => M r b.1)

/-- Every `K`-subspace `W ⊆ (Fin m → K)` (`1 ≤ m`) has a basis in descending-column RREF. -/
theorem exists_affDescRREF_of_submodule {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (W : Submodule K (Fin m → K)) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin m) K) (piv : Fin k → Fin m),
      IsAffDescRREF M piv ∧
      Submodule.span K (Set.range M) = W ∧
      (W ≠ ⊥ → 1 ≤ k) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, M, piv, hRREF, hspan, hne⟩ := exists_descRREF_of_submodule W
  exact ⟨k, M, piv, ⟨hRREF.piv_injective, hRREF.pivot_one, hRREF.pivot_col_zero,
    hRREF.left_of_pivot_zero⟩, hspan, hne⟩

/-- Restricting `SeparatedWeights` from `Fin (m + 1)` to `Fin m` via `Fin.succ`. -/
lemma separatedWeights_restrict_aff {m : ℕ} {w₀ v₀ C_star : ℝ} {w v : Fin m → ℝ}
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ v) C_star)
    (A B : Finset (Fin m)) (hcard : A.card = B.card) (hne : A ≠ B)
    (hmax : (symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne) ∈ A) :
    C_star * ∏ b ∈ B, v b < ∏ a ∈ A, w a := by
  let A' : Finset (Fin (m + 1)) := A.image Fin.succ
  let B' : Finset (Fin (m + 1)) := B.image Fin.succ
  have hcard' : A'.card = B'.card := by
    rw [Finset.card_image_of_injective _ (Fin.succ_injective _),
      Finset.card_image_of_injective _ (Fin.succ_injective _), hcard]
  have hne' : A' ≠ B' := fun heq => hne (by
    ext x
    have hx := Finset.ext_iff.mp heq x.succ
    simpa [A', B', (Fin.succ_injective _).eq_iff] using hx)
  have hsymm : symmDiff A' B' = (symmDiff A B).image Fin.succ := by
    ext y
    simp only [A', B', Finset.mem_symmDiff, Finset.mem_image]
    constructor
    · rintro (⟨⟨x, hxA, rfl⟩, hnotB⟩ | ⟨⟨x, hxB, rfl⟩, hnotA⟩)
      · exact ⟨x, Or.inl ⟨hxA, fun hxB => hnotB ⟨x, hxB, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxB, fun hxA => hnotA ⟨x, hxA, rfl⟩⟩, rfl⟩
    · rintro ⟨x, (⟨hxA, hnotB⟩ | ⟨hxB, hnotA⟩), rfl⟩
      · exact Or.inl ⟨⟨x, hxA, rfl⟩, fun ⟨x', hx', h⟩ => hnotB (Fin.succ_injective _ h ▸ hx')⟩
      · exact Or.inr ⟨⟨x, hxB, rfl⟩, fun ⟨x', hx', h⟩ => hnotA (Fin.succ_injective _ h ▸ hx')⟩
  have hmax_eq : (symmDiff A' B').max' (Finset.symmDiff_nonempty.mpr hne') =
      ((symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne)).succ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro y hy
      rw [hsymm, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact Fin.succ_le_succ_iff.mpr (Finset.le_max' _ _ hx)
    · apply Finset.le_max'
      rw [hsymm]
      exact Finset.mem_image_of_mem _ (Finset.max'_mem _ _)
  have hmax' : (symmDiff A' B').max' (Finset.symmDiff_nonempty.mpr hne') ∈ A' := by
    rw [hmax_eq]
    exact Finset.mem_image_of_mem _ hmax
  have hlt := hsep A' B' hcard' hne' hmax'
  rw [Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h),
    Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)] at hlt
  simpa using hlt

/-- **Pure-Affine Normal-Basis Rigidity (`affNormalBasis_all_unit`):**
Under `SeparatedWeights`, if `M : Matrix (Fin k) (Fin m) K` is in descending-column RREF with
pivot map `piv` and satisfies the transverse Weighted Bézout bound
`∀ B, IsAffNormalBasis M B → ∏ a ∈ univ.image piv, w a ≤ C_star * ∏ b ∈ B, v b`,
then EVERY row of `M` is a standard basis vector: `∀ r : Fin k, M r = Pi.single (piv r) 1`! -/
theorem affNormalBasis_all_unit {K : Type*} [Field K] {m k : ℕ}
    {w₀ v₀ C_star : ℝ} {w v : Fin m → ℝ}
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ v) C_star)
    {M : Matrix (Fin k) (Fin m) K} {piv : Fin k → Fin m}
    (hM : IsAffDescRREF M piv)
    (htrans : ∀ B : Finset (Fin m), IsAffNormalBasis M B →
      ∏ a ∈ Finset.univ.image piv, w a ≤ C_star * ∏ b ∈ B, v b) :
    ∀ r : Fin k, M r = Pi.single (piv r) 1 := by
  set A : Finset (Fin m) := Finset.univ.image piv
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injective _ hM.piv_injective, Finset.card_univ, Fintype.card_fin]
  intro r
  set i : Fin m := piv r
  have hiA : i ∈ A := Finset.mem_image_of_mem piv (Finset.mem_univ r)
  ext j
  by_cases hji : j = i
  · subst hji; rw [Pi.single_eq_same]; exact hM.pivot_one r
  · rw [Pi.single_eq_of_ne hji]
    by_cases hgt : i < j
    · exact hM.left_of_pivot_zero r j hgt
    · by_cases hjA : j ∈ A
      · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hjA
        have hrs : r ≠ s := fun h => hji (by rw [← hs, ← h])
        rw [← hs]; exact hM.pivot_col_zero r s hrs
      · have hlt : j < i := lt_of_le_of_ne (not_lt.mp hgt) hji
        by_contra hMrj
        set B : Finset (Fin m) := insert j (A.erase i)
        have hB_card : B.card = k := by
          have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiA, hA_card]
          have hpos : 1 ≤ k := by rw [← hA_card]; exact Finset.one_le_card.mpr ⟨i, hiA⟩
          omega
        have hB_nb : IsAffNormalBasis M B := by
          refine ⟨hB_card, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hjB : j ∈ B := Finset.mem_insert_self j _
          have hrow_r : ∑ b : B, c b * M r b.1 = 0 := by
            have := congrFun hc r
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
          have hother_r : ∀ b : B, b ≠ ⟨j, hjB⟩ → M r b.1 = 0 := by
            intro b hb
            have hb_mem : b.1 ∈ A.erase i := by
              rcases Finset.mem_insert.mp b.2 with hbj | hbe
              · exact absurd (Subtype.ext hbj) hb
              · exact hbe
            have hb_ne : b.1 ≠ i := (Finset.mem_erase.mp hb_mem).1
            obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb_mem).2
            have htr : r ≠ t := fun h => hb_ne (by rw [← ht, ← h])
            rw [← ht]; exact hM.pivot_col_zero r t htr
          have hcj_mul : c ⟨j, hjB⟩ * M r j = 0 := by
            rw [← hrow_r]; symm
            refine Finset.sum_eq_single (⟨j, hjB⟩ : B)
              (fun b _ hb => by rw [hother_r b hb, mul_zero])
              (fun h => absurd (Finset.mem_univ _) h)
          have hcj : c ⟨j, hjB⟩ = 0 := (mul_eq_zero.mp hcj_mul).resolve_right hMrj
          intro b
          by_cases hbj : b = ⟨j, hjB⟩
          · rw [hbj]; exact hcj
          · have hb_mem : b.1 ∈ A.erase i := by
              rcases Finset.mem_insert.mp b.2 with h | h
              · exact absurd (Subtype.ext h) hbj
              · exact h
            obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb_mem).2
            have hrow_t : ∑ u : B, c u * M t u.1 = 0 := by
              have := congrFun hc t
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
            have hcb_mul : c b * M t b.1 = 0 := by
              rw [← hrow_t]; symm
              refine Finset.sum_eq_single b (fun u _ hub => ?_)
                (fun h => absurd (Finset.mem_univ _) h)
              by_cases huj : u = ⟨j, hjB⟩
              · rw [huj, hcj, zero_mul]
              · have hu_mem : u.1 ∈ A.erase i := by
                  rcases Finset.mem_insert.mp u.2 with h | h
                  · exact absurd (Subtype.ext h) huj
                  · exact h
                obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu_mem).2
                have hts : t ≠ s := fun h => hub (Subtype.ext (by rw [← hs, ← ht, h]))
                rw [← hs, hM.pivot_col_zero t s hts, mul_zero]
            rw [← ht, hM.pivot_one t, mul_one] at hcb_mul
            exact hcb_mul
        have hle := htrans B hB_nb
        have hne : A ≠ B := fun h => hjA (h ▸ Finset.mem_insert_self j _)
        have hsd : symmDiff A B = {i, j} := by
          ext x
          simp only [B, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          by_cases hxi : x = i
          · subst hxi; have hij : i ≠ j := fun h => hjA (h ▸ hiA); simp [hiA, hij]
          · by_cases hxj : x = j
            · subst hxj; simp [hjA, hxi]
            · simp [hxi, hxj]
        have hmax_eq : (symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne) = i := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]; intro x hx; rw [hsd] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · rw [Finset.mem_singleton.mp hx']; exact hlt.le
          · apply Finset.le_max'; rw [hsd]; simp
        have hmax : (symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne) ∈ A := by
          rw [hmax_eq]; exact hiA
        have hlt_prod := separatedWeights_restrict_aff hsep A B (by rw [hA_card, hB_card]) hne hmax
        linarith

/-- If `Pi.single i 1` lies in the rowspace of `affCurveJacobian Γ g` (for `∀ r, g r ∈ affCurvePrime Γ`),
then `Γ.d_ext (Γ.XCoord i) = 0`, hence `X_i` is constant on `Γ` (`∃ c : ℂ, X_i - C c ∈ Γ.p`). -/
theorem aff_row_unit_forces_coord_const {A_c B_c : ℂ} {m n : ℕ}
    (Γ : ConcreteCurveModel A_c B_c m)
    (g : Fin n → MvPolynomial (Fin m) ℂ) (hg : ∀ r : Fin n, g r ∈ affCurvePrime Γ)
    (i : Fin m)
    (hunit : Pi.single (M := fun _ => Γ.FuncField) i (1 : Γ.FuncField) ∈
      Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) :
    ∃ c : ℂ, MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∈ Γ.p := by
  let evalDiff : (Fin m → Γ.FuncField) →ₗ[Γ.FuncField] Γ.DiffModule :=
    { toFun := fun v => ∑ j : Fin m, v j • Γ.d_ext (Γ.XCoord j)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hker : Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) ≤ LinearMap.ker evalDiff := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hgr0 : Γ.toFuncField (affToEll A_c B_c m (g r)) = 0 :=
      (toFuncField_eq_zero_iff_mem Γ _).mpr (hg r)
    have hd0 := Γ.kaehler_D_toFuncField (affToEll A_c B_c m (g r))
    rw [hgr0, map_zero] at hd0
    have hdelta0 : deltaCoeff (affToEll A_c B_c m (g r)) = 0 := by
      have haux : ∀ f : MvPolynomial (Fin m) ℂ, deltaCoeff (affToEll A_c B_c m f) = 0 := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => rw [affToEll_C, deltaCoeff_C, WeierstrassCoordRing.delta_ofBase, map_zero]
        | add p q hp hq => rw [map_add, deltaCoeff_add, hp, hq, add_zero]
        | mul_X p j hp => rw [map_mul, affToEll_X, deltaCoeff_mul, hp, deltaCoeff_X, mul_zero, zero_mul, add_zero]
      exact haux (g r)
    have hpderiv : ∀ j : Fin m, MvPolynomial.pderiv j (affToEll A_c B_c m (g r)) =
        affToEll A_c B_c m (MvPolynomial.pderiv j (g r)) := by
      intro j
      have haux : ∀ f : MvPolynomial (Fin m) ℂ,
          MvPolynomial.pderiv j (affToEll A_c B_c m f) =
            affToEll A_c B_c m (MvPolynomial.pderiv j f) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => rw [affToEll_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
        | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        | mul_X p k hp =>
          rw [map_mul, affToEll_X, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, MvPolynomial.pderiv_X,
            MvPolynomial.pderiv_X, affToEll_X]
          by_cases hkj : k = j
          · subst hkj; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hkj]
      exact haux (g r)
    rw [hdelta0, map_zero, zero_smul, zero_add] at hd0
    have hsum_eq : evalDiff (affCurveJacobian Γ g r) =
        ∑ j : Fin m, Γ.toFuncField (MvPolynomial.pderiv j (affToEll A_c B_c m (g r))) • Γ.d_ext (Γ.XCoord j) := by
      change ∑ j : Fin m, (affCurveJacobian Γ g r j) • Γ.d_ext (Γ.XCoord j) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpderiv j]; rfl
    rw [hsum_eq, ← hd0]
  have hdXi : Γ.d_ext (Γ.XCoord i) = 0 := by
    have h0 := LinearMap.mem_ker.mp (hker hunit)
    change ∑ j : Fin m, (Pi.single (M := fun _ => Γ.FuncField) i (1 : Γ.FuncField) j) • Γ.d_ext (Γ.XCoord j) = 0 at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa [Pi.single_eq_same] using h0
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnot_trans : ¬ Transcendental ℂ (Γ.XCoord i) := fun ht =>
    kaehler_D_ne_zero_of_isAlgebraic_over_transcendental ht
      (Γ.isAlgebraic_over_any_transcendental ht) hdXi
  have halg : IsAlgebraic ℂ (Γ.XCoord i) := by
    unfold Transcendental at hnot_trans; push Not at hnot_trans; exact hnot_trans
  obtain ⟨c, hc⟩ := eq_algebraMap_of_isIntegral_algClosed (isAlgebraic_iff_isIntegral.mp halg)
  refine ⟨c, ?_⟩
  rw [← toFuncField_eq_zero_iff_mem Γ, map_sub]
  change Γ.XCoord i - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = 0
  have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) =
      algebraMap ℂ Γ.FuncField c := Γ.toFuncField.commutes c
  rw [hc, hC, sub_self]

/-- **No Coordinate Constant When Hitting `≥ 2` Distinct Centres (`no_coord_const_of_ge_two_centres`):**
When `∀ j, r_vec j ≠ 0`, `hlam_inj`, `(P_pts lam).c j = lam_val lam * r_vec j`, and `Γ` hits
`≥ 2` distinct centres in `centresPlaceFinset Γ P_pts`, NO affine coordinate `X_i` is constant
on `Γ`. -/
theorem no_coord_const_of_ge_two_centres {A_c B_c : ℂ} {m K : ℕ}
    (lam_val : Fin K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin m → ℂ) (hr_ne : ∀ j : Fin m, r_vec j ≠ 0)
    (P_pts : Fin K → AffinePoint ℂ A_c B_c m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (Γ : ConcreteCurveModel A_c B_c m)
    (hne : (centresPlaceFinset Γ P_pts).Nonempty)
    (hnot_single : ¬ ∃ lam₀ : Fin K,
      ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀))
    (i : Fin m) (c : ℂ) :
    MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p := by
  intro hmem
  obtain ⟨v₁, hv₁⟩ := hne
  obtain ⟨lam₁, h1_over⟩ := (mem_centresPlaceFinset Γ P_pts v₁).mp hv₁
  have hex₂ : ∃ v₂ ∈ centresPlaceFinset Γ P_pts, ¬ LiesOverCentre Γ v₂ (P_pts lam₁) := by
    by_contra hall; push Not at hall; exact hnot_single ⟨lam₁, hall⟩
  obtain ⟨v₂, hv₂, h2_not⟩ := hex₂
  obtain ⟨lam₂, h2_over⟩ := (mem_centresPlaceFinset Γ P_pts v₂).mp hv₂
  have hlam_ne : lam₁ ≠ lam₂ := fun heq => h2_not (heq ▸ h2_over)
  have heval_c : ∀ {v : ProjPlace Γ} {lam : Fin K},
      LiesOverCentre Γ v (P_pts lam) → (P_pts lam).c i = c := by
    intro v lam ⟨haff, hx, hy, hX⟩
    have h0 : placeResidue Γ v haff
        (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = 0 := by
      have htf : Γ.toFuncField (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = 0 :=
        (toFuncField_eq_zero_iff_mem Γ _).mpr hmem
      have hps : placePowerSeries Γ v haff
          (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = 0 := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        rw [ofPowerSeries_placePowerSeries, htf, map_zero, map_zero]
      rw [placeResidue_apply, hps, map_zero]
    rw [map_sub, hX i] at h0
    have hC : placeResidue Γ v haff (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = c :=
      (placeResidue Γ v haff).commutes c
    rw [hC] at h0
    exact sub_eq_zero.mp h0
  have hc1 := heval_c h1_over
  have hc2 := heval_c h2_over
  have heq : lam_val lam₁ * r_vec i = lam_val lam₂ * r_vec i := by
    rw [← hP_c lam₁ i, ← hP_c lam₂ i, hc1, hc2]
  exact hlam_ne (hlam_inj (mul_right_cancel₀ (hr_ne i) heq))

/-- From `sepOriginThresholds`, every rational approximation coordinate `p i / q i` is nonzero! -/
theorem r_vec_ne_zero_of_sepOriginThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (hu : u ≠ 0)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i, 2 ≤ q i)
    (happrox : ∀ i, |u - (p i : ℝ) / (q i : ℝ)| ≤ (q i : ℝ) ^ (-ν))
    (hthr : ∀ i : Fin P.m,
      sepOriginThresholds pkg C_star ν hν P i
        (fun j => Nat.ceil (Real.log (q ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) <
        Nat.ceil (Real.log (q i : ℝ))) :
    ∀ i : Fin P.m, ((p i : ℂ) / (q i : ℂ)) ≠ 0 := by
  have hν1 : 1 < ν := by
    have : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  intro i
  have hpi : p i ≠ 0 :=
    p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1 (hq2 i) (happrox i)
      (lt_of_le_of_lt (nonzeroThreshold_le_sepOriginThresholds pkg C_star ν hν P i _) (hthr i))
  have hqi : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
  exact div_ne_zero (Int.cast_ne_zero.mpr hpi) hqi

/-- **Main Theorem 1 — Pure-Affine Fiber Off-Line Inequality (`affine_fiber_off_line_ineq`):**
Discharges the `hfiber_off_line` hypothesis of
`SmoothChainAndWeightedBezout.originPeriod_local_curve_ineq_smooth_chain` for any constant-elliptic
fiber curve `Γ ⊂ {Q₀} × 𝔸^m` hitting `≥ 2` distinct centres with `∀ i, r_vec i ≠ 0`. -/
theorem affine_fiber_off_line_ineq
    {e k₀_gen M_gen : ℕ} (he : 1 ≤ e) {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hC_cheb : 0 ≤ C_cheb) (hC_tot : 0 ≤ C_tot)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_ne : ∀ j : Fin P.m, r_vec j ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ) (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (bezoutCStar P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hx_const : IsConstOnCurve Γ)
    (hnot_single : ¬ ∃ lam₀ : Fin P.K,
      ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀))
    (hbezout_aff : ∀ (N : ℝ) (F_N : MvPolynomial (Fin P.m) ℂ),
      0 < N → F_N ≠ 0 → F_N ∈ affSectionSubmodule w N →
      (∀ γ : Fin P.m → ℕ,
        ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ) ≤ (nonCircularSigma P : ℝ) * N →
        pderivIterAff γ F_N ∈ affCurvePrime Γ) →
      ∀ (Z : Ideal (MvPolynomial (Fin P.m) ℂ)),
        Z.IsPrime → F_N ∈ Z → Z ≤ affCurvePrime Γ →
        1 ≤ Z.height.toNat → Z.height.toNat ≤ P.m →
        (affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ)) →
        ∀ (n : ℕ) (g : Fin n → MvPolynomial (Fin P.m) ℂ),
          Ideal.span (Set.range g) = Z →
          Z.height.toNat ≤
            Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) →
          ∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin P.m) Γ.FuncField) (piv : Fin k → Fin P.m),
            IsAffDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) →
            ∀ B_set : Finset (Fin P.m), IsAffNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, w a ≤
                bezoutCStar P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K *
                  ∏ b ∈ B_set, (w b / (P.θ : ℝ))) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  by_contra hlt
  push Not at hlt
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  have hd_nn : 0 ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w :=
    curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P)
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    nlinarith
  have hS_ne : S_cent.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : H_sum = 0 := by simp [H_sum, hemp]
    linarith
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => by
    let i₀ : Fin P.m := ⟨0, P.hm_pos⟩
    have hc : (P_pts l₁).c i₀ = (P_pts l₂).c i₀ := by rw [h]
    rw [hP_c l₁ i₀, hP_c l₂ i₀] at hc
    exact hlam_inj (mul_right_cancel₀ (hr_ne i₀) hc)
  have hvol_aff := nonCircular_affine_hvol he hC_cheb hC_tot P
  obtain ⟨N₀, hN₀_pos, F_N, hF_ne, hF_mem, hF_van⟩ :=
    exists_nonzero_affine_aux_poly P.hm_ge1 P.hK_ge1 P.hθ0 (nonCircularSigma_pos_real P) hw
      hvol_aff (fun lam => (P_pts lam).c)
  have hderiv_van : ∀ γ : Fin P.m → ℕ,
      ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ) ≤ (nonCircularSigma P : ℝ) * N₀ →
      pderivIterAff γ F_N ∈ affCurvePrime Γ := fun γ hγ =>
    affine_deriv_vanishes_on_curve P hw hR M hphi P_pts hP_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
      g_cent hg_cent gens hspan Γ hx_const hlt hN₀_pos
      (by linarith [nonCircularSigma_pos_real P]) hF_mem hF_van γ hγ
  have hF_in_p : F_N ∈ affCurvePrime Γ := by
    have h0 := hderiv_van 0 (by simp; exact mul_nonneg (nonCircularSigma_pos_real P).le hN₀_pos.le)
    rwa [pderivIterAff_zero] at h0
  obtain ⟨Z, hZ_prime, hF_Z, hZ_le, hZ_pos, hZ_le_m, hpers, n, g, hg_span, hg_mem, hrank_ge, hW_ne⟩ :=
    aff_smooth_prime_chain_exists Γ hF_ne hF_in_p
  obtain ⟨k, M_mat, piv, hRREF, hspan_M, hk_pos⟩ :=
    exists_affDescRREF_of_submodule P.hm_ge1 (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)))
  have h1k : 1 ≤ k := hk_pos hW_ne
  have hall_unit := affNormalBasis_all_unit hsep hRREF
    (hbezout_aff N₀ F_N hN₀_pos hF_ne hF_mem hderiv_van Z hZ_prime hF_Z hZ_le hZ_pos hZ_le_m
      hpers n g hg_span hrank_ge k M_mat piv hRREF hspan_M)
  let r₀ : Fin k := ⟨0, h1k⟩
  have hunit_mem : Pi.single (M := fun _ => Γ.FuncField) (piv r₀) (1 : Γ.FuncField) ∈
      Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) := by
    rw [← hspan_M, ← hall_unit r₀]
    exact Submodule.subset_span ⟨r₀, rfl⟩
  obtain ⟨c, hc_mem⟩ := aff_row_unit_forces_coord_const Γ g hg_mem (piv r₀) hunit_mem
  exact no_coord_const_of_ge_two_centres lam_val hlam_inj r_vec hr_ne P_pts hP_c Γ
    hS_ne hnot_single (piv r₀) c hc_mem

/-- **Main Theorem 2 — All-Cases Origin-Period Local Curve Inequality
(`originPeriod_local_curve_ineq_all_cases`):**
Plugs `affine_fiber_off_line_ineq` directly into
`SmoothChainAndWeightedBezout.originPeriod_local_curve_ineq_smooth_chain`, completely eliminating
the `hfiber_off_line` hypothesis! -/
theorem originPeriod_local_curve_ineq_all_cases
    {e k₀_gen M_gen : ℕ} (he : 1 ≤ e) {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (hC_cheb : 0 ≤ C_cheb) (hC_tot : 0 ≤ C_tot)
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hw₀_le : (P.w₀ : ℝ) ≤ w₁)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (i₀ j_max : Fin P.m) (hwi₀_le : w i₀ ≤ w₁) (hwₘ_le : wₘ ≤ w j_max)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_ne : ∀ j : Fin P.m, r_vec j ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_c1 : ∀ lam, (g_cent lam j_max).coeff 1 ≠ 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)))
      (bezoutCStar P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K))
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hbezout_smooth : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (P.m + 1) → ℕ,
        jetCost (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) γ ≤
          ((nonCircularSigma P : ℝ) /
            (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
        Z.IsPrime → F_N.1 ∈ Z → Z ≤ Γ.p →
        1 ≤ Z.height.toNat → Z.height.toNat ≤ P.m →
        (derivStep Z ≤ Z ∨ ¬ (derivStep Z ≤ Γ.p)) →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
          Ideal.span (Set.range g) = Z →
          Z.height.toNat ≤
            Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g))) →
          ∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (P.m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons (P.w₀ : ℝ) w a ≤
                bezoutCStar P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K *
                  ∏ b ∈ B_set, Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)) b)
    (hbezout_aff : ∀ (N : ℝ) (F_N : MvPolynomial (Fin P.m) ℂ),
      0 < N → F_N ≠ 0 → F_N ∈ affSectionSubmodule w N →
      (∀ γ : Fin P.m → ℕ,
        ∑ i : Fin P.m, (w i / (P.θ : ℝ)) * (γ i : ℝ) ≤ (nonCircularSigma P : ℝ) * N →
        pderivIterAff γ F_N ∈ affCurvePrime Γ) →
      ∀ (Z : Ideal (MvPolynomial (Fin P.m) ℂ)),
        Z.IsPrime → F_N ∈ Z → Z ≤ affCurvePrime Γ →
        1 ≤ Z.height.toNat → Z.height.toNat ≤ P.m →
        (affDerivStep Z ≤ Z ∨ ¬ (affDerivStep Z ≤ affCurvePrime Γ)) →
        ∀ (n : ℕ) (g : Fin n → MvPolynomial (Fin P.m) ℂ),
          Ideal.span (Set.range g) = Z →
          Z.height.toNat ≤
            Module.finrank Γ.FuncField (Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g))) →
          ∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin P.m) Γ.FuncField) (piv : Fin k → Fin P.m),
            IsAffDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (affCurveJacobian Γ g)) →
            ∀ B_set : Finset (Fin P.m), IsAffNormalBasis M_mat B_set →
              ∏ a ∈ Finset.univ.image piv, w a ≤
                bezoutCStar P.m (P.w₀ : ℝ) (P.v₀ : ℝ) (P.θ : ℝ) P.K *
                  ∏ b ∈ B_set, (w b / (P.θ : ℝ))) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w :=
  originPeriod_local_curve_ineq_smooth_chain P hw hw₁ hwₘ hw₀_le hsep2 i₀ j_max hwi₀_le hwₘ_le
    hR M hphi lam_val hlam_inj r_vec (hr_ne i₀) (hr_ne j_max) P_pts hP_c hy₀
    d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent hg_c1 hg_ode gens hspan hsep Γ
    hbezout_smooth (fun hx_const _ hnot_single =>
      affine_fiber_off_line_ineq he hC_cheb hC_tot P hw hR M hphi lam_val hlam_inj r_vec hr_ne
        P_pts hP_c d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan hsep Γ
        hx_const hnot_single hbezout_aff)

end AffineNormalBasisAndClosure

end EllipticLog.AffineFiberOffLineClosure
