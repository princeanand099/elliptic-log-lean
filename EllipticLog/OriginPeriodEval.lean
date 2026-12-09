import EllipticLog.FormalGroup
import EllipticLog.FormalGroupAnalytic
import EllipticLog.WeierstrassSigma
import EllipticLog.BosmaLenstra
import EllipticLog.BosmaLenstraAnalytic
import EllipticLog.TruncatedEvalMap
import EllipticLog.RowExpansionBridge
import EllipticLog.GridDataAssembly
import EllipticLog.MatrixDetBoundsAssembly
import EllipticLog.ConcreteEvalAndRowExpansion

/-!
# Origin-Centered Period Evaluation, Analytic `Φ_O`-Factorization, and Pipeline Bridge

This module resolves the period-case `Y₀ ∉ F` / `x0 ≠ 0` obstruction cleanly by working directly
at the origin `O = [0 : 1 : 0]` (`x0 = 0`, `z_lam = λ * u ∈ L.lattice`):

1. **Origin-centered formal projective coordinates (`Section 1`)**:
   - `F0_O := -X`, `F1_O := 1`, `F2_O A B := -(wSeries A B).map (Int.castRingHom ℂ)`, matching the
     exact signs of `FormalGroupAnalytic.uniformization_bridge`:
     `℘(ℓ(z)) = z / w(z) = (-z) / (-w(z))`, `℘'(ℓ(z)) / 2 = -1 / w(z) = 1 / (-w(z))`.
   - Every coefficient of `F0_O, F1_O, F2_O A B` lies in `Set.range (Int.cast : ℤ → ℂ)`, and
     `PowerSeries.constantCoeff F1_O = 1 ≠ 0`.

2. **Origin-centered entire-function factorization (`Section 2`)**:
   - Using `WeierstrassSigma.sigma_quasi_periodic` and `FormalGroupAnalytic.uniformization_bridge`,
     for every `z_lam ∈ L.lattice` we define `Phi_O_fun A B L z_lam z := (Theta1 L (z_lam + ℓ(z)))⁻¹`
     and prove:
     - `Phi_O_fun A B L z_lam` is analytic and nonvanishing on `Metric.ball 0 r_O` (`0 < r_O ≤ rE A B`),
     - `F0_O_fun z = Phi_O_fun A B L z_lam z * Theta0 L (z_lam + ℓ(z))`,
     - `F1_O_fun z = Phi_O_fun A B L z_lam z * Theta1 L (z_lam + ℓ(z))`,
     - `F2_O_fun A B z = Phi_O_fun A B L z_lam z * Theta2 L (z_lam + ℓ(z))`,
     - `Phi_O_fun A B L z_lam 0 ≠ 0` and `‖Phi_O_fun A B L z_lam 0‖ ≤ C_Φ_O * exp (c_Φ_O * ‖z_lam‖ ^ 2)`.

3. **Origin-centered `originEvFormal`, arithmetic integrality, and row expansion (`Sections 3–4`)**:
   - Evaluates `(F0_O / F1_O)^{a₀} (F2_O / F1_O)^{d_H - a₀ - b} ∏ (λ p_i/q_i + ℓ(z) + u_i)^{a_i}`
     (with `F1_O = 1`) at `z_lam = λ u ∈ L.lattice`.
   - Proves exact `T^{(1)}` transport, minor extraction, single-place integrality over `O_ring`
     (with zero `Y₀ ∈ F` assumption), `Φ_O`-factorization of `det A_H`, and `G_entire` row expansion.

4. **Packaged Bridge (`Section 5`)**:
   - Constructs `OriginPeriodGridPackage A B L u e` for both `e = 2` (non-CM) and `e = 1` (CM),
     and proves `origin_oracle_of_concrete_surjectivity` producing
     `Section567Pipeline.HasSeparatedWeightContradictionData u e` directly, together with
     `general_conclusion_of_origin_surjectivity` and `cm_conclusion_of_origin_surjectivity`.
-/

namespace EllipticLog.OriginPeriodEval

open Finset BigOperators Matrix Complex Filter Topology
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

/-! ## Section 1: Origin-Centered Formal Projective Coordinates (`F0_O, F1_O, F2_O`) -/

section OriginCoords

/-- Origin-centered formal projective `X`-coordinate `F0_O(z) = -z ∈ ℂ[[z]]`,
matching `℘(ℓ(z)) = z / w(z) = (-z) / (-w(z))`. -/
noncomputable def F0_O : PowerSeries ℂ :=
  -(PowerSeries.X : PowerSeries ℂ)

/-- Origin-centered formal projective `Y`-coordinate `F1_O(z) = 1 ∈ ℂ[[z]]`,
matching `℘'(ℓ(z)) / 2 = -1 / w(z) = 1 / (-w(z))`. -/
noncomputable def F1_O : PowerSeries ℂ :=
  (1 : PowerSeries ℂ)

/-- Origin-centered formal projective `Z`-coordinate `F2_O(z) = -w(z) ∈ ℂ[[z]]`. -/
noncomputable def F2_O (A B : ℤ) : PowerSeries ℂ :=
  -((FormalGroup.wSeries A B).map (Int.castRingHom ℂ))

/-- Analytic function `z ↦ -z` corresponding to `F0_O`. -/
def F0_O_fun (z : ℂ) : ℂ := -z

/-- Analytic function `z ↦ 1` corresponding to `F1_O`. -/
def F1_O_fun (_z : ℂ) : ℂ := 1

/-- Analytic function `z ↦ -w(z)` corresponding to `F2_O A B`. -/
noncomputable def F2_O_fun (A B : ℤ) (z : ℂ) : ℂ := -(wFun A B z)

@[simp] lemma constantCoeff_F1_O : PowerSeries.constantCoeff F1_O = (1 : ℂ) := by
  simp [F1_O]

lemma constantCoeff_F1_O_ne_zero : PowerSeries.constantCoeff F1_O ≠ 0 := by
  simp [F1_O]

lemma coeff_F0_O_mem_intRange (n : ℕ) :
    PowerSeries.coeff n F0_O ∈ Set.range (Int.cast : ℤ → ℂ) := by
  unfold F0_O
  rw [map_neg, PowerSeries.coeff_X]
  split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩

lemma coeff_F1_O_mem_intRange (n : ℕ) :
    PowerSeries.coeff n F1_O ∈ Set.range (Int.cast : ℤ → ℂ) := by
  unfold F1_O
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

lemma coeff_F2_O_mem_intRange (A B : ℤ) (n : ℕ) :
    PowerSeries.coeff n (F2_O A B) ∈ Set.range (Int.cast : ℤ → ℂ) := by
  unfold F2_O
  rw [map_neg, PowerSeries.coeff_map, FormalGroup.coeff_wSeries]
  exact ⟨-(FormalGroup.wCoeff A B n), by simp⟩

lemma analyticOnNhd_F0_O_fun (A B : ℤ) :
    AnalyticOnNhd ℂ F0_O_fun (Metric.ball 0 (rE A B)) := by
  intro z _
  unfold F0_O_fun
  fun_prop

lemma analyticOnNhd_F1_O_fun (A B : ℤ) :
    AnalyticOnNhd ℂ F1_O_fun (Metric.ball 0 (rE A B)) := by
  intro z _
  unfold F1_O_fun
  fun_prop

lemma analyticOnNhd_F2_O_fun (A B : ℤ) :
    AnalyticOnNhd ℂ (F2_O_fun A B) (Metric.ball 0 (rE A B)) := by
  intro z hz
  unfold F2_O_fun
  exact (analyticOnNhd_wFun A B z hz).neg

lemma taylorSeriesAtZero_F0_O_fun :
    taylorSeriesAtZero F0_O_fun = F0_O := by
  unfold F0_O_fun F0_O
  rw [taylorSeriesAtZero_neg, taylorSeriesAtZero_id]

lemma taylorSeriesAtZero_F1_O_fun :
    taylorSeriesAtZero F1_O_fun = F1_O := by
  unfold F1_O_fun F1_O
  rw [taylorSeriesAtZero_const, map_one]

lemma taylorSeriesAtZero_F2_O_fun (A B : ℤ) :
    taylorSeriesAtZero (F2_O_fun A B) = F2_O A B := by
  unfold F2_O_fun F2_O
  rw [taylorSeriesAtZero_neg, taylorSeriesAtZero_wFun A B]
  rfl

end OriginCoords

/-! ## Section 2: Origin-Centered Entire-Function Factorization (`Phi_O_fun`) -/

section OriginFactorization

/-- Helper: `wFun A B z ≠ 0` for `z ∈ Metric.ball 0 (rE A B)` with `z ≠ 0`. -/
private lemma wFun_ne_zero_of_ne_zero (A B : ℤ) {z : ℂ}
    (hz_ball : z ∈ Metric.ball 0 (rE A B)) (hz : z ≠ 0) :
    wFun A B z ≠ 0 := by
  intro hw0
  have heq := wFun_eq A B hz_ball
  rw [hw0] at heq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at heq
  exact hz (eq_zero_of_pow_eq_zero heq.symm)

/-- Quasi-periodicity of `Theta0, Theta1, Theta2` under lattice translation by
`ω = m * L.ω₁ + n * L.ω₂ ∈ L.lattice`. -/
theorem Theta_period_shift (L : PeriodPair) :
    ∃ η₁ η₂ : ℂ, ∀ (w : ℂ) (m n : ℤ),
      let ω : ℂ := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
      let chi : ℂ :=
        ((-1 : ℂ) ^ (m + n)) *
          Complex.exp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * w +
            (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
            (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
            (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂))
      WeierstrassSigma.Theta0 L (ω + w) = chi ^ 3 * WeierstrassSigma.Theta0 L w ∧
      WeierstrassSigma.Theta1 L (ω + w) = chi ^ 3 * WeierstrassSigma.Theta1 L w ∧
      WeierstrassSigma.Theta2 L (ω + w) = chi ^ 3 * WeierstrassSigma.Theta2 L w := by
  obtain ⟨η₁, η₂, hqp⟩ := WeierstrassSigma.sigma_quasi_periodic L
  refine ⟨η₁, η₂, fun w m n => ?_⟩
  let ω : ℂ := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
  have hω_mem : ω ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  let chiFun : ℂ → ℂ := fun z =>
    ((-1 : ℂ) ^ (m + n)) *
      Complex.exp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * z +
        (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
        (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂))
  have hchi_cont : Continuous chiFun := by
    unfold chiFun
    fun_prop
  have hσ_shift : ∀ z : ℂ, WeierstrassSigma.sigma L (ω + z) = chiFun z * WeierstrassSigma.sigma L z := by
    intro z
    have h1 : ω + z = z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := by dsimp only [ω]; ring
    rw [h1]
    exact hqp z m n
  have hnot_iff : ∀ z : ℂ, z ∉ L.lattice → ω + z ∉ L.lattice := by
    intro z hz hm
    have hsub := L.lattice.sub_mem hm hω_mem
    have : ω + z - ω = z := by ring
    rw [this] at hsub
    exact hz hsub
  have hTh2 : ∀ z : ℂ, WeierstrassSigma.Theta2 L (ω + z) = (chiFun z) ^ 3 * WeierstrassSigma.Theta2 L z := by
    intro z
    unfold WeierstrassSigma.Theta2
    rw [hσ_shift z, mul_pow]
  have hTh0 : ∀ z : ℂ, WeierstrassSigma.Theta0 L (ω + z) = (chiFun z) ^ 3 * WeierstrassSigma.Theta0 L z := by
    have hc1 : Continuous (fun z => WeierstrassSigma.Theta0 L (ω + z)) :=
      (WeierstrassSigma.differentiable_Theta0 L).continuous.comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun z => (chiFun z) ^ 3 * WeierstrassSigma.Theta0 L z) :=
      (hchi_cont.pow 3).mul (WeierstrassSigma.differentiable_Theta0 L).continuous
    have heq : Set.EqOn (fun z => WeierstrassSigma.Theta0 L (ω + z))
        (fun z => (chiFun z) ^ 3 * WeierstrassSigma.Theta0 L z) (L.latticeᶜ : Set ℂ) := by
      intro z hz
      have hP : L.weierstrassP (ω + z) = L.weierstrassP z := by
        rw [add_comm]
        exact L.weierstrassP_add_coe z ⟨ω, hω_mem⟩
      dsimp only
      unfold WeierstrassSigma.Theta0
      rw [hσ_shift z, hP]
      ring
    exact fun z => congr_fun (Continuous.ext_on (WeierstrassSigma.dense_compl_lattice L) hc1 hc2 heq) z
  have hTh1 : ∀ z : ℂ, WeierstrassSigma.Theta1 L (ω + z) = (chiFun z) ^ 3 * WeierstrassSigma.Theta1 L z := by
    have hc1 : Continuous (fun z => WeierstrassSigma.Theta1 L (ω + z)) :=
      (WeierstrassSigma.differentiable_Theta1 L).continuous.comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun z => (chiFun z) ^ 3 * WeierstrassSigma.Theta1 L z) :=
      (hchi_cont.pow 3).mul (WeierstrassSigma.differentiable_Theta1 L).continuous
    have heq : Set.EqOn (fun z => WeierstrassSigma.Theta1 L (ω + z))
        (fun z => (chiFun z) ^ 3 * WeierstrassSigma.Theta1 L z) (L.latticeᶜ : Set ℂ) := by
      intro z hz
      have hωz : ω + z ∉ L.lattice := hnot_iff z hz
      have hdP : L.derivWeierstrassP (ω + z) = L.derivWeierstrassP z := by
        rw [add_comm]
        exact L.derivWeierstrassP_add_coe z ⟨ω, hω_mem⟩
      dsimp only
      rw [WeierstrassSigma.Theta1_eq_of_notMem L hωz, WeierstrassSigma.Theta1_eq_of_notMem L hz,
        hσ_shift z, hdP]
      ring
    exact fun z => congr_fun (Continuous.ext_on (WeierstrassSigma.dense_compl_lattice L) hc1 hc2 heq) z
  exact ⟨hTh0 w, hTh1 w, hTh2 w⟩

/-- At the origin, `Theta1 L 0 = -1`. -/
@[simp] lemma Theta1_zero (L : PeriodPair) :
    WeierstrassSigma.Theta1 L 0 = -1 := by
  unfold WeierstrassSigma.Theta1
  simp [L.lattice.zero_mem, WeierstrassSigma.deriv_sigma_zero]

/-- At any lattice point `z_lam ∈ L.lattice`, `Theta1 L z_lam ≠ 0`. -/
theorem Theta1_lattice_ne_zero (L : PeriodPair) {z_lam : ℂ} (hz : z_lam ∈ L.lattice) :
    WeierstrassSigma.Theta1 L z_lam ≠ 0 := by
  obtain ⟨η₁, η₂, hshift⟩ := Theta_period_shift L
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
  have h1 := (hshift 0 m n).2.1
  have hω : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ + 0 = z_lam := by rw [add_zero]; exact hmn
  rw [hω, Theta1_zero] at h1
  rw [h1]
  refine mul_ne_zero (pow_ne_zero 3 ?_) (by norm_num)
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

/-- Origin-centered entire-function factorization multiplier:
`Phi_O_fun A B L z_lam z = (Theta1 L (z_lam + ℓ(z)))⁻¹`. -/
noncomputable def Phi_O_fun (A B : ℤ) (L : PeriodPair) (z_lam : ℂ) (z : ℂ) : ℂ :=
  (WeierstrassSigma.Theta1 L (z_lam + ellFun A B z))⁻¹

@[simp] lemma Phi_O_fun_zero (A B : ℤ) (L : PeriodPair) (z_lam : ℂ) :
    Phi_O_fun A B L z_lam 0 = (WeierstrassSigma.Theta1 L z_lam)⁻¹ := by
  simp [Phi_O_fun, ellFun_zero]

theorem Phi_O_fun_zero_ne_zero (A B : ℤ) (L : PeriodPair) {z_lam : ℂ} (hz : z_lam ∈ L.lattice) :
    Phi_O_fun A B L z_lam 0 ≠ 0 := by
  rw [Phi_O_fun_zero]
  exact inv_ne_zero (Theta1_lattice_ne_zero L hz)

/-- Uniform quadratic exponential bound on `‖Phi_O_fun A B L z_lam 0‖` for all `z_lam ∈ L.lattice`:
`∃ C_Φ_O ≥ 1, ∃ c_Φ_O > 0, ∀ z_lam ∈ L.lattice, ‖Phi_O_fun A B L z_lam 0‖ ≤ C_Φ_O * exp (c_Φ_O * ‖z_lam‖ ^ 2)`. -/
theorem Phi_O_zero_growth_bound (A B : ℤ) (L : PeriodPair) :
    ∃ C_Φ_O : ℝ, 1 ≤ C_Φ_O ∧ ∃ c_Φ_O : ℝ, 0 < c_Φ_O ∧
      ∀ z_lam ∈ L.lattice, ‖Phi_O_fun A B L z_lam 0‖ ≤ C_Φ_O * Real.exp (c_Φ_O * ‖z_lam‖ ^ 2) := by
  obtain ⟨η₁, η₂, hshift⟩ := Theta_period_shift L
  let f : ℂ →L[ℝ] (Fin 2 → ℝ) := (L.basis.equivFun.toLinearMap).toContinuousLinearMap
  obtain ⟨K₀, hK₀, hbound⟩ := f.bound
  let B₀ : ℝ := ‖η₁ * L.ω₁‖ / 2 + ‖η₂ * L.ω₁‖ + ‖η₂ * L.ω₂‖ / 2
  let c_Φ_O : ℝ := 3 * B₀ * K₀ ^ 2 + 1
  have hc_pos : 0 < c_Φ_O := by dsimp only [c_Φ_O, B₀]; positivity
  refine ⟨1, le_rfl, c_Φ_O, hc_pos, fun z_lam hz_lam => ?_⟩
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz_lam
  have hrepr : z_lam = (m : ℝ) • L.basis 0 + (n : ℝ) • L.basis 1 := by
    rw [← hmn, PeriodPair.basis_zero, PeriodPair.basis_one, Complex.real_smul, Complex.real_smul]
    push_cast; rfl
  have hf0 : f z_lam 0 = (m : ℝ) := by
    dsimp only [f]
    rw [hrepr]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    norm_num
  have hf1 : f z_lam 1 = (n : ℝ) := by
    dsimp only [f]
    rw [hrepr]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    norm_num
  have hm_le : |(m : ℝ)| ≤ K₀ * ‖z_lam‖ := by
    have h0 : ‖f z_lam 0‖ ≤ ‖f z_lam‖ := norm_le_pi_norm (f z_lam) 0
    rw [hf0, Real.norm_eq_abs] at h0
    exact h0.trans (hbound z_lam)
  have hn_le : |(n : ℝ)| ≤ K₀ * ‖z_lam‖ := by
    have h1 : ‖f z_lam 1‖ ≤ ‖f z_lam‖ := norm_le_pi_norm (f z_lam) 1
    rw [hf1, Real.norm_eq_abs] at h1
    exact h1.trans (hbound z_lam)
  have h1 := (hshift 0 m n).2.1
  have hω : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ + 0 = z_lam := by rw [add_zero]; exact hmn
  rw [hω, Theta1_zero] at h1
  let E : ℂ :=
    (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
    (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
    (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)
  have hTh1_norm : ‖WeierstrassSigma.Theta1 L z_lam‖ = Real.exp (3 * E.re) := by
    rw [h1]
    have hE_eq :
        ((m : ℂ) * η₁ + (n : ℂ) * η₂) * 0 +
          (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
          (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
          (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂) = E := by
      dsimp only [E]; ring
    rw [hE_eq, norm_mul, norm_pow, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_exp, mul_one, ← Real.exp_nat_mul]
    norm_num
  have hPhi_norm : ‖Phi_O_fun A B L z_lam 0‖ = Real.exp (-(3 * E.re)) := by
    rw [Phi_O_fun_zero, norm_inv, hTh1_norm, Real.exp_neg]
  have hE_norm : ‖E‖ ≤ B₀ * (K₀ * ‖z_lam‖) ^ 2 := by
    set U : ℝ := K₀ * ‖z_lam‖
    have hU_nn : 0 ≤ U := mul_nonneg hK₀.le (norm_nonneg z_lam)
    have hm2 : |(m : ℝ)| ^ 2 ≤ U ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hU_nn]; exact hm_le)
    have hn2 : |(n : ℝ)| ^ 2 ≤ U ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hU_nn]; exact hn_le)
    have hmn_le : |(m : ℝ)| * |(n : ℝ)| ≤ U ^ 2 := by nlinarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
    have hE1 : ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)‖ ≤ (‖η₁ * L.ω₁‖ / 2) * U ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_ofNat]
      calc |(m : ℝ)| ^ 2 / 2 * ‖η₁ * L.ω₁‖ ≤ U ^ 2 / 2 * ‖η₁ * L.ω₁‖ := by gcongr
        _ = (‖η₁ * L.ω₁‖ / 2) * U ^ 2 := by ring
    have hE2 : ‖(m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ ≤ ‖η₂ * L.ω₁‖ * U ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
      calc |(m : ℝ)| * |(n : ℝ)| * ‖η₂ * L.ω₁‖ ≤ U ^ 2 * ‖η₂ * L.ω₁‖ := by gcongr
        _ = ‖η₂ * L.ω₁‖ * U ^ 2 := by ring
    have hE3 : ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ ≤ (‖η₂ * L.ω₂‖ / 2) * U ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_ofNat]
      calc |(n : ℝ)| ^ 2 / 2 * ‖η₂ * L.ω₂‖ ≤ U ^ 2 / 2 * ‖η₂ * L.ω₂‖ := by gcongr
        _ = (‖η₂ * L.ω₂‖ / 2) * U ^ 2 := by ring
    have htri : ‖E‖ ≤ ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)‖ +
        ‖(m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ + ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ := by
      dsimp only [E]
      calc ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
            (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖
          ≤ ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ +
            ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    dsimp only [B₀]
    linarith
  have hneg_re : -(3 * E.re) ≤ c_Φ_O * ‖z_lam‖ ^ 2 := by
    have hre_le : -E.re ≤ ‖E‖ := by
      have h1 : |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm E
      exact (neg_le_abs E.re).trans h1
    have hsq_nn : 0 ≤ ‖z_lam‖ ^ 2 := sq_nonneg _
    dsimp only [c_Φ_O]
    calc -(3 * E.re) = 3 * (-E.re) := by ring
      _ ≤ 3 * ‖E‖ := by linarith
      _ ≤ 3 * (B₀ * (K₀ * ‖z_lam‖) ^ 2) := by linarith
      _ = 3 * B₀ * K₀ ^ 2 * ‖z_lam‖ ^ 2 := by ring
      _ ≤ (3 * B₀ * K₀ ^ 2 + 1) * ‖z_lam‖ ^ 2 := by nlinarith
  rw [hPhi_norm, one_mul]
  exact Real.exp_le_exp.mpr hneg_re

/-- **Origin-Centered Entire-Function Factorization (`origin_factorization`):**
For any period `z_lam ∈ L.lattice` and lattice `L` with `L.g₂ = -4 A`, `L.g₃ = -4 B`, there exists
`0 < r_O ≤ rE A B` such that `Phi_O_fun A B L z_lam` is `AnalyticOnNhd ℂ` and nonvanishing on
`Metric.ball 0 r_O`, and for all `z ∈ Metric.ball 0 r_O`:
- `F0_O_fun z = Phi_O_fun A B L z_lam z * Theta0 L (z_lam + ellFun A B z)`
- `F1_O_fun z = Phi_O_fun A B L z_lam z * Theta1 L (z_lam + ellFun A B z)`
- `F2_O_fun A B z = Phi_O_fun A B L z_lam z * Theta2 L (z_lam + ellFun A B z)`. -/
theorem origin_factorization (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    {z_lam : ℂ} (hz_lam : z_lam ∈ L.lattice) :
    ∃ r_O : ℝ, 0 < r_O ∧ r_O ≤ rE A B ∧
      AnalyticOnNhd ℂ (Phi_O_fun A B L z_lam) (Metric.ball (0 : ℂ) r_O) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r_O,
        Phi_O_fun A B L z_lam z ≠ 0 ∧
        F0_O_fun z = Phi_O_fun A B L z_lam z * WeierstrassSigma.Theta0 L (z_lam + ellFun A B z) ∧
        F1_O_fun z = Phi_O_fun A B L z_lam z * WeierstrassSigma.Theta1 L (z_lam + ellFun A B z) ∧
        F2_O_fun A B z = Phi_O_fun A B L z_lam z * WeierstrassSigma.Theta2 L (z_lam + ellFun A B z) := by
  obtain ⟨r₁, hr₁_pos, hr₁_le, hbridge⟩ := uniformization_bridge A B L hg₂ hg₃
  have hTh1_an : AnalyticOnNhd ℂ (fun z => WeierstrassSigma.Theta1 L (z_lam + ellFun A B z))
      (Metric.ball (0 : ℂ) (rE A B)) := by
    intro z hz
    exact ((WeierstrassSigma.differentiable_Theta1 L).analyticAt _).comp
      (analyticAt_const.add (analyticOnNhd_ellFun A B z hz))
  have hTh1_ne0 : WeierstrassSigma.Theta1 L (z_lam + ellFun A B 0) ≠ 0 := by
    rw [ellFun_zero, add_zero]
    exact Theta1_lattice_ne_zero L hz_lam
  have hcont0 : ContinuousAt (fun z => WeierstrassSigma.Theta1 L (z_lam + ellFun A B z)) 0 :=
    (hTh1_an 0 (Metric.mem_ball_self (rE_pos A B))).continuousAt
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ∈ Metric.ball (0 : ℂ) r₁ ∧ WeierstrassSigma.Theta1 L (z_lam + ellFun A B z) ≠ 0 :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr₁_pos) (hcont0.eventually_ne hTh1_ne0)
  obtain ⟨r_O, hr_O_pos, hr_O_spec⟩ := Metric.nhds_basis_ball.mem_iff.mp hev
  have hr_O_le_r₁ : r_O ≤ r₁ := by
    by_contra hlt
    push Not at hlt
    have hmem : ((r₁ : ℂ)) ∈ Metric.ball (0 : ℂ) r_O := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]
      exact hlt
    have h1 := (hr_O_spec hmem).1
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos] at h1
    exact lt_irrefl r₁ h1
  have hr_O_le : r_O ≤ rE A B := hr_O_le_r₁.trans hr₁_le
  refine ⟨r_O, hr_O_pos, hr_O_le, ?_, ?_⟩
  · intro z hz
    have hz_rE : z ∈ Metric.ball (0 : ℂ) (rE A B) := Metric.ball_subset_ball hr_O_le hz
    exact (hTh1_an z hz_rE).inv (hr_O_spec hz).2
  · intro z hz
    have hTh1_ne : WeierstrassSigma.Theta1 L (z_lam + ellFun A B z) ≠ 0 := (hr_O_spec hz).2
    have hPhi_ne : Phi_O_fun A B L z_lam z ≠ 0 := inv_ne_zero hTh1_ne
    have hF1 : F1_O_fun z = Phi_O_fun A B L z_lam z * WeierstrassSigma.Theta1 L (z_lam + ellFun A B z) := by
      unfold F1_O_fun Phi_O_fun
      exact (inv_mul_cancel₀ hTh1_ne).symm
    by_cases hz0 : z = 0
    · subst hz0
      have hsig0 : WeierstrassSigma.sigma L z_lam = 0 := (WeierstrassSigma.sigma_zero_iff L z_lam).mpr hz_lam
      refine ⟨hPhi_ne, ?_, hF1, ?_⟩
      · simp [F0_O_fun, ellFun_zero, WeierstrassSigma.Theta0, hsig0]
      · simp [F2_O_fun, wFun_zero, ellFun_zero, WeierstrassSigma.Theta2, hsig0]
    · have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_norm_lt : ‖z‖ < r₁ := by
        have h1 := (hr_O_spec hz).1
        rwa [Metric.mem_ball, dist_zero_right] at h1
      have hz_rE : z ∈ Metric.ball (0 : ℂ) (rE A B) := Metric.ball_subset_ball hr_O_le hz
      have hw_ne : wFun A B z ≠ 0 := wFun_ne_zero_of_ne_zero A B hz_rE hz0
      obtain ⟨hell_not, hP_eq, hdP_eq⟩ := hbridge z hz_norm_pos hz_norm_lt
      have hz_sum_not : z_lam + ellFun A B z ∉ L.lattice := by
        intro hm
        have hsub := L.lattice.sub_mem hm hz_lam
        have : z_lam + ellFun A B z - z_lam = ellFun A B z := by ring
        rw [this] at hsub
        exact hell_not hsub
      have hsig_ne : WeierstrassSigma.sigma L (z_lam + ellFun A B z) ≠ 0 := by
        rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
      have hP_shift : L.weierstrassP (z_lam + ellFun A B z) = z / wFun A B z := by
        rw [add_comm, L.weierstrassP_add_coe (ellFun A B z) ⟨z_lam, hz_lam⟩, hP_eq]
      have hdP_shift : L.derivWeierstrassP (z_lam + ellFun A B z) / 2 = -1 / wFun A B z := by
        rw [add_comm, L.derivWeierstrassP_add_coe (ellFun A B z) ⟨z_lam, hz_lam⟩, hdP_eq]
      have hTh1_val : WeierstrassSigma.Theta1 L (z_lam + ellFun A B z) =
          (WeierstrassSigma.sigma L (z_lam + ellFun A B z)) ^ 3 * (-1 / wFun A B z) := by
        rw [WeierstrassSigma.Theta1_eq_of_notMem L hz_sum_not]
        linear_combination (WeierstrassSigma.sigma L (z_lam + ellFun A B z)) ^ 3 * hdP_shift
      have hTh0_val : WeierstrassSigma.Theta0 L (z_lam + ellFun A B z) =
          (WeierstrassSigma.sigma L (z_lam + ellFun A B z)) ^ 3 * (z / wFun A B z) := by
        rw [WeierstrassSigma.Theta0_eq_of_notMem L hz_sum_not, hP_shift]
      have hTh2_val : WeierstrassSigma.Theta2 L (z_lam + ellFun A B z) =
          (WeierstrassSigma.sigma L (z_lam + ellFun A B z)) ^ 3 := rfl
      refine ⟨hPhi_ne, ?_, hF1, ?_⟩
      · unfold F0_O_fun Phi_O_fun
        rw [hTh1_val, hTh0_val]
        field_simp [hsig_ne, hw_ne]
      · unfold F2_O_fun Phi_O_fun
        rw [hTh1_val, hTh2_val]
        field_simp [hsig_ne, hw_ne]

end OriginFactorization

/-! ## Section 3: Origin-Centered Evaluation Map (`originEvFormal`), Transport, and Integrality -/

section OriginEvalAndIntegrality

/-- Formal monomial series at the origin `O = [0 : 1 : 0]` for `(a₀, b, a)` with `a₀ + b ≤ d_H`
at multiplier `lam : ℂ`. Since `F1_O = 1`, this is
`(F0_O / F1_O)^{a₀} (F2_O / F1_O)^{d_H - a₀ - b} ∏_i (λ (p_i / q_i) + ℓ(z) + u_i)^{a_i}`. -/
noncomputable def originFormalMonomialSeries {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (a₀ b : ℕ) (a : Fin m → ℕ) : MvPolynomial (Fin m) (PowerSeries ℂ) :=
  MvPolynomial.C (F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)) *
  ∏ i : Fin m,
    (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
      MvPolynomial.X i) ^ (a i)

/-- Truncated-logarithm monomial series at the origin `O = [0 : 1 : 0]` for `(a₀, b, a)`
with `a₀ + b ≤ d_H` at multiplier `lam : ℂ`. -/
noncomputable def originBLMonomialSeries {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ) (N : Fin m → ℕ)
    (a₀ b : ℕ) (a : Fin m → ℕ) : MvPolynomial (Fin m) (PowerSeries ℂ) :=
  MvPolynomial.C (F0_O ^ a₀ * F1_O ^ b * (F2_O A B) ^ (d_H - a₀ - b)) *
  ∏ i : Fin m,
    (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
      MvPolynomial.X i) ^ (a i)

/-- Origin-centered formal evaluation linear map `originEvFormal : S →ₗ[ℂ] (Fin K × Fin J → ℂ)`
evaluating each basis monomial at `z_lam = λ u ∈ L.lattice` and extracting `[z^t u^α]`. -/
noncomputable def originEvFormal {m K J d_H : ℕ}
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    ConcreteSectionSpace m d_H wR hwR H →ₗ[ℂ] (Fin K × Fin J → ℂ) where
  toFun f lj :=
    ∑ c : ConcreteBasisIdx m d_H wR hwR H,
      f c *
        PowerSeries.coeff (idx lj.2).1
          ((originFormalMonomialSeries A B d_H (lam lj.1) p q
              (basisA0 c) (basisB c) (basisA c)).coeff
            (Finsupp.equivFunOnFinite.symm (idx lj.2).2))
  map_add' f g := by
    ext lj
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    ext lj
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp] theorem originEvFormal_concreteBasis {m K J d_H : ℕ}
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (c : ConcreteBasisIdx m d_H wR hwR H) (l : Fin K) (j : Fin J) :
    originEvFormal wR hwR H A B lam p q idx (concreteBasis c) (l, j) =
      PowerSeries.coeff (idx j).1
        ((originFormalMonomialSeries A B d_H (lam l) p q
            (basisA0 c) (basisB c) (basisA c)).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
  unfold originEvFormal concreteBasis
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Pi.single_eq_of_ne hc']
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- Exact `T^{(1)}` transport for `originEvBL := globalJetAuto idx τ (fun _ => 1) ∘ originEvFormal`. -/
theorem originEvBL_eq_coeff {m K d_H : ℕ}
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, wR i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (c : ConcreteBasisIdx m d_H wR hwR H)
    (l : Fin K)
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let idx := ivJetIdx v₀ θ wR I_V
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let ev_BL :=
      (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).mulVecLin.comp
        (originEvFormal wR hwR H A B lam p q idx)
    ev_BL (concreteBasis c) (l, j) =
      PowerSeries.coeff (idx j).1
        ((originBLMonomialSeries A B d_H (lam l) p q N
            (basisA0 c) (basisB c) (basisA c)).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
  dsimp only
  let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
    (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
  let idx := ivJetIdx v₀ θ wR I_V
  let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
  have hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0 := by
    intro i n hn
    change PowerSeries.coeff n ((tauSeries A B (N i)).map (Rat.castHom ℂ)) = 0
    rw [PowerSeries.coeff_map, coeff_tauSeries_eq_zero A B (N i) n hn, map_zero]
  change ((globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).mulVec
      (originEvFormal wR hwR H A B lam p q idx (concreteBasis c))) (l, j) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [globalJetAuto, Matrix.of_apply, ↓reduceIte, blockJetAuto, Matrix.mul_apply]
    simp_rw [originEvFormal_concreteBasis]
    have hT2_id : ∀ j' k' : Fin I_V.card,
        T2Matrix idx (1 : PowerSeries ℂ) j' k' = if j' = k' then 1 else 0 := by
      intro j' k'
      unfold T2Matrix T2Entry
      by_cases hα : (idx j').2 = (idx k').2
      · by_cases hle : (idx k').1 ≤ (idx j').1
        · simp only [PowerSeries.coeff_one]
          by_cases hsub : (idx j').1 - (idx k').1 = 0
          · have heq_t : (idx j').1 = (idx k').1 := by omega
            have heq_idx : idx j' = idx k' := Prod.ext heq_t hα
            have hjk : j' = k' := ivJetIdx_injective v₀ θ wR I_V heq_idx
            simp [hjk]
          · have hne : j' ≠ k' := by
              intro h; subst h; exact hsub (Nat.sub_self _)
            simp [hα, hle, hsub, hne]
        · have hne : j' ≠ k' := by intro h; subst h; exact hle le_rfl
          simp [hle, hne]
      · have hne : j' ≠ k' := by intro h; subst h; exact hα rfl
        simp [hα, hne]
    have hstep1 :
        ∑ k : Fin I_V.card,
          (∑ s : Fin I_V.card, T2Matrix idx (1 : PowerSeries ℂ) j s * T1Matrix idx τ s k) *
            PowerSeries.coeff (idx k).1
              ((originFormalMonomialSeries A B d_H (lam l) p q
                  (basisA0 c) (basisB c) (basisA c)).coeff
                (Finsupp.equivFunOnFinite.symm (idx k).2)) =
        ∑ k : Fin I_V.card,
          T1Matrix idx τ j k *
            PowerSeries.coeff (idx k).1
              ((originFormalMonomialSeries A B d_H (lam l) p q
                  (basisA0 c) (basisB c) (basisA c)).coeff
                (Finsupp.equivFunOnFinite.symm (idx k).2)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [hT2_id j j]; simp
      · intro s _ hs
        simp [hT2_id j s, Ne.symm hs]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hstep1, ← coeff_mvPoly_aeval_subst_eq_sum_T1 hv₀ hθ hH wR hwR N hN τ hτ
      (originFormalMonomialSeries A B d_H (lam l) p q (basisA0 c) (basisB c) (basisA c)) j]
    congr 3
    unfold originFormalMonomialSeries originBLMonomialSeries
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    refine congrArg (MvPolynomial.C _ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
    congr 1
    rw [← add_assoc, ← map_add, add_assoc, ellSeriesComplex_add_tauSeries A B (N i)]
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [globalJetAuto, Ne.symm hl']
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Bijectivity of `globalJetAuto idx τ (fun _ => 1)` and nonzero minor extraction for
`originEvFormal`. -/
theorem origin_minor_extraction {m K J M_H : ℕ}
    {S : Type*} [AddCommGroup S] [Module ℂ S] {ι : Type*}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (A B : ℤ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (e_row : Fin K × Fin J ≃ Fin M_H)
    (ev_formal : S →ₗ[ℂ] (Fin K × Fin J → ℂ))
    (hsurj : Function.Surjective ev_formal)
    (basis : ι → S) (hspan : Submodule.span ℂ (Set.range basis) = ⊤) :
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let ev_BL : S →ₗ[ℂ] (Fin K × Fin J → ℂ) :=
      (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).mulVecLin.comp ev_formal
    Function.Surjective ev_BL ∧
      ∃ col : Fin M_H → ι,
        (Matrix.of (fun i j : Fin M_H => ev_BL (basis (col j)) (e_row.symm i))).det ≠ 0 := by
  intro τ ev_BL
  have hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0 := by
    intro i n hn
    change PowerSeries.coeff n ((tauSeries A B (N i)).map (Rat.castHom ℂ)) = 0
    rw [PowerSeries.coeff_map, coeff_tauSeries_eq_zero A B (N i) n hn, map_zero]
  have hdet_one : (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).det = 1 := by
    have h := det_globalJetAuto_mul v₀ θ hv₀ hθ w N hN τ hτ
      (fun _ : Fin K => (1 : PowerSeries ℂ)) idx hinj hmono 1
    simp only [mul_one, Matrix.det_one, map_one, one_pow, Finset.prod_const_one] at h
    exact h
  have hbij : Function.Bijective
      (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).mulVecLin :=
    mulVecLin_bijective_of_det_ne_zero (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))) (by rw [hdet_one]; exact one_ne_zero)
  have hsurj_BL : Function.Surjective ev_BL := hbij.surjective.comp hsurj
  refine ⟨hsurj_BL, ?_⟩
  let reindex : (Fin K × Fin J → ℂ) →ₗ[ℂ] (Fin M_H → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ e_row.symm).toLinearMap
  have hsurj_re : Function.Surjective (reindex.comp ev_BL) :=
    (LinearEquiv.funCongrLeft ℂ ℂ e_row.symm).surjective.comp hsurj_BL
  exact MatrixTransport.exists_nonzero_minor_of_surjective (reindex.comp ev_BL) hsurj_re basis hspan

/-! ### Private `O_ring` closure helpers for `PowerSeries ℂ` -/

private lemma sp_coeff_add {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f g : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f))
    (hg : ∀ n, O_ring (PowerSeries.coeff n g)) (n : ℕ) :
    O_ring (PowerSeries.coeff n (f + g)) := by
  rw [map_add]; exact singlePlace_add hamb (hf n) (hg n)

private lemma sp_coeff_mul {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f g : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f))
    (hg : ∀ n, O_ring (PowerSeries.coeff n g)) (n : ℕ) :
    O_ring (PowerSeries.coeff n (f * g)) := by
  rw [PowerSeries.coeff_mul]
  exact singlePlace_sum hamb _ _ fun p _ => singlePlace_mul hamb (hf p.1) (hg p.2)

private lemma sp_coeff_pow {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f)) (k n : ℕ) :
    O_ring (PowerSeries.coeff n (f ^ k)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact singlePlace_one hamb
    · exact singlePlace_zero hamb
  | succ k ih =>
    rw [pow_succ]
    exact sp_coeff_mul hamb ih hf n

private lemma sp_coeff_prod {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, ∀ n, O_ring (PowerSeries.coeff n (f i))) (n : ℕ) :
    O_ring (PowerSeries.coeff n (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact singlePlace_one hamb
    · exact singlePlace_zero hamb
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact sp_coeff_mul hamb (hf a (Finset.mem_insert_self _ _))
      (fun k => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) k) n

private lemma sp_coeff_C {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x : ℂ} (hx : O_ring x) (n : ℕ) :
    O_ring (PowerSeries.coeff n (PowerSeries.C x)) := by
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hx
  · exact singlePlace_zero hamb

private lemma sp_coeff_intRange {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f : PowerSeries ℂ} (hf : ∀ n, PowerSeries.coeff n f ∈ Set.range (Int.cast : ℤ → ℂ)) (n : ℕ) :
    O_ring (PowerSeries.coeff n f) := by
  obtain ⟨k, hk⟩ := hf n
  rw [← hk]
  exact singlePlace_intCast hamb k

private lemma sp_coeff_lcmUpto_mul_GTrunc {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) (N n : ℕ) :
    O_ring (PowerSeries.coeff n (PowerSeries.C (Nat.lcmUpto N : ℂ) * GTruncComplex A B N)) := by
  obtain ⟨P, hP⟩ := lcmUpto_smul_G_trunc_mem_int A B N
  have hEq : PowerSeries.coeff n (PowerSeries.C (Nat.lcmUpto N : ℂ) * GTruncComplex A B N) =
      ((P.coeff n : ℤ) : ℂ) := by
    rw [PowerSeries.coeff_C_mul]
    unfold GTruncComplex
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have hcoeff := congrArg (fun Q : Polynomial ℚ => Q.coeff n) hP
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_smul, smul_eq_mul] at hcoeff
    have hcast := congrArg (Rat.castHom ℂ) hcoeff
    simp only [map_intCast, map_mul, map_natCast] at hcast
    exact hcast.symm
  rw [hEq]
  exact singlePlace_intCast hamb _

private lemma mvPoly_coeff_prod_C_add_X_pow_eq_zero_origin {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (c : Fin m → R) (a α : Fin m → ℕ) (hnot : ¬ ∀ i : Fin m, α i ≤ a i) :
    (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).coeff
        (Finsupp.equivFunOnFinite.symm α) = 0 := by
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hdeg : (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).degreeOf i₀ ≤ a i₀ := by
    calc (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).degreeOf i₀
        ≤ ∑ i : Fin m, ((MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).degreeOf i₀ :=
          MvPolynomial.degreeOf_prod_le _ _ _
      _ ≤ ∑ i : Fin m, if i = i₀ then a i else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ((MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).degreeOf i₀
              ≤ a i * (MvPolynomial.C (c i) + MvPolynomial.X i).degreeOf i₀ :=
                MvPolynomial.degreeOf_pow_le _ _ _
            _ ≤ a i * max ((MvPolynomial.C (c i)).degreeOf i₀) ((MvPolynomial.X i).degreeOf i₀) :=
                Nat.mul_le_mul_left _ (MvPolynomial.degreeOf_add_le _ _ _)
            _ = if i = i₀ then a i else 0 := by
                rw [MvPolynomial.degreeOf_C, zero_max, MvPolynomial.degreeOf_X]
                by_cases h : i = i₀
                · subst h; simp
                · simp [h, Ne.symm h]
      _ = a i₀ := by simp
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm α ∈
      (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle_deg := MvPolynomial.le_degreeOf_of_mem_support i₀ hmem
  have hval : (Finsupp.equivFunOnFinite.symm α) i₀ = α i₀ := rfl
  omega

/-- **Arithmetic Integrality for Origin-Centered Period Evaluation (`origin_cond3_integrality`):**
If `lam l ∈ O_ring` for all `l : Fin K`, then every scaled entry of `originEvBL` lies in `O_ring`,
with ZERO `Y₀ ∈ F` assumption! -/
theorem origin_cond3_integrality {e m K d_H : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring)
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam : Fin K → ℂ)
    (hlam_O : ∀ l : Fin K, O_ring (lam l))
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i : Fin m, 0 < q i)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, wR i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (l : Fin K)
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card)
    (c : ConcreteBasisIdx m d_H wR hwR H) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
    let idx := ivJetIdx v₀ θ wR I_V
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let ev_BL :=
      (globalJetAuto idx τ (fun _ : Fin K => (1 : PowerSeries ℂ))).mulVecLin.comp
        (originEvFormal wR hwR H A B lam p q idx)
    O_ring ((∏ i : Fin m, (q i : ℂ) ^ ((e_IV j).1 i.succ))⁻¹ *
      ev_BL (concreteBasis c) (l, j) *
      (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i))) := by
  dsimp only
  let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
    (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
  let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
  let idx := ivJetIdx v₀ θ wR I_V
  rw [originEvBL_eq_coeff hv₀ hθ hH wR hwR A B lam p q N hN c l j]
  unfold originBLMonomialSeries
  rw [MvPolynomial.coeff_C_mul]
  let α : Fin m → ℕ := (idx j).2
  change O_ring ((∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ * _ * _)
  by_cases hle : ∀ i : Fin m, α i ≤ basisA c i
  · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (basisA c) α hle]
    let scale_c : ℂ :=
      (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
      (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i))
    have hscale_factor :
        scale_c =
          (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
          (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i - α i)) := by
      dsimp only [scale_c]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
      have hsplit : basisA c i = α i + (basisA c i - α i) := (Nat.add_sub_of_le (hle i)).symm
      conv_lhs => rw [hsplit, pow_add, mul_pow]
      field_simp [hqi]
    have hmul_eq :
        (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
          PowerSeries.coeff (idx j).1
            ((F0_O ^ basisA0 c * F1_O ^ basisB c * (F2_O A B) ^ (d_H - basisA0 c - basisB c)) *
             ∏ i : Fin m,
               ((basisA c i).choose (α i) : PowerSeries ℂ) *
                 (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                   (basisA c i - α i)) *
          (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) =
        (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
          PowerSeries.coeff (idx j).1
            ((F0_O ^ basisA0 c * F1_O ^ basisB c * (F2_O A B) ^ (d_H - basisA0 c - basisB c)) *
             ∏ i : Fin m,
               ((basisA c i).choose (α i) : PowerSeries ℂ) *
                 (PowerSeries.C (lam l * (p i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) +
                   PowerSeries.C (q i : ℂ) *
                     (PowerSeries.C (Nat.lcmUpto (N i) : ℂ) * GTruncComplex A B (N i))) ^
                   (basisA c i - α i)) := by
      have hpull :
          (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
            PowerSeries.coeff (idx j).1
              ((F0_O ^ basisA0 c * F1_O ^ basisB c * (F2_O A B) ^ (d_H - basisA0 c - basisB c)) *
               ∏ i : Fin m,
                 ((basisA c i).choose (α i) : PowerSeries ℂ) *
                   (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                     (basisA c i - α i)) *
            (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) =
          (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
            ((∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i - α i)) *
              PowerSeries.coeff (idx j).1
                ((F0_O ^ basisA0 c * F1_O ^ basisB c * (F2_O A B) ^ (d_H - basisA0 c - basisB c)) *
                 ∏ i : Fin m,
                   ((basisA c i).choose (α i) : PowerSeries ℂ) *
                     (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                       (basisA c i - α i))) := by
        rw [mul_right_comm, show (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
            (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) = scale_c from rfl,
          hscale_factor, mul_assoc]
      rw [hpull]
      congr 1
      rw [← PowerSeries.coeff_C_mul]
      congr 1
      rw [mul_left_comm]
      congr 1
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
      rw [mul_left_comm]
      congr 1
      rw [map_pow, ← mul_pow]
      congr 1
      rw [mul_add, ← map_mul, map_mul PowerSeries.C (q i : ℂ)]
      refine congr_arg₂ (· + ·) ?_ (mul_assoc _ _ _)
      congr 1
      field_simp [hqi]
    rw [hmul_eq]
    refine singlePlace_mul hamb ?_ ?_
    · exact singlePlace_prod hamb Finset.univ _ fun i _ =>
        singlePlace_pow hamb (singlePlace_natCast hamb _) _
    · refine sp_coeff_mul hamb ?_ ?_ (idx j).1
      · refine sp_coeff_mul hamb
          (sp_coeff_mul hamb
            (sp_coeff_pow hamb (sp_coeff_intRange hamb coeff_F0_O_mem_intRange) _)
            (sp_coeff_pow hamb (sp_coeff_intRange hamb coeff_F1_O_mem_intRange) _))
          (sp_coeff_pow hamb (sp_coeff_intRange hamb (coeff_F2_O_mem_intRange A B)) _)
      · refine sp_coeff_prod hamb Finset.univ _ fun i _ => ?_
        refine sp_coeff_mul hamb ?_ ?_
        · intro n
          have : (((basisA c i).choose (α i) : ℕ) : PowerSeries ℂ) =
              PowerSeries.C (((basisA c i).choose (α i) : ℕ) : ℂ) := by simp
          rw [this]
          exact sp_coeff_C hamb (singlePlace_natCast hamb _) n
        · refine sp_coeff_pow hamb ?_ _
          refine sp_coeff_add hamb
            (sp_coeff_C hamb
              (singlePlace_mul hamb (singlePlace_mul hamb (hlam_O l) (singlePlace_intCast hamb (p i)))
                (singlePlace_natCast hamb _)))
            (sp_coeff_mul hamb
              (sp_coeff_C hamb (singlePlace_natCast hamb (q i)))
              (sp_coeff_lcmUpto_mul_GTrunc hamb A B (N i)))
  · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero_origin _ (basisA c) α hle, mul_zero, map_zero,
      mul_zero, zero_mul]
    exact singlePlace_zero hamb

end OriginEvalAndIntegrality

/-! ## Section 4: Analytic `Φ_O`-Factorization and `G_entire` Row Expansion -/

section OriginAnalyticExpansion

/-- Determinant factorization for block-diagonal `T2Matrix idx (phiSeries l ^ d_H)`
in the origin-centered period case. -/
theorem det_factor_phi_O_blockDiag
    {m K J M_H : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (A B : ℤ) (L : PeriodPair) (d_H : ℕ)
    (z_lam : Fin K → ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (e_row : Fin K × Fin J ≃ Fin M_H)
    (phiSeries : Fin K → PowerSeries ℂ)
    (hphi0 : ∀ l : Fin K, PowerSeries.constantCoeff (phiSeries l) = Phi_O_fun A B L (z_lam l) 0)
    (A_H B_H : Matrix (Fin M_H) (Fin M_H) ℂ)
    (hfactor : ∀ (l : Fin K) (j_row : Fin J) (c : Fin M_H),
      A_H (e_row (l, j_row)) c =
        ∑ k : Fin J, T2Matrix idx (phiSeries l ^ d_H) j_row k * B_H (e_row (l, k)) c)
    {C_Φ_pt : ℝ} (_hC_Φ_pt : 0 ≤ C_Φ_pt)
    (hΦ_pt_le : ∀ l : Fin K, ‖Phi_O_fun A B L (z_lam l) 0‖ ≤ C_Φ_pt) :
    let Φ_mult : ℂ := ∏ l : Fin K, ((Phi_O_fun A B L (z_lam l) 0) ^ d_H) ^ J
    A_H.det = B_H.det * Φ_mult ∧ ‖Φ_mult‖ ≤ C_Φ_pt ^ (d_H * (K * J)) := by
  intro Φ_mult
  let T : Fin K → Matrix (Fin J) (Fin J) ℂ := fun l => T2Matrix idx (phiSeries l ^ d_H)
  let c : Fin K → ℂ := fun l => (Phi_O_fun A B L (z_lam l) 0) ^ d_H
  have hlow : ∀ l : Fin K, ∀ i j : Fin J, i < j → T l i j = 0 := fun l =>
    T2Matrix_isLowerTriangular v₀ θ hv₀ w (phiSeries l ^ d_H) idx hinj hmono
  have hdiag : ∀ l : Fin K, ∀ i : Fin J, T l i i = c l := by
    intro l i
    change T2Matrix idx (phiSeries l ^ d_H) i i = c l
    rw [T2Matrix_diag, map_pow, hphi0 l]
  let blockT : Matrix (Fin K × Fin J) (Fin K × Fin J) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then T p.1 p.2 q.2 else 0
  have hmat : A_H.submatrix e_row e_row = blockT * (B_H.submatrix e_row e_row) := by
    ext ⟨l, j_row⟩ q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, blockT, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]
      exact hfactor l j_row (e_row q)
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hl']
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  have hdet_eq : A_H.det = B_H.det * Φ_mult := by
    have h1 := MatrixTransport.det_blockDiag_lowerTriangular_mul T c hlow hdiag
      (B_H.submatrix e_row e_row)
    change (blockT * B_H.submatrix e_row e_row).det = Φ_mult * (B_H.submatrix e_row e_row).det at h1
    rw [← hmat, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at h1
    rw [h1, mul_comm]
  refine ⟨hdet_eq, ?_⟩
  dsimp only [Φ_mult]
  rw [norm_prod]
  calc ∏ l : Fin K, ‖((Phi_O_fun A B L (z_lam l) 0) ^ d_H) ^ J‖
      = ∏ l : Fin K, (‖Phi_O_fun A B L (z_lam l) 0‖ ^ d_H) ^ J := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [norm_pow, norm_pow]
    _ ≤ ∏ _l : Fin K, (C_Φ_pt ^ d_H) ^ J := by
        gcongr with l
        exact hΦ_pt_le l
    _ = C_Φ_pt ^ (d_H * (K * J)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
        congr 1; ring

set_option maxHeartbeats 2400000 in
/-- **Analytic `Φ_O`-Factorization & `G_entire` Row Expansion (`origin_cond4_analytic`):**
For any extracted `M_H × M_H` minor `A_H` of `originEvBL` at period centres `z_lam l = lam l * u ∈ L.lattice`,
proves all analytic factorization, row-expansion, Cauchy bound, and prefactor inequalities needed for
`Section567Pipeline.step_bounds_of_arith_and_analytic`. -/
theorem origin_cond4_analytic
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    {C_0 C_Φ c_Φ C_Θ c_Θ C_tot c_τ r_E' : ℝ}
    {C_ε R_2 : ℕ → ℝ}
    (hC_0 : 0 < C_0) (hC_Φ : 1 ≤ C_Φ) (hc_Φ : 0 < c_Φ)
    (hC_Θ : 1 ≤ C_Θ) (_hc_Θ : 0 < c_Θ) (hc_τ : 0 < c_τ)
    (hC_ε_ge1 : ∀ k, 1 ≤ C_ε k)
    (hR_2_eq : ∀ k, R_2 k = 4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4))
    (hstep3_slack : ∀ k : ℕ, 4 ≤ k →
      c_Φ * (k : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 k) ^ 2 ≤
        (C_tot - 1) * (k : ℝ) ^ e)
    {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2)
    (hρ₀_tau : P.ρ₀ ≤ min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / (P.κ₀ : ℝ))))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (w : Fin P.m → ℕ)
    (hw_def : w = fun i => Nat.ceil (Real.log (q i : ℝ)))
    (hw_min : P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ))
    (hw_mono : ∀ i j : Fin P.m, i ≤ j → w i ≤ w j)
    (hw1_thresh : (P.C_w : ℝ) *
      Real.log (4 * max 1 (c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) <
        (w ⟨0, P.hm_pos⟩ : ℝ))
    {H ε : ℝ} (hε : 0 < ε) (hH_ge1 : 1 ≤ H)
    (hH_pref : ((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2 ≤ H)
    (lam z_lam : Fin P.K → ℂ)
    (hz_eq : ∀ l : Fin P.K, z_lam l = lam l * (u : ℂ))
    (hz_lat : ∀ l : Fin P.K, z_lam l ∈ L.lattice)
    (hlam_norm : ∀ l : Fin P.K, ‖lam l‖ ≤ c_τ * (P.K : ℝ) ^ ((e : ℝ) / 2))
    (hz_norm : ∀ l : Fin P.K, ‖z_lam l‖ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2)) :
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 hw_def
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
    let ev_formal := originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx
    let ev_BL :=
      (globalJetAuto idx τ (fun _ : Fin P.K => (1 : PowerSeries ℂ))).mulVecLin.comp ev_formal
    ∀ col : Fin M_H → ConcreteBasisIdx P.m d_H wR hwR_pos H,
      let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
        Matrix.of (fun r c => ev_BL (concreteBasis (col c)) (e_row.symm r))
      ∃ (ι_exp : Type) (_ : DecidableEq ι_exp)
        (phiSeries : Fin P.K → PowerSeries ℂ)
        (B_H : Matrix (Fin M_H) (Fin M_H) ℂ)
        (S_row : Fin M_H → Finset ι_exp)
        (ξ : (r : Fin M_H) → ι_exp → ℂ)
        (v_mat : (r : Fin M_H) → ι_exp → (Fin M_H → ℂ))
        (w_tau : (Fin M_H → ι_exp) → Fin M_H → ℝ)
        (β : (Fin M_H → ι_exp) → Fin M_H → (Fin P.m → ℕ))
        (γ : (Fin M_H → ι_exp) → Fin M_H → ℕ → ℂ)
        (C_ξ C₁ : ℝ),
        0 < C_ξ ∧ 0 < C₁ ∧
        (∀ l : Fin P.K, PowerSeries.constantCoeff (phiSeries l) = Phi_O_fun A B L (z_lam l) 0) ∧
        (∀ (l : Fin P.K) (j_row : Fin I_V.card) (c : Fin M_H),
          A_H (e_row (l, j_row)) c =
            ∑ k : Fin I_V.card,
              T2Matrix idx (phiSeries l ^ d_H) j_row k * B_H (e_row (l, k)) c) ∧
        (∀ r c : Fin M_H, B_H r c = ∑ s ∈ S_row r, ξ r s * v_mat r s c) ∧
        (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, 0 ≤ w_tau f r) ∧
        (∀ f ∈ Fintype.piFinset S_row,
          ‖∏ r : Fin M_H, ξ r (f r)‖ ≤ C_ξ * Real.exp (-ν * ∑ r : Fin M_H, w_tau f r)) ∧
        (let w_alpha : Fin M_H → ℝ :=
          fun r => ∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ)
         ∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H,
          w_alpha r + w_tau f r ≤ (P.A : ℝ) * H → β f r ∈ B_A) ∧
        (∀ f ∈ Fintype.piFinset S_row, ∀ r c : Fin M_H,
          v_mat r (f r) c = ∑' k : ℕ, γ f r k *
            G_entire_taylor_coeff L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
              (β f r) k) ∧
        (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ,
          ‖γ f r k‖ ≤ C₁ * (R_2 P.K / 4) ^ k) ∧
        (let M_max : ℝ :=
           (C_Θ * Real.exp (c_Θ * (R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
             (2 * R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
         let C_Φ_pt : ℝ := C_Φ * Real.exp (c_Φ * (P.K : ℝ) ^ e)
         let C_Φ_all : ℝ := C_Φ_pt ^ (d_H * M_H)
         let E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
           Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
         Real.log (C_Φ_all * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
             (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) /
             ((M_H : ℝ) * H) ≤ E_err + ε) := by
  dsimp only
  let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
  let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 hw_def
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
  let ev_formal := originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx
  let ev_BL :=
    (globalJetAuto idx τ (fun _ : Fin P.K => (1 : PowerSeries ℂ))).mulVecLin.comp ev_formal
  intro col
  let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
    Matrix.of (fun r c => ev_BL (concreteBasis (col c)) (e_row.symm r))
  have hH_pos : 0 < H := by linarith
  have hν_pos : 0 < ν := by
    have : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    linarith
  have hw1_ge1 : 1 ≤ wR ⟨0, P.hm_pos⟩ := le_trans P.hW_min_ge1 hw_min
  have hw_le_all : ∀ i : Fin P.m, wR ⟨0, P.hm_pos⟩ ≤ wR i := fun i => by
    dsimp only [wR]
    exact_mod_cast hw_mono ⟨0, P.hm_pos⟩ i (Nat.zero_le _)
  have hw_ge1_all : ∀ i : Fin P.m, 1 ≤ wR i := fun i => le_trans hw1_ge1 (hw_le_all i)
  have hρ₀_lt_rE : P.ρ₀ < rE A B := by
    have h1 : P.ρ₀ ≤ rE A B / 4 := hρ₀_tau.trans (min_le_left _ _)
    linarith [rE_pos A B]
  have hρ₀_ball_sub : Metric.closedBall (0 : ℂ) P.ρ₀ ⊆ Metric.ball (0 : ℂ) (rE A B) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hρ₀_lt_rE
  -- Origin factorization for each period centre z_lam l ∈ L.lattice
  have hO_fac : ∀ l : Fin P.K,
      ∃ r_O : ℝ, 0 < r_O ∧ r_O ≤ rE A B ∧
        AnalyticOnNhd ℂ (Phi_O_fun A B L (z_lam l)) (Metric.ball (0 : ℂ) r_O) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r_O,
          F0_O_fun z = Phi_O_fun A B L (z_lam l) z * WeierstrassSigma.Theta0 L (z_lam l + ellFun A B z) ∧
          F1_O_fun z = Phi_O_fun A B L (z_lam l) z * WeierstrassSigma.Theta1 L (z_lam l + ellFun A B z) ∧
          F2_O_fun A B z = Phi_O_fun A B L (z_lam l) z * WeierstrassSigma.Theta2 L (z_lam l + ellFun A B z) := by
    intro l
    obtain ⟨r_O, hr_pos, hr_le, hPhi_an, hall⟩ := origin_factorization A B L hg₂ hg₃ (hz_lat l)
    exact ⟨r_O, hr_pos, hr_le, hPhi_an, fun z hz => ⟨(hall z hz).2.1, (hall z hz).2.2.1, (hall z hz).2.2.2⟩⟩
  let phiSeries : Fin P.K → PowerSeries ℂ :=
    fun l => taylorSeriesAtZero (Phi_O_fun A B L (z_lam l))
  let wFun_l : Fin P.K → ℂ → ℂ := fun l z => z_lam l + ellFun A B z
  let eps_li : Fin P.K → Fin P.m → ℂ → ℂ := fun l i z => epsFun A B u (lam l) (p i) (q i) (N i) z
  have hwFun_an : ∀ l : Fin P.K, AnalyticOnNhd ℂ (wFun_l l) (Metric.ball (0 : ℂ) (rE A B)) := by
    intro l z hz
    exact analyticAt_const.add (analyticOnNhd_ellFun A B z hz)
  have heps_an : ∀ l : Fin P.K, ∀ i : Fin P.m, AnalyticOnNhd ℂ (eps_li l i) (Metric.ball (0 : ℂ) (rE A B)) := by
    intro l i z hz
    exact analyticAt_const.add (analyticOnNhd_tauFun A B (N i) z hz)
  have hTheta0_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta0 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  have hTheta1_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta1 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta1 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  have hTheta2_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta2 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta2 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  let B_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
    Matrix.of fun r c =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      taylorCoeff t (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
        ∏ i : Fin P.m,
          (Nat.choose (basisA (col c) i) (α i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i))
  let S_pert : Finset (Fin P.m → ℕ) := weightedSimplex wR hwR_pos H
  let S_row : Fin M_H → Finset ((Fin P.m → ℕ) × ℕ) :=
    fun r => S_pert ×ˢ Finset.range ((idx (e_row.symm r).2).1 + 1)
  let ξ : Fin M_H → ((Fin P.m → ℕ) × ℕ) → ℂ :=
    fun r st =>
      let lj := e_row.symm r
      let l := lj.1
      let α := (idx lj.2).2
      taylorCoeff st.2 (fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + st.1 i) (α i) : ℂ) * (eps_li l i z) ^ (st.1 i))
  let v_mat : Fin M_H → ((Fin P.m → ℕ) × ℕ) → (Fin M_H → ℂ) :=
    fun r st c =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      taylorCoeff (t - st.2) (fun z =>
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
          (fun i => α i + st.1 i) (wFun_l l z))
  let w_tau : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → ℝ :=
    fun f r => ∑ i : Fin P.m, wR i * ((f r).1 i : ℝ)
  let β : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → (Fin P.m → ℕ) :=
    fun f r i => (idx (e_row.symm r).2).2 i + (f r).1 i
  let γ : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → ℕ → ℂ :=
    fun f r k =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      taylorCoeff (t - (f r).2) (fun z => (wFun_l l z) ^ k)
  let C_eps_nu : ℝ := max 1 (c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)
  have hC_eps_nu_ge1 : 1 ≤ C_eps_nu := le_max_left _ _
  have hC_eps_nu_pos : 0 < C_eps_nu := lt_of_lt_of_le zero_lt_one hC_eps_nu_ge1
  have h1_div_ρ₀_ge1 : 1 ≤ 1 / P.ρ₀ := by
    rw [one_le_div P.hρ₀_pos]; linarith [P.hρ₀_le_half]
  have h1_div_ρ₀_pos : 0 < 1 / P.ρ₀ := div_pos zero_lt_one P.hρ₀_pos
  have hR2_ge1 : 1 ≤ R_2 P.K := by
    rw [hR_2_eq P.K]
    have : 0 ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) := mul_nonneg hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  let C₁ : ℝ := (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))
  let C_ξ : ℝ := ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) ^ M_H
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos h1_div_ρ₀_pos _
  have hC_ξ_pos : 0 < C_ξ :=
    pow_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos h1_div_ρ₀_pos _)) M_H
  refine ⟨(Fin P.m → ℕ) × ℕ, inferInstance, phiSeries, B_H, S_row, ξ, v_mat, w_tau, β, γ, C_ξ, C₁,
    hC_ξ_pos, hC₁_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- constantCoeff (phiSeries l) = Phi_O_fun A B L (z_lam l) 0
    intro l
    exact constantCoeff_taylorSeriesAtZero _
  · -- Φ_O-factorization A_H = T2Matrix(phiSeries^d_H) * B_H
    intro l j_row c
    have hN_trunc : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N i + 1 : ℕ) : ℝ) :=
      truncation_weight_lt_of_v0_kappa0 P.hv₀_pos P.hv₀_κ₀ wR hwR_pos N (fun _ => rfl)
    dsimp only [A_H, Matrix.of_apply]
    rw [Equiv.symm_apply_apply]
    rw [originEvBL_eq_coeff P.hv₀_pos P.hθ0 hH_pos.le wR hwR_pos A B lam p q N hN_trunc
      (col c) l j_row]
    unfold originBLMonomialSeries
    rw [MvPolynomial.coeff_C_mul]
    obtain ⟨r_O, hr_pos, _, hPhi_an, hfac_ball⟩ := hO_fac l
    have hPhi_an0 : AnalyticAt ℂ (Phi_O_fun A B L (z_lam l)) 0 :=
      hPhi_an 0 (Metric.mem_ball_self hr_pos)
    have hF0_fac : F0_O =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta0 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F0_O_fun, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta0_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).1
    have hF1_fac : F1_O =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta1 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F1_O_fun, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta1_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).2.1
    have hF2_fac : F2_O A B =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta2 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F2_O_fun A B, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta2_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).2.2
    have hTheta_prod_ser :
        F0_O ^ basisA0 (col c) * F1_O ^ basisB (col c) *
          (F2_O A B) ^ (d_H - basisA0 (col c) - basisB (col c)) =
        (phiSeries l) ^ d_H *
          taylorSeriesAtZero (fun z =>
            (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
            (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
            (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) := by
      rw [hF0_fac, hF1_fac, hF2_fac, mul_pow, mul_pow, mul_pow]
      have hab : basisA0 (col c) + basisB (col c) ≤ d_H := basisA0_add_basisB_le (col c)
      have hphi_pow : (phiSeries l) ^ basisA0 (col c) * (phiSeries l) ^ basisB (col c) *
          (phiSeries l) ^ (d_H - basisA0 (col c) - basisB (col c)) = (phiSeries l) ^ d_H := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hts_prod :
          taylorSeriesAtZero (fun z =>
            (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
            (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
            (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) =
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta0 L (wFun_l l z))) ^ basisA0 (col c) *
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta1 L (wFun_l l z))) ^ basisB (col c) *
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta2 L (wFun_l l z))) ^
            (d_H - basisA0 (col c) - basisB (col c)) := by
        have h0p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z) ^ basisA0 (col c)) 0 :=
          (hTheta0_an l).pow _
        have h1p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta1 L (wFun_l l z) ^ basisB (col c)) 0 :=
          (hTheta1_an l).pow _
        have h2p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta2 L (wFun_l l z) ^ (d_H - basisA0 (col c) - basisB (col c))) 0 :=
          (hTheta2_an l).pow _
        have h01 : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z) ^ basisA0 (col c) *
            WeierstrassSigma.Theta1 L (wFun_l l z) ^ basisB (col c)) 0 := h0p.mul h1p
        rw [taylorSeriesAtZero_mul h01 h2p, taylorSeriesAtZero_mul h0p h1p,
          taylorSeriesAtZero_pow (hTheta0_an l), taylorSeriesAtZero_pow (hTheta1_an l),
          taylorSeriesAtZero_pow (hTheta2_an l)]
      rw [hts_prod, ← hphi_pow]
      ring
    have hlin_ser : ∀ i : Fin P.m,
        PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i) =
          taylorSeriesAtZero (fun z => wFun_l l z + eps_li l i z) := by
      intro i
      rw [← ellSeriesComplex_add_tauSeries A B (N i), ← taylorSeriesAtZero_ellFun,
        ← taylorSeriesAtZero_tauFun, ← taylorSeriesAtZero_const]
      have hell0 : AnalyticAt ℂ (ellFun A B) 0 :=
        analyticOnNhd_ellFun A B 0 (Metric.mem_ball_self (rE_pos A B))
      have htau0 : AnalyticAt ℂ (tauFun A B (N i)) 0 :=
        analyticOnNhd_tauFun A B (N i) 0 (Metric.mem_ball_self (rE_pos A B))
      have hsum0 : AnalyticAt ℂ (fun z => ellFun A B z + tauFun A B (N i) z) 0 := hell0.add htau0
      rw [← taylorSeriesAtZero_add hell0 htau0, ← taylorSeriesAtZero_add analyticAt_const hsum0]
      congr 1; ext z
      dsimp only [wFun_l, eps_li, epsFun]
      rw [hz_eq l]
      ring
    have haff_ser : ∀ α : Fin P.m → ℕ,
        (∏ i : Fin P.m,
          (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
            MvPolynomial.X i) ^ (basisA (col c) i)).coeff (Finsupp.equivFunOnFinite.symm α) =
        taylorSeriesAtZero (fun z =>
          ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) := by
      intro α
      by_cases hle : ∀ i : Fin P.m, α i ≤ basisA (col c) i
      · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (basisA (col c)) α hle]
        rw [taylorSeriesAtZero_finset_prod Finset.univ
          (fun i z => (Nat.choose (basisA (col c) i) (α i) : ℂ) * (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i))
          (fun i _ => analyticAt_const.mul (((hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
            (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))).pow _))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hlin_an : AnalyticAt ℂ (fun z => wFun_l l z + eps_li l i z) 0 :=
          (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
            (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))
        have hlin_p : AnalyticAt ℂ (fun z => (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) 0 := hlin_an.pow _
        rw [taylorSeriesAtZero_mul analyticAt_const hlin_p, taylorSeriesAtZero_const,
          taylorSeriesAtZero_pow hlin_an, ← hlin_ser i]
        simp
      · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero_origin _ (basisA (col c)) α hle]
        push Not at hle
        obtain ⟨i₀, hi₀⟩ := hle
        have hzero : (fun z => ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) = fun _ => 0 := by
          ext z
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [Nat.choose_eq_zero_of_lt hi₀]; simp
        rw [hzero, taylorSeriesAtZero_const, map_zero]
    let Q_mv : MvPolynomial (Fin P.m) (PowerSeries ℂ) :=
      MvPolynomial.C (taylorSeriesAtZero (fun z =>
          (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
          (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
          (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)))) *
        ∏ i : Fin P.m,
          (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
            MvPolynomial.X i) ^ (basisA (col c) i)
    have hlhs_Q :
        PowerSeries.coeff (idx j_row).1
          ((F0_O ^ basisA0 (col c) * F1_O ^ basisB (col c) *
            (F2_O A B) ^ (d_H - basisA0 (col c) - basisB (col c))) *
           (∏ i : Fin P.m,
             (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
               MvPolynomial.X i) ^ (basisA (col c) i)).coeff
             (Finsupp.equivFunOnFinite.symm (idx j_row).2)) =
        PowerSeries.coeff (idx j_row).1
          ((MvPolynomial.C (phiSeries l ^ d_H) * Q_mv).coeff
            (Finsupp.equivFunOnFinite.symm (idx j_row).2)) := by
      rw [hTheta_prod_ser]
      dsimp only [Q_mv]
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, mul_assoc]
    rw [hlhs_Q, coeff_C_mul_eq_sum_T2 P.hv₀_pos P.hθ0 hH_pos.le wR hwR_pos (phiSeries l ^ d_H) Q_mv j_row]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    dsimp only [Q_mv, B_H, Matrix.of_apply]
    rw [Equiv.symm_apply_apply, MvPolynomial.coeff_C_mul, haff_ser (idx k).2]
    have hTh_an : AnalyticAt ℂ (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) 0 :=
      (((hTheta0_an l).pow _).mul ((hTheta1_an l).pow _)).mul ((hTheta2_an l).pow _)
    have hAff_an : AnalyticAt ℂ (fun z =>
        ∏ i : Fin P.m, (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
          (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i)) 0 := by
      have hfin : (fun z => ∏ i : Fin P.m, (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
          (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i)) =
          ∏ i : Fin P.m, fun z => (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i) := by ext z; simp
      rw [hfin]
      exact Finset.analyticAt_prod Finset.univ fun i _ =>
        analyticAt_const.mul (((hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
          (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))).pow _)
    rw [← taylorSeriesAtZero_mul hTh_an hAff_an, coeff_taylorSeriesAtZero]
  · -- Row expansion B_H r c = ∑ st ∈ S_row r, ξ r st * v_mat r st c
    intro r c
    let lj := e_row.symm r
    let l := lj.1
    let t := (idx lj.2).1
    let α := (idx lj.2).2
    have hfun_eq :
        (fun z =>
          (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
          (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
          (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
          ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) =
        fun z =>
          ∑ s ∈ S_pert,
            (∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) *
            G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
              (fun i => α i + s i) (wFun_l l z) := by
      ext z
      rw [prod_choose_mul_add_pow_eq_sum_simplex wR hwR_pos hH_pos.le (basisA (col c)) α
        (basisA_weight_le hH_pos.le (col c)) (wFun_l l z) (fun i => eps_li l i z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold G_entire
      ring
    dsimp only [B_H, Matrix.of_apply]
    change taylorCoeff t (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
        ∏ i : Fin P.m,
          (Nat.choose (basisA (col c) i) (α i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) = _
    rw [hfun_eq, ← coeff_taylorSeriesAtZero]
    have hE_an : ∀ s : Fin P.m → ℕ, AnalyticAt ℂ (fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) 0 := by
      intro s
      have hfin : (fun z => ∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) =
          ∏ i : Fin P.m, fun z => (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i) := by ext z; simp
      rw [hfin]
      exact Finset.analyticAt_prod Finset.univ fun i _ =>
        analyticAt_const.mul ((heps_an l i 0 (Metric.mem_ball_self (rE_pos A B))).pow _)
    have hG_an : ∀ s : Fin P.m → ℕ, AnalyticAt ℂ (fun z =>
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
          (fun i => α i + s i) (wFun_l l z)) 0 := fun s =>
      ((differentiable_G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
        (fun i => α i + s i)).analyticAt _).comp (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
    rw [taylorSeriesAtZero_finset_sum S_pert
      (fun s z => (∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) *
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c)) (fun i => α i + s i) (wFun_l l z))
      (fun s _ => (hE_an s).mul (hG_an s)), map_sum]
    dsimp only [S_row]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [taylorSeriesAtZero_mul (hE_an s) (hG_an s), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun t₁ t₂ =>
        PowerSeries.coeff t₁ (taylorSeriesAtZero _) * PowerSeries.coeff t₂ (taylorSeriesAtZero _))]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    simp only [coeff_taylorSeriesAtZero]
    rfl
  · -- 0 ≤ w_tau f r
    intro f _ r
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hwR_pos i).le (Nat.cast_nonneg _)
  · -- ‖∏ r, ξ r (f r)‖ ≤ C_ξ * exp (-ν * ∑ r, w_tau f r)
    intro f hf
    rw [norm_prod]
    have hrow_bd : ∀ r : Fin M_H,
        ‖ξ r (f r)‖ ≤
          ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
            Real.exp (-ν * w_tau f r) := by
      intro r
      have hfr : f r ∈ S_row r := Fintype.mem_piFinset.mp hf r
      dsimp only [S_row] at hfr
      rw [Finset.mem_product, Finset.mem_range] at hfr
      rcases hfr with ⟨hs_mem, ht1_lt⟩
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      have ht1_le : (f r).2 ≤ t := Nat.le_of_lt_succ ht1_lt
      have ht_le_H : (t : ℝ) ≤ H / (P.v₀ : ℝ) := by
        have hj_mem : (e_IV lj.2).1 ∈ I_V := (e_IV lj.2).2
        have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
        rw [Fin.sum_univ_succ] at hmem
        simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
        have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV lj.2).1 i.succ : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
        rw [le_div_iff₀ P.hv₀_pos, mul_comm]
        have ht_eq : (e_IV lj.2).1 0 = t := rfl
        rw [ht_eq] at hmem
        linarith
      have hα_sum : ((∑ i : Fin P.m, α i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ := by
        have hα_wt : ∑ i : Fin P.m, wR i * (α i : ℝ) ≤ H :=
          alpha_weight_le_of_mem_IV P.hv₀_pos P.hθ0 P.hθ1.le hH_pos.le wR hwR_pos (e_IV lj.2).1 (e_IV lj.2).2
        exact sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all α hα_wt
      have hs_sum : ((∑ i : Fin P.m, (f r).1 i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ := by
        have hs_wt : ∑ i : Fin P.m, wR i * ((f r).1 i : ℝ) ≤ H :=
          (mem_weightedSimplex hH_pos.le _).mp hs_mem
        exact sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all (f r).1 hs_wt
      let E_fun : ℂ → ℂ := fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i z) ^ ((f r).1 i)
      have hE_diff : DiffContOnCl ℂ E_fun (Metric.ball 0 P.ρ₀) := by
        have hE_an_ball : AnalyticOnNhd ℂ E_fun (Metric.ball (0 : ℂ) (rE A B)) := by
          intro z hz
          have hfin : E_fun = ∏ i : Fin P.m, fun w =>
              (Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i w) ^ ((f r).1 i) := by ext w; simp [E_fun]
          rw [hfin]
          exact Finset.analyticAt_prod Finset.univ fun i _ =>
            analyticAt_const.mul ((heps_an l i z hz).pow _)
        refine ⟨(hE_an_ball.differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
          (hE_an_ball.continuousOn).mono ?_⟩
        exact (Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub
      have hE_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀,
          ‖E_fun z‖ ≤ (4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r) := by
        intro z hz
        have hz_norm' : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have heps_bd : ∀ i : Fin P.m, ‖eps_li l i z‖ ≤ C_eps_nu * Real.exp (-(ν * wR i)) := by
          intro i
          have hq1 : (1 : ℝ) < (q i : ℝ) := by
            have : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
            linarith
          have hw_lt : wR i - 1 < Real.log (q i : ℝ) := by
            have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
            have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by linarith)
            have hlt : (w i : ℝ) < Real.log (q i : ℝ) + 1 := by
              rw [hw_def]; exact Nat.ceil_lt_add_one hlog_nn
            linarith
          have hNi_lt : (P.κ₀ : ℝ) * wR i < (N i : ℝ) + 1 := by
            have hc : (P.κ₀ : ℝ) * wR i ≤ (N i : ℝ) := Nat.le_ceil _
            linarith
          have htau_bd : ‖tauFun A B (N i) z‖ ≤ 2 * (1 : ℝ) * Real.exp (-ν * wR i) := by
            refine norm_tauFun_le_of_rE A B (N i) le_rfl hν_pos.le P.hκ₀ hNi_lt ?_
            rw [hz_norm']
            exact le_min P.hρ₀_le_half hρ₀_tau
          have htau_bd' : ‖tauFun A B (N i) z‖ ≤ 2 * (1 : ℝ) * Real.exp (-(ν * wR i)) := by
            simpa [neg_mul] using htau_bd
          have hnorm_e := norm_eps_le (e := e) (C_ℓ := 1) hq1 hν_pos (Nat.cast_nonneg P.K) hc_τ.le
            zero_le_one (hlam_norm l) (happrox i) hw_lt htau_bd'
          simpa [eps_li, epsFun, C_eps_nu] using hnorm_e
        dsimp only [E_fun]
        rw [norm_prod]
        calc ∏ i : Fin P.m, ‖(Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i z) ^ ((f r).1 i)‖
            ≤ ∏ i : Fin P.m,
                ((2 : ℝ) ^ (α i + (f r).1 i) * (C_eps_nu * Real.exp (-(ν * wR i))) ^ ((f r).1 i)) := by
              gcongr with i
              rw [norm_mul, Complex.norm_natCast, norm_pow]
              exact mul_le_mul (choose_le_two_pow _ _)
                (pow_le_pow_left₀ (norm_nonneg _) (heps_bd i) _)
                (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ = (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i)) *
              C_eps_nu ^ (∑ i : Fin P.m, (f r).1 i) *
              Real.exp (-ν * w_tau f r) := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                ← Real.exp_nat_mul, ← Real.exp_sum, mul_assoc]
              congr 2; congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          _ ≤ (4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r) := by
              gcongr
              have hsum_add : ((∑ i : Fin P.m, (α i + (f r).1 i) : ℕ) : ℝ) ≤ 2 * (H / wR ⟨0, P.hm_pos⟩) := by
                rw [Finset.sum_add_distrib, Nat.cast_add]; linarith
              have h2pow : (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i)) ≤
                  (4 : ℝ) ^ (H / wR ⟨0, P.hm_pos⟩) := by
                calc (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i))
                    = (2 : ℝ) ^ ((∑ i : Fin P.m, (α i + (f r).1 i) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
                  _ ≤ (2 : ℝ) ^ (2 * (H / wR ⟨0, P.hm_pos⟩)) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_add
                  _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (H / wR ⟨0, P.hm_pos⟩) := by rw [Real.rpow_mul (by norm_num)]
                  _ = (4 : ℝ) ^ (H / wR ⟨0, P.hm_pos⟩) := by norm_num
              have hCpow : C_eps_nu ^ (∑ i : Fin P.m, (f r).1 i) ≤
                  C_eps_nu ^ (H / wR ⟨0, P.hm_pos⟩) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hC_eps_nu_ge1 hs_sum
              rw [Real.mul_rpow (by norm_num) hC_eps_nu_pos.le]
              exact mul_le_mul h2pow hCpow (by positivity) (by positivity)
      have hcauchy := norm_iteratedDeriv_div_factorial_le P.hρ₀_pos hE_diff hE_sphere (f r).2
      have hρ_pow : P.ρ₀ ^ (-((f r).2 : ℤ)) ≤ (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le h1_div_ρ₀_ge1 ?_
        exact le_trans (Nat.cast_le.mpr ht1_le) ht_le_H
      calc ‖ξ r (f r)‖
          ≤ ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r)) *
              P.ρ₀ ^ (-((f r).2 : ℤ)) := hcauchy
        _ ≤ ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r)) *
              (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ)) := by gcongr
        _ = ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
              Real.exp (-ν * w_tau f r) := by ring
    calc ∏ r : Fin M_H, ‖ξ r (f r)‖
        ≤ ∏ r : Fin M_H,
            (((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
              Real.exp (-ν * w_tau f r)) := by
          gcongr with r; exact hrow_bd r
      _ = C_ξ * Real.exp (-ν * ∑ r : Fin M_H, w_tau f r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← Finset.mul_sum]
  · -- w_alpha r + w_tau f r ≤ P.A * H → β f r ∈ B_A
    intro f _ r hle
    rw [mem_weightedSimplex hH_pos.le]
    have hsum : ∑ i : Fin P.m, wA i * (β f r i : ℝ) =
        (∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) + w_tau f r) / (P.A : ℝ) := by
      dsimp only [wA, β, w_tau]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hα_eq : (idx (e_row.symm r).2).2 i = (e_IV (e_row.symm r).2).1 i.succ := rfl
      rw [hα_eq]; push_cast; ring
    rw [hsum, div_le_iff₀ P.hA_pos]
    linarith
  · -- v_mat r (f r) c = ∑' k, γ f r k * G_entire_taylor_coeff ...
    intro f _ r c
    let lj := e_row.symm r
    let l := lj.1
    have hw_diff : DiffContOnCl ℂ (wFun_l l) (Metric.ball 0 P.ρ₀) :=
      ⟨((hwFun_an l).differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
       ((hwFun_an l).continuousOn).mono ((Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub)⟩
    have hR2_4_ge1 : 1 ≤ R_2 P.K / 4 := by
      rw [hR_2_eq P.K]
      have : 0 ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) := mul_nonneg hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have hw_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀, ‖wFun_l l z‖ ≤ R_2 P.K / 4 := by
      intro z hz
      have hz_le_rE : ‖z‖ ≤ rE A B := by
        have : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        linarith
      calc ‖z_lam l + ellFun A B z‖
          ≤ ‖z_lam l‖ + ‖ellFun A B z‖ := norm_add_le _ _
        _ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2 := add_le_add (hz_norm l) (norm_ellFun_le_two A B hz_le_rE)
        _ ≤ R_2 P.K / 4 := by rw [hR_2_eq P.K]; linarith
    exact taylorCoeff_comp_entire
      (differentiable_G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c)) (β f r))
      P.hρ₀_pos hR2_4_ge1 hw_diff hw_sphere ((idx lj.2).1 - (f r).2)
  · -- ‖γ f r k‖ ≤ C₁ * (R_2 P.K / 4) ^ k
    intro f _ r k
    let lj := e_row.symm r
    let l := lj.1
    let t := (idx lj.2).1
    have ht_le_H : (t : ℝ) ≤ H / (P.v₀ : ℝ) := by
      have hj_mem : (e_IV lj.2).1 ∈ I_V := (e_IV lj.2).2
      have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
      rw [Fin.sum_univ_succ] at hmem
      simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
      have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV lj.2).1 i.succ : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
      rw [le_div_iff₀ P.hv₀_pos, mul_comm]
      have ht_eq : (e_IV lj.2).1 0 = t := rfl
      rw [ht_eq] at hmem
      linarith
    have hw_diff : DiffContOnCl ℂ (wFun_l l) (Metric.ball 0 P.ρ₀) :=
      ⟨((hwFun_an l).differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
       ((hwFun_an l).continuousOn).mono ((Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub)⟩
    have hw_pow_diff : DiffContOnCl ℂ (fun z => (wFun_l l z) ^ k) (Metric.ball 0 P.ρ₀) :=
      ⟨hw_diff.differentiableOn.pow k, hw_diff.continuousOn.pow k⟩
    have hw_pow_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀, ‖(wFun_l l z) ^ k‖ ≤ (R_2 P.K / 4) ^ k := by
      intro z hz
      rw [norm_pow]
      have hz_le_rE : ‖z‖ ≤ rE A B := by
        have : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        linarith
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
      calc ‖z_lam l + ellFun A B z‖
          ≤ ‖z_lam l‖ + ‖ellFun A B z‖ := norm_add_le _ _
        _ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2 := add_le_add (hz_norm l) (norm_ellFun_le_two A B hz_le_rE)
        _ ≤ R_2 P.K / 4 := by rw [hR_2_eq P.K]; linarith
    have hcauchy := norm_iteratedDeriv_div_factorial_le P.hρ₀_pos hw_pow_diff hw_pow_sphere (t - (f r).2)
    have hρ_pow : P.ρ₀ ^ (-((t - (f r).2 : ℕ) : ℤ)) ≤ C₁ := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le h1_div_ρ₀_ge1 ?_
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le t (f r).2)) ht_le_H
    calc ‖γ f r k‖
        ≤ (R_2 P.K / 4) ^ k * P.ρ₀ ^ (-((t - (f r).2 : ℕ) : ℤ)) := hcauchy
      _ ≤ (R_2 P.K / 4) ^ k * C₁ := mul_le_mul_of_nonneg_left hρ_pow (pow_nonneg (by linarith [hR2_ge1]) k)
      _ = C₁ * (R_2 P.K / 4) ^ k := mul_comm _ _
  · -- Prefactor bound ≤ E_err + ε
    set M_max : ℝ :=
      (C_Θ * Real.exp (c_Θ * (R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
        (2 * R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
    set C_Φ_pt : ℝ := C_Φ * Real.exp (c_Φ * (P.K : ℝ) ^ e)
    set C_Φ_all : ℝ := C_Φ_pt ^ (d_H * M_H)
    set E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
      Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
    have hI_V_pos : 0 < I_V.card := Finset.card_pos.mpr (weightedSimplex_nonempty v hv hH_pos.le)
    have hK_pos : 0 < P.K := P.hK_ge1
    have hMH_pos : 0 < M_H := Nat.mul_pos hK_pos hI_V_pos
    have hMH_R_pos : (0 : ℝ) < (M_H : ℝ) := by exact_mod_cast hMH_pos
    have hS_pert_ne : S_pert.Nonempty := weightedSimplex_nonempty wR hwR_pos hH_pos.le
    have hS_row_pos : ∀ r : Fin M_H, 0 < (S_row r).card := fun r => by
      dsimp only [S_row]
      rw [Finset.card_product]
      exact Nat.mul_pos (Finset.card_pos.mpr hS_pert_ne) (by simp)
    have hpi_pos : (0 : ℝ) < ((Fintype.piFinset S_row).card : ℝ) := by
      have : 0 < (Fintype.piFinset S_row).card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_pos fun r _ => hS_row_pos r
      exact_mod_cast this
    have hC_Φ_pt_ge1 : 1 ≤ C_Φ_pt := by
      have : 1 ≤ Real.exp (c_Φ * (P.K : ℝ) ^ e) := Real.one_le_exp (by positivity)
      dsimp only [C_Φ_pt]; nlinarith
    have hC_Φ_pt_pos : 0 < C_Φ_pt := lt_of_lt_of_le zero_lt_one hC_Φ_pt_ge1
    have hC_Φ_all_pos : 0 < C_Φ_all := pow_pos hC_Φ_pt_pos _
    have hM_max_pos : 0 < M_max := by
      dsimp only [M_max]
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.exp_pos _)) _)
        (Real.rpow_pos_of_pos (by linarith) _)
    have hfact_pos : (0 : ℝ) < (Nat.factorial M_H : ℝ) := by exact_mod_cast Nat.factorial_pos M_H
    have hlog_split :
        Real.log (C_Φ_all * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
          (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) =
        Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
          Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow (2 * C₁ * M_max) M_H,
          Real.log_mul (by positivity) hM_max_pos.ne',
          Real.log_mul (by norm_num) hC₁_pos.ne']
    rw [hlog_split]
    have h1_CΦ : Real.log C_Φ_all ≤ (M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) := by
      have hw0_pos : (0 : ℝ) < (P.w₀ : ℝ) := by
        rw [P.hw₀_eq]; push_cast
        have hCw : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
        have hK : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast hK_pos
        positivity
      have hdH_le : (d_H : ℝ) ≤ H / (P.w₀ : ℝ) := Nat.floor_le (div_nonneg hH_pos.le hw0_pos.le)
      dsimp only [C_Φ_all, C_Φ_pt]
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      have hlog_nn : 0 ≤ Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e :=
        add_nonneg (Real.log_nonneg hC_Φ) (by positivity)
      calc (d_H : ℝ) * (M_H : ℝ) * (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e)
          ≤ (H / (P.w₀ : ℝ)) * (M_H : ℝ) * (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) := by gcongr
        _ = (M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) := by ring
    have h2_Mmax : Real.log M_max =
        H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) +
             Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) := by
      dsimp only [M_max]
      rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.exp_pos _)) _).ne'
            (Real.rpow_pos_of_pos (by linarith) _).ne',
          Real.log_rpow (mul_pos (by linarith) (Real.exp_pos _)),
          Real.log_rpow (by linarith),
          Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h3_C1 : Real.log C₁ = H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) := by
      dsimp only [C₁]
      rw [Real.log_rpow h1_div_ρ₀_pos]; ring
    have h4_Cξ : Real.log C_ξ =
        (M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) := by
      dsimp only [C_ξ]
      rw [Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
            (Real.rpow_pos_of_pos h1_div_ρ₀_pos _).ne',
          Real.log_rpow (by positivity), Real.log_rpow h1_div_ρ₀_pos]
      ring
    have h5_pi : Real.log ((Fintype.piFinset S_row).card : ℝ) ≤
        (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) := by
      have hcard_le : ((Fintype.piFinset S_row).card : ℝ) ≤ ((H + 1) ^ (P.m + 1)) ^ M_H := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc ∏ r : Fin M_H, ((S_row r).card : ℝ)
            ≤ ∏ _r : Fin M_H, (H + 1) ^ (P.m + 1) := by
              gcongr with r
              dsimp only [S_row]
              rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
              have hS_bd : (S_pert.card : ℝ) ≤ (H + 1) ^ P.m := by
                have hnat := card_weightedSimplex_le_pow wR hwR_pos hw_ge1_all hH_pos.le
                have hfl : (Nat.floor H : ℝ) + 1 ≤ H + 1 := by linarith [Nat.floor_le hH_pos.le]
                calc (S_pert.card : ℝ) ≤ ((Nat.floor H + 1 : ℕ) : ℝ) ^ P.m := by exact_mod_cast hnat
                  _ = ((Nat.floor H : ℝ) + 1) ^ P.m := by push_cast; rfl
                  _ ≤ (H + 1) ^ P.m := pow_le_pow_left₀ (by positivity) hfl P.m
              have ht_bd : (((idx (e_row.symm r).2).1 + 1 : ℕ) : ℝ) ≤ H + 1 := by
                have hj_mem : (e_IV (e_row.symm r).2).1 ∈ I_V := (e_IV (e_row.symm r).2).2
                have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
                rw [Fin.sum_univ_succ] at hmem
                simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
                have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) :=
                  Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
                have hv1 : (1 : ℝ) ≤ (P.v₀ : ℝ) := by exact_mod_cast P.hv₀_ge1
                have ht_le : ((idx (e_row.symm r).2).1 : ℝ) ≤ H := by
                  have ht_eq : (e_IV (e_row.symm r).2).1 0 = (idx (e_row.symm r).2).1 := rfl
                  rw [ht_eq] at hmem
                  nlinarith [Nat.cast_nonneg (α := ℝ) (idx (e_row.symm r).2).1]
                push_cast; linarith
              calc (S_pert.card : ℝ) * (((idx (e_row.symm r).2).1 + 1 : ℕ) : ℝ)
                  ≤ (H + 1) ^ P.m * (H + 1) := mul_le_mul hS_bd ht_bd (by positivity) (by positivity)
                _ = (H + 1) ^ (P.m + 1) := by rw [pow_succ]
          _ = ((H + 1) ^ (P.m + 1)) ^ M_H := by simp
      calc Real.log ((Fintype.piFinset S_row).card : ℝ)
          ≤ Real.log (((H + 1) ^ (P.m + 1)) ^ M_H) := Real.log_le_log hpi_pos hcard_le
        _ = (M_H : ℝ) * (((P.m + 1 : ℕ) : ℝ) * Real.log (H + 1)) := by rw [Real.log_pow, Real.log_pow]
        _ = (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) := by push_cast; ring
    have h6_fact : Real.log (Nat.factorial M_H : ℝ) ≤
        (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1)) := by
      have hv_ge1 : ∀ j : Fin (P.m + 1), 1 ≤ v j := Fin.cases
        (by change (1 : ℝ) ≤ (P.v₀ : ℝ); exact_mod_cast P.hv₀_ge1)
        (fun i => by
          dsimp only [v]
          rw [Fin.cons_succ, one_le_div P.hθ0]
          linarith [hw_ge1_all i, P.hθ1])
      have hIV_bd : (I_V.card : ℝ) ≤ (H + 1) ^ (P.m + 1) := by
        have hnat := card_weightedSimplex_le_pow v hv hv_ge1 hH_pos.le
        have hfl : (Nat.floor H : ℝ) + 1 ≤ H + 1 := by linarith [Nat.floor_le hH_pos.le]
        calc (I_V.card : ℝ) ≤ ((Nat.floor H + 1 : ℕ) : ℝ) ^ (P.m + 1) := by exact_mod_cast hnat
          _ = ((Nat.floor H : ℝ) + 1) ^ (P.m + 1) := by push_cast; rfl
          _ ≤ (H + 1) ^ (P.m + 1) := pow_le_pow_left₀ (by positivity) hfl (P.m + 1)
      have hMH_bd : (M_H : ℝ) ≤ (P.K : ℝ) * (H + 1) ^ (P.m + 1) := by
        dsimp only [M_H]; rw [Nat.cast_mul]; gcongr
      have hfact_le : (Nat.factorial M_H : ℝ) ≤ (M_H : ℝ) ^ M_H := by
        exact_mod_cast Nat.factorial_le_pow M_H
      calc Real.log (Nat.factorial M_H : ℝ)
          ≤ Real.log ((M_H : ℝ) ^ M_H) := Real.log_le_log hfact_pos hfact_le
        _ = (M_H : ℝ) * Real.log (M_H : ℝ) := Real.log_pow _ _
        _ ≤ (M_H : ℝ) * Real.log ((P.K : ℝ) * (H + 1) ^ (P.m + 1)) := by gcongr
        _ = (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    have hStep3_div :
        (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
          (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) ≤
          C_tot / (P.C_w : ℝ) - 1 / (P.C_w : ℝ) := by
      have hKe_pos : (0 : ℝ) < (P.K : ℝ) ^ e := pow_pos (by exact_mod_cast hK_pos) e
      have hCw_pos : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
      have h3 := hstep3_slack P.K P.hK_ge4
      rw [P.hw₀_eq, Nat.cast_mul, Nat.cast_pow, ← add_div, ← sub_div,
        div_le_div_iff₀ (mul_pos hCw_pos hKe_pos) hCw_pos]
      nlinarith
    have hThresh_div : Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ ≤ 1 / (P.C_w : ℝ) := by
      have hCw_pos : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
      rw [div_le_div_iff₀ (hwR_pos ⟨0, P.hm_pos⟩) hCw_pos]
      have hlt : (P.C_w : ℝ) * Real.log (4 * C_eps_nu) < wR ⟨0, P.hm_pos⟩ := hw1_thresh
      linarith
    have hR2_log : Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ ≤
        Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩ := by
      gcongr
      have hC1 : 1 ≤ C_ε P.K := hC_ε_ge1 P.K
      nlinarith
    have hvanish :
        (((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) / H) ≤ ε := by
      have hsqrt_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
      have hsqrt_ge : (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1 ≤ Real.sqrt H := by
        have h1 : Real.sqrt (((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2) ≤ Real.sqrt H :=
          Real.sqrt_le_sqrt hH_pref
        have hnn : 0 ≤ (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1 := by
          have hlogK : 0 ≤ Real.log (P.K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_pos)
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
        rwa [Real.sqrt_sq hnn] at h1
      have hlogH := log_add_one_le_four_sqrt hH_ge1
      have hlogK_nn : 0 ≤ Real.log (P.K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_pos)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [div_le_iff₀ hH_pos]
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
      have h1_le_sqrt : 1 ≤ Real.sqrt H := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH_ge1
      have hnum_le : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2 ≤
          (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H := by
        have h1 : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) ≤ (2 * (P.m : ℝ) + 2) * (4 * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left hlogH (by positivity)
        have h2 : Real.log (P.K : ℝ) + Real.log 2 ≤ (Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H :=
          le_mul_of_one_le_right (add_nonneg hlogK_nn hlog2_nn) h1_le_sqrt
        linarith
      have hε_mul : 4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2 ≤ ε * Real.sqrt H := by
        have : (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε ≤ Real.sqrt H := by linarith
        rw [div_le_iff₀ hε] at this; linarith
      calc (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2
          ≤ (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H := hnum_le
        _ ≤ (ε * Real.sqrt H) * Real.sqrt H := mul_le_mul_of_nonneg_right hε_mul hsqrt_pos.le
        _ = ε * H := by rw [mul_assoc, hsq]
    rw [div_le_iff₀ (mul_pos hMH_R_pos hH_pos)]
    have hvanish_mul : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2 ≤ ε * H :=
      (div_le_iff₀ hH_pos).mp hvanish
    have hmain :
        Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
          Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max) ≤
        (M_H : ℝ) * H *
          (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
            (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
           2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
           Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
           Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
        (M_H : ℝ) * ((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) := by
      rw [h2_Mmax, h3_C1, h4_Cξ]
      have hadd := add_le_add (add_le_add h1_CΦ h5_pi) h6_fact
      calc Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) +
              (M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
              Real.log (Nat.factorial M_H : ℝ) +
              (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))
          = (Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log (Nat.factorial M_H : ℝ)) +
              ((M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
               (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                 H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))) := by ring
        _ ≤ ((M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) +
              (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) +
              (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1))) +
              ((M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
               (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                 H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))) :=
            add_le_add hadd le_rfl
        _ = _ := by ring
    have hE_comb :
        ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
         (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
        2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
        Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
        Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ ≤ E_err := by
      have hsum := add_le_add (add_le_add hStep3_div hThresh_div) hR2_log
      have hEq1 :
          ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
           (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
          2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
          Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
          Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ =
          (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
            (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
           Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
           Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
          2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) := by ring
      rw [hEq1]
      calc _ ≤ ((C_tot / (P.C_w : ℝ) - 1 / (P.C_w : ℝ)) + 1 / (P.C_w : ℝ) +
              Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
            2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) := add_le_add hsum le_rfl
        _ = E_err := by dsimp only [E_err]; ring
    have hMHH_nn : 0 ≤ (M_H : ℝ) * H := by positivity
    calc Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
            Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max)
        ≤ (M_H : ℝ) * H *
            (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
              (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
             2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
             Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
             Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
          (M_H : ℝ) * ((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) := hmain
      _ ≤ (M_H : ℝ) * H * E_err + (M_H : ℝ) * (ε * H) :=
          add_le_add (mul_le_mul_of_nonneg_left hE_comb hMHH_nn)
            (mul_le_mul_of_nonneg_left hvanish_mul hMH_R_pos.le)
      _ = (E_err + ε) * ((M_H : ℝ) * H) := by ring

end OriginAnalyticExpansion

/-! ## Section 5: Packaged Origin Period Grid & Bridge to `HasSeparatedWeightContradictionData` -/

section OriginBridge

/-- Unified origin-centered period grid package (`x0 = 0`, `z_lam = λ * u ∈ L.lattice`)
covering both the non-CM (`e = 2`) and CM (`e = 1`) period cases with zero `Y₀ ∈ F` assumption. -/
structure OriginPeriodGridPackage (A B : ℤ) (L : PeriodPair) (u : ℝ) (e : ℕ) where
  O_ring : ℂ → Prop
  hamb : SinglePlaceAmbient e O_ring
  c_τ : ℝ
  hc_τ : 0 < c_τ
  C_0 : ℝ
  hC_0 : 0 < C_0
  C_Φ : ℝ
  hC_Φ : 1 ≤ C_Φ
  c_Φ : ℝ
  hc_Φ : 0 < c_Φ
  C_Θ : ℝ
  hC_Θ : 1 ≤ C_Θ
  c_Θ : ℝ
  hc_Θ : 0 < c_Θ
  hΘ : ∀ w : ℂ, max ‖WeierstrassSigma.Theta0 L w‖
      (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤
    C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2)
  C_tot : ℝ
  hC_tot : 0 < C_tot
  r_E' : ℝ
  hr_E' : 0 < r_E'
  hr_E'_le : r_E' ≤ rE A B
  C_ε : ℕ → ℝ
  hC_ε_ge1 : ∀ k, 1 ≤ C_ε k
  R_2 : ℕ → ℝ
  hR_2_eq : ∀ k, R_2 k = 4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)
  hstep3_slack : ∀ k : ℕ, 4 ≤ k →
    c_Φ * (k : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 k) ^ 2 ≤
      (C_tot - 1) * (k : ℝ) ^ e
  lam_grid : (L_grid : ℕ) → 2 ≤ L_grid → Fin (GridDataAssembly.gridCard e L_grid) → ℂ
  hlam_inj : ∀ L_grid (hL : 2 ≤ L_grid), Function.Injective (lam_grid L_grid hL)
  hlam_O : ∀ L_grid (hL : 2 ≤ L_grid) l, O_ring (lam_grid L_grid hL l)
  hlam_lat : ∀ L_grid (hL : 2 ≤ L_grid) l, lam_grid L_grid hL l * (u : ℂ) ∈ L.lattice
  hlam_norm : ∀ L_grid (hL : 2 ≤ L_grid) l,
    ‖lam_grid L_grid hL l‖ ≤ c_τ * (GridDataAssembly.gridCard e L_grid : ℝ) ^ ((e : ℝ) / 2)
  hz_norm : ∀ L_grid (hL : 2 ≤ L_grid) l,
    ‖lam_grid L_grid hL l * (u : ℂ)‖ ≤ C_0 * (GridDataAssembly.gridCard e L_grid : ℝ) ^ ((e : ℝ) / 2)
  hΦ_le : ∀ L_grid (hL : 2 ≤ L_grid) l,
    ‖Phi_O_fun A B L (lam_grid L_grid hL l * (u : ℂ)) 0‖ ≤
      C_Φ * Real.exp (c_Φ * (GridDataAssembly.gridCard e L_grid : ℝ) ^ e)

/-- Helper: Step-3 slack bound for `R_2 K = 4 * (C_0 * K^(e/2) + 4)` when `e ∈ {1, 2}`. -/
private lemma origin_step3_slack {e : ℕ} (_he : e = 1 ∨ e = 2)
    {C_0 C_Φ c_Φ C_Θ c_Θ : ℝ}
    (hC_0 : 0 < C_0) (hC_Φ : 1 ≤ C_Φ) (hc_Φ : 0 < c_Φ) (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) :
    let R_2 : ℕ → ℝ := fun k => 4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)
    let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + 32 * c_Θ * (C_0 ^ 2 + 16) + 2
    0 < C_tot ∧
    (∀ k : ℕ, 4 ≤ k →
      c_Φ * (k : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 k) ^ 2 ≤
        (C_tot - 1) * (k : ℝ) ^ e) := by
  dsimp only
  have hlogΦ : 0 ≤ Real.log C_Φ := Real.log_nonneg hC_Φ
  have hlogΘ : 0 ≤ Real.log C_Θ := Real.log_nonneg hC_Θ
  refine ⟨by positivity, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hKe_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ e := one_le_pow₀ hk1
  have hrpow_sq : ((k : ℝ) ^ ((e : ℝ) / 2)) ^ 2 = (k : ℝ) ^ e := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((e : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
    have hmul : ((e : ℝ) / 2) * (2 : ℕ) = (e : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hR2_sq : (4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)) ^ 2 ≤
      32 * (C_0 ^ 2 + 16) * (k : ℝ) ^ e := by
    have h1 : (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4) ^ 2 ≤
        2 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2)) ^ 2 + 2 * 4 ^ 2 := by
      nlinarith [sq_nonneg (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) - 4)]
    have h2 : (C_0 * (k : ℝ) ^ ((e : ℝ) / 2)) ^ 2 = C_0 ^ 2 * (k : ℝ) ^ e := by
      rw [mul_pow, hrpow_sq]
    have h3 : (4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)) ^ 2 =
        16 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4) ^ 2 := by ring
    rw [h3]
    nlinarith
  have hterm1 : Real.log C_Φ ≤ Real.log C_Φ * (k : ℝ) ^ e := le_mul_of_one_le_right hlogΦ hKe_ge1
  have hterm2 : Real.log C_Θ ≤ Real.log C_Θ * (k : ℝ) ^ e := le_mul_of_one_le_right hlogΘ hKe_ge1
  have hterm3 : c_Θ * (4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)) ^ 2 ≤
      32 * c_Θ * (C_0 ^ 2 + 16) * (k : ℝ) ^ e := by
    nlinarith
  nlinarith

/-- Non-CM (`e = 2`) origin-centered period grid package (`lam l = l + 1 ∈ ℤ`, `z_lam = (l + 1) * u ∈ L.lattice`). -/
noncomputable def originPeriodGridPackage_nonCM (A B : ℤ) (L : PeriodPair)
    (u : ℝ) (hu_lat : (u : ℂ) ∈ L.lattice) :
    OriginPeriodGridPackage A B L u 2 := by
  have hPhi_ex := Phi_O_zero_growth_bound A B L
  let C_Φ_O : ℝ := Classical.choose hPhi_ex
  have hC_Φ_O_spec := Classical.choose_spec hPhi_ex
  have hC_Φ_O : 1 ≤ C_Φ_O := hC_Φ_O_spec.1
  let c_Φ_O : ℝ := Classical.choose hC_Φ_O_spec.2
  have hc_Φ_O_spec := Classical.choose_spec hC_Φ_O_spec.2
  have hc_Φ_O : 0 < c_Φ_O := hc_Φ_O_spec.1
  have hPhi_bd : ∀ z_lam ∈ L.lattice, ‖Phi_O_fun A B L z_lam 0‖ ≤ C_Φ_O * Real.exp (c_Φ_O * ‖z_lam‖ ^ 2) :=
    hc_Φ_O_spec.2
  have hTh_ex := WeierstrassSigma.theta_growth_bound L
  let C_Θ : ℝ := Classical.choose hTh_ex
  have hC_Θ_spec := Classical.choose_spec hTh_ex
  have hC_Θ : 1 ≤ C_Θ := hC_Θ_spec.1
  let c_Θ : ℝ := Classical.choose hC_Θ_spec.2
  have hc_Θ_spec := Classical.choose_spec hC_Θ_spec.2
  have hc_Θ : 0 < c_Θ := hc_Θ_spec.1
  have hΘ := hc_Θ_spec.2
  let c_τ : ℝ := 1
  let C_0 : ℝ := |u| + 1
  have hC_0 : 0 < C_0 := by dsimp only [C_0]; positivity
  let c_Φ : ℝ := c_Φ_O * C_0 ^ 2
  have hc_Φ : 0 < c_Φ := by dsimp only [c_Φ]; positivity
  have hstep := origin_step3_slack (e := 2) (Or.inr rfl) hC_0 hC_Φ_O hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun k => 4 * (C_0 * (k : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 4)
  let C_tot : ℝ := c_Φ + Real.log C_Φ_O + Real.log C_Θ + 32 * c_Θ * (C_0 ^ 2 + 16) + 2
  let C_ε : ℕ → ℝ := fun k => max 1 (c_τ * (k : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 2)
  exact {
    O_ring := fun x => ∃ n : ℤ, (n : ℂ) = x
    hamb := SinglePlaceAmbient.general
    c_τ := c_τ
    hc_τ := zero_lt_one
    C_0 := C_0
    hC_0 := hC_0
    C_Φ := C_Φ_O
    hC_Φ := hC_Φ_O
    c_Φ := c_Φ
    hc_Φ := hc_Φ
    C_Θ := C_Θ
    hC_Θ := hC_Θ
    c_Θ := c_Θ
    hc_Θ := hc_Θ
    hΘ := hΘ
    C_tot := C_tot
    hC_tot := hstep.1
    r_E' := rE A B
    hr_E' := rE_pos A B
    hr_E'_le := le_rfl
    C_ε := C_ε
    hC_ε_ge1 := fun _ => le_max_left _ _
    R_2 := R_2
    hR_2_eq := fun _ => rfl
    hstep3_slack := hstep.2
    lam_grid := fun _ _ l => ((l.val + 1 : ℕ) : ℂ)
    hlam_inj := fun _ _ l₁ l₂ h => by
      dsimp only at h
      have h1 : l₁.val + 1 = l₂.val + 1 := by exact_mod_cast h
      exact Fin.ext (by omega)
    hlam_O := fun _ _ l => ⟨(l.val + 1 : ℤ), by push_cast; rfl⟩
    hlam_lat := fun _ _ l => by
      simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hu_lat (l.val + 1)
    hlam_norm := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 2 L_grid = L_grid := by simp [GridDataAssembly.gridCard]
      have hl_lt : l.val < L_grid := by have := l.isLt; omega
      change ‖((l.val + 1 : ℕ) : ℂ)‖ ≤ c_τ * (GridDataAssembly.gridCard 2 L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2)
      conv_rhs => rw [hgc]
      have hpow : (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (L_grid : ℝ) := by norm_num
      rw [hpow, Complex.norm_natCast]
      dsimp only [c_τ]; rw [one_mul]
      exact_mod_cast hl_lt
    hz_norm := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 2 L_grid = L_grid := by simp [GridDataAssembly.gridCard]
      have hl_lt : l.val < L_grid := by have := l.isLt; omega
      change ‖((l.val + 1 : ℕ) : ℂ) * (u : ℂ)‖ ≤ C_0 * (GridDataAssembly.gridCard 2 L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2)
      conv_rhs => rw [hgc]
      have hpow : (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (L_grid : ℝ) := by norm_num
      rw [hpow, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast hl_lt
      dsimp only [C_0]
      nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) L_grid]
    hΦ_le := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 2 L_grid = L_grid := by simp [GridDataAssembly.gridCard]
      have hl_lt : l.val < L_grid := by have := l.isLt; omega
      change ‖Phi_O_fun A B L (((l.val + 1 : ℕ) : ℂ) * (u : ℂ)) 0‖ ≤
        C_Φ_O * Real.exp (c_Φ * (GridDataAssembly.gridCard 2 L_grid : ℝ) ^ 2)
      conv_rhs => rw [hgc]
      have hlat : ((l.val + 1 : ℕ) : ℂ) * (u : ℂ) ∈ L.lattice := by
        simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hu_lat (l.val + 1)
      have hz_bd : ‖((l.val + 1 : ℕ) : ℂ) * (u : ℂ)‖ ≤ C_0 * (L_grid : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        have hl_le : ((l.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast hl_lt
        dsimp only [C_0]
        nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) L_grid]
      have hsq : ‖((l.val + 1 : ℕ) : ℂ) * (u : ℂ)‖ ^ 2 ≤ C_0 ^ 2 * (L_grid : ℝ) ^ 2 := by
        calc ‖((l.val + 1 : ℕ) : ℂ) * (u : ℂ)‖ ^ 2 ≤ (C_0 * (L_grid : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hz_bd 2
          _ = C_0 ^ 2 * (L_grid : ℝ) ^ 2 := by ring
      calc ‖Phi_O_fun A B L (((l.val + 1 : ℕ) : ℂ) * (u : ℂ)) 0‖
          ≤ C_Φ_O * Real.exp (c_Φ_O * ‖((l.val + 1 : ℕ) : ℂ) * (u : ℂ)‖ ^ 2) := hPhi_bd _ hlat
        _ ≤ C_Φ_O * Real.exp (c_Φ * (L_grid : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
            dsimp only [c_Φ]
            nlinarith
  }

/-- CM (`e = 1`) origin-centered period grid package (`lam (j, k) = (j + 1) + (k + 1) * α ∈ O_F`,
`z_lam = lam * u ∈ L.lattice`). -/
noncomputable def originPeriodGridPackage_CM (A B : ℤ) (L : PeriodPair)
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F)
    (α : ℂ) (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℝ) (hu_lat : (u : ℂ) ∈ L.lattice) :
    OriginPeriodGridPackage A B L u 1 := by
  have hα_int : IsIntegral ℤ α := GridDataAssembly.isIntegral_of_preserves_lattice L hαL
  have hPhi_ex := Phi_O_zero_growth_bound A B L
  let C_Φ_O : ℝ := Classical.choose hPhi_ex
  have hC_Φ_O_spec := Classical.choose_spec hPhi_ex
  have hC_Φ_O : 1 ≤ C_Φ_O := hC_Φ_O_spec.1
  let c_Φ_O : ℝ := Classical.choose hC_Φ_O_spec.2
  have hc_Φ_O_spec := Classical.choose_spec hC_Φ_O_spec.2
  have hc_Φ_O : 0 < c_Φ_O := hc_Φ_O_spec.1
  have hPhi_bd : ∀ z_lam ∈ L.lattice, ‖Phi_O_fun A B L z_lam 0‖ ≤ C_Φ_O * Real.exp (c_Φ_O * ‖z_lam‖ ^ 2) :=
    hc_Φ_O_spec.2
  have hTh_ex := WeierstrassSigma.theta_growth_bound L
  let C_Θ : ℝ := Classical.choose hTh_ex
  have hC_Θ_spec := Classical.choose_spec hTh_ex
  have hC_Θ : 1 ≤ C_Θ := hC_Θ_spec.1
  let c_Θ : ℝ := Classical.choose hC_Θ_spec.2
  have hc_Θ_spec := Classical.choose_spec hC_Θ_spec.2
  have hc_Θ : 0 < c_Θ := hc_Θ_spec.1
  have hΘ := hc_Θ_spec.2
  let c_τ : ℝ := 1 + ‖α‖
  have hc_τ : 0 < c_τ := by dsimp only [c_τ]; positivity
  let C_0 : ℝ := c_τ * |u| + 1
  have hC_0 : 0 < C_0 := by dsimp only [C_0]; positivity
  let c_Φ : ℝ := c_Φ_O * C_0 ^ 2
  have hc_Φ : 0 < c_Φ := by dsimp only [c_Φ]; positivity
  have hstep := origin_step3_slack (e := 1) (Or.inl rfl) hC_0 hC_Φ_O hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun k => 4 * (C_0 * (k : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 4)
  let C_tot : ℝ := c_Φ + Real.log C_Φ_O + Real.log C_Θ + 32 * c_Θ * (C_0 ^ 2 + 16) + 2
  let C_ε : ℕ → ℝ := fun k => max 1 (c_τ * (k : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 2)
  let e_pair : (L_grid : ℕ) → Fin (GridDataAssembly.gridCard 1 L_grid) ≃ Fin L_grid × Fin L_grid :=
    fun L_grid =>
      (finCongr (show GridDataAssembly.gridCard 1 L_grid = L_grid * L_grid by
        simp [GridDataAssembly.gridCard, sq])).trans finProdFinEquiv.symm
  exact {
    O_ring := fun x => x ∈ F ∧ IsIntegral ℤ x
    hamb := SinglePlaceAmbient.cm F hF
    c_τ := c_τ
    hc_τ := hc_τ
    C_0 := C_0
    hC_0 := hC_0
    C_Φ := C_Φ_O
    hC_Φ := hC_Φ_O
    c_Φ := c_Φ
    hc_Φ := hc_Φ
    C_Θ := C_Θ
    hC_Θ := hC_Θ
    c_Θ := c_Θ
    hc_Θ := hc_Θ
    hΘ := hΘ
    C_tot := C_tot
    hC_tot := hstep.1
    r_E' := rE A B
    hr_E' := rE_pos A B
    hr_E'_le := le_rfl
    C_ε := C_ε
    hC_ε_ge1 := fun _ => le_max_left _ _
    R_2 := R_2
    hR_2_eq := fun _ => rfl
    hstep3_slack := hstep.2
    lam_grid := fun L_grid _ l =>
      let jk := e_pair L_grid l
      ((jk.1.val + 1 : ℕ) : ℂ) + ((jk.2.val + 1 : ℕ) : ℂ) * α
    hlam_inj := fun L_grid _ l₁ l₂ h => by
      dsimp only at h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.natCast_im, zero_add, Complex.mul_im, Complex.natCast_re,
        zero_mul, add_zero] at him
      have hk_eq : (((e_pair L_grid l₁).2.val + 1 : ℕ) : ℝ) = (((e_pair L_grid l₂).2.val + 1 : ℕ) : ℝ) :=
        mul_right_cancel₀ hαim him
      have hk_nat : (e_pair L_grid l₁).2.val = (e_pair L_grid l₂).2.val := by
        have : (e_pair L_grid l₁).2.val + 1 = (e_pair L_grid l₂).2.val + 1 := by exact_mod_cast hk_eq
        omega
      rw [hk_nat] at h
      have hj_eq : (((e_pair L_grid l₁).1.val + 1 : ℕ) : ℂ) = (((e_pair L_grid l₂).1.val + 1 : ℕ) : ℂ) :=
        add_right_cancel h
      have hj_nat : (e_pair L_grid l₁).1.val = (e_pair L_grid l₂).1.val := by
        have : (e_pair L_grid l₁).1.val + 1 = (e_pair L_grid l₂).1.val + 1 := by exact_mod_cast hj_eq
        omega
      exact (e_pair L_grid).injective (Prod.ext (Fin.ext hj_nat) (Fin.ext hk_nat))
    hlam_O := fun L_grid _ l =>
      ⟨F.add_mem (natCast_mem F _) (F.mul_mem (natCast_mem F _) hαF),
       (isIntegral_natCast _).add ((isIntegral_natCast _).mul hα_int)⟩
    hlam_lat := fun L_grid _ l => by
      dsimp only
      have h1 : (((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) * (u : ℂ) ∈ L.lattice := by
        simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hu_lat ((e_pair L_grid l).1.val + 1)
      have h2 : (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * (α * (u : ℂ)) ∈ L.lattice := by
        simpa [nsmul_eq_mul] using L.lattice.nsmul_mem (hαL (u : ℂ) hu_lat) ((e_pair L_grid l).2.val + 1)
      have heq :
          ((((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α) * (u : ℂ) =
          (((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) * (u : ℂ) +
          (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * (α * (u : ℂ)) := by ring
      rw [heq]
      exact L.lattice.add_mem h1 h2
    hlam_norm := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 1 L_grid = L_grid ^ 2 := by simp [GridDataAssembly.gridCard]
      change ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖ ≤
        c_τ * (GridDataAssembly.gridCard 1 L_grid : ℝ) ^ (((1 : ℕ) : ℝ) / 2)
      conv_rhs => rw [hgc]
      have hsqrt : (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast (L_grid : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg L_grid)]
        norm_num
      rw [hsqrt]
      have hj_le : (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).1.isLt
      have hk_le : (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).2.isLt
      calc ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖
          ≤ ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ)‖ +
            ‖(((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖ := norm_add_le _ _
        _ = (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) +
            (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) * ‖α‖ := by
            rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (L_grid : ℝ) + (L_grid : ℝ) * ‖α‖ := by gcongr
        _ = c_τ * (L_grid : ℝ) := by dsimp only [c_τ]; ring
    hz_norm := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 1 L_grid = L_grid ^ 2 := by simp [GridDataAssembly.gridCard]
      change ‖((((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α) * (u : ℂ)‖ ≤
        C_0 * (GridDataAssembly.gridCard 1 L_grid : ℝ) ^ (((1 : ℕ) : ℝ) / 2)
      conv_rhs => rw [hgc]
      have hsqrt : (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast (L_grid : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg L_grid)]
        norm_num
      rw [hsqrt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hj_le : (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).1.isLt
      have hk_le : (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).2.isLt
      have hlam_bd : ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖ ≤
          c_τ * (L_grid : ℝ) := by
        calc ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖
            ≤ (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) * ‖α‖ := by
              calc _ ≤ ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ)‖ + ‖(((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖ :=
                    norm_add_le _ _
                _ = _ := by rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ (L_grid : ℝ) + (L_grid : ℝ) * ‖α‖ := by gcongr
          _ = c_τ * (L_grid : ℝ) := by dsimp only [c_τ]; ring
      dsimp only [C_0]
      nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) L_grid]
    hΦ_le := fun L_grid _ l => by
      have hgc : GridDataAssembly.gridCard 1 L_grid = L_grid ^ 2 := by simp [GridDataAssembly.gridCard]
      let lam_val : ℂ := (((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α
      change ‖Phi_O_fun A B L (lam_val * (u : ℂ)) 0‖ ≤
        C_Φ_O * Real.exp (c_Φ * (GridDataAssembly.gridCard 1 L_grid : ℝ) ^ 1)
      conv_rhs => rw [hgc]
      have hlat : lam_val * (u : ℂ) ∈ L.lattice := by
        dsimp only [lam_val]
        have h1 : (((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) * (u : ℂ) ∈ L.lattice := by
          simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hu_lat ((e_pair L_grid l).1.val + 1)
        have h2 : (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * (α * (u : ℂ)) ∈ L.lattice := by
          simpa [nsmul_eq_mul] using L.lattice.nsmul_mem (hαL (u : ℂ) hu_lat) ((e_pair L_grid l).2.val + 1)
        have heq :
            ((((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α) * (u : ℂ) =
            (((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) * (u : ℂ) +
            (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * (α * (u : ℂ)) := by ring
        rw [heq]; exact L.lattice.add_mem h1 h2
      have hj_le : (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).1.isLt
      have hk_le : (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (e_pair L_grid l).2.isLt
      have hlam_bd : ‖lam_val‖ ≤ c_τ * (L_grid : ℝ) := by
        dsimp only [lam_val]
        calc ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖
            ≤ (((e_pair L_grid l).1.val + 1 : ℕ) : ℝ) + (((e_pair L_grid l).2.val + 1 : ℕ) : ℝ) * ‖α‖ := by
              calc _ ≤ ‖(((e_pair L_grid l).1.val + 1 : ℕ) : ℂ)‖ + ‖(((e_pair L_grid l).2.val + 1 : ℕ) : ℂ) * α‖ :=
                    norm_add_le _ _
                _ = _ := by rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ (L_grid : ℝ) + (L_grid : ℝ) * ‖α‖ := by gcongr
          _ = c_τ * (L_grid : ℝ) := by dsimp only [c_τ]; ring
      have hz_bd : ‖lam_val * (u : ℂ)‖ ≤ C_0 * (L_grid : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [C_0]
        nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) L_grid]
      have hsq : ‖lam_val * (u : ℂ)‖ ^ 2 ≤ C_0 ^ 2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1 := by
        push_cast; rw [pow_one]
        calc ‖lam_val * (u : ℂ)‖ ^ 2 ≤ (C_0 * (L_grid : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hz_bd 2
          _ = C_0 ^ 2 * (L_grid : ℝ) ^ 2 := by ring
      calc ‖Phi_O_fun A B L (lam_val * (u : ℂ)) 0‖
          ≤ C_Φ_O * Real.exp (c_Φ_O * ‖lam_val * (u : ℂ)‖ ^ 2) := hPhi_bd _ hlat
        _ ≤ C_Φ_O * Real.exp (c_Φ * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
            dsimp only [c_Φ]
            nlinarith
  }

/-- Separation thresholds for `OriginPeriodGridPackage` ensuring
`P.C_w * log (4 * max 1 (pkg.c_τ * exp ν * K^(e/2) + 2)) < w 0`. -/
noncomputable def originThresholds {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (ν : ℝ) (_hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2) :
    ∀ i : Fin P.m, (Fin i.val → ℕ) → ℕ :=
  fun _ _ =>
    Nat.ceil ((P.C_w : ℝ) *
      Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) + 1

/-- Extract the multiplier tuple `lam : Fin P.K → ℂ` for `P : NonCircularParams` from `pkg`. -/
noncomputable def originLamOfParams {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (he : e = 1 ∨ e = 2)
    (pkg : OriginPeriodGridPackage A B L u e)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2) :
    Fin P.K → ℂ :=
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
  fun l => pkg.lam_grid P.L hL_ge2 (finCongr hK_card l)

/-- **Main Origin-Centered Bridge (`origin_oracle_of_concrete_surjectivity`):**
Given `pkg : OriginPeriodGridPackage A B L u e` (`e = 1` or `e = 2`, `L.g₂ = -4 A`, `L.g₃ = -4 B`)
and concrete surjectivity of `originEvFormal` at arbitrarily large `H`, directly constructs
`Section567Pipeline.HasSeparatedWeightContradictionData u e` (with ZERO `Y₀ ∈ F` assumption and
`x0 = 0`), yielding `cm_conclusion_of_pipeline` and `general_conclusion_of_pipeline`! -/
noncomputable def origin_oracle_of_concrete_surjectivity
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : OriginPeriodGridPackage A B L u e)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams he pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))) (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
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
  thresholds := originThresholds pkg
  contradiction_step := by
    intro ν hν P p q hq2 happrox w hw_min hw_mono hw_sep ε H₀ hε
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
      hsurj_all ν hν P p q hq2 happrox hw_min hw_mono hw_sep (max (max 1 H₀) H_pref)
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
    -- Step 1: Minor extraction via origin_minor_extraction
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
    -- Step 2: Arithmetic integrality lower bound via origin_cond3_integrality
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
    -- Step 3: Analytic Φ_O-factorization and G_entire Cauchy bounds
    have hw1_thresh : (P.C_w : ℝ) *
        Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) <
          (w ⟨0, P.hm_pos⟩ : ℝ) := by
      have hsep0 := hw_sep ⟨0, P.hm_pos⟩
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
    -- Step 4: Invoke Section567Pipeline.step_bounds_of_arith_and_analytic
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

/-- Direct CM conclusion (`Challenge.thm_cm`) from origin-centered period surjectivity (`e = 1`),
with ZERO `Y₀ ∈ F` assumption and `x0 = 0`. -/
theorem cm_conclusion_of_origin_surjectivity
    {A B : ℤ} {L : PeriodPair}
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F)
    (α : ℂ) (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℝ) (hu_lat : (u : ℂ) ∈ L.lattice) :
    let pkg := originPeriodGridPackage_CM A B L F hF α hαF hαim hαL u hu_lat
    (∀ (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inl rfl) pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))) (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx)) →
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 :=
  fun hsurj_all =>
    cm_conclusion_of_pipeline
      (origin_oracle_of_concrete_surjectivity (Or.inl rfl) hg₂ hg₃
        (originPeriodGridPackage_CM A B L F hF α hαF hαim hαL u hu_lat) hsurj_all)

/-- Direct General conclusion (`Challenge.thm_general`) from origin-centered period surjectivity (`e = 2`),
with ZERO `Y₀ ∈ F` assumption and `x0 = 0`. -/
theorem general_conclusion_of_origin_surjectivity
    {A B : ℤ} {L : PeriodPair}
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (u : ℝ) (hu_lat : (u : ℂ) ∈ L.lattice) :
    let pkg := originPeriodGridPackage_nonCM A B L u hu_lat
    (∀ (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        originThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inr rfl) pkg P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))) (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx)) →
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 :=
  fun hsurj_all =>
    general_conclusion_of_pipeline
      (origin_oracle_of_concrete_surjectivity (Or.inr rfl) hg₂ hg₃
        (originPeriodGridPackage_nonCM A B L u hu_lat) hsurj_all)

end OriginBridge

end EllipticLog.OriginPeriodEval
