import EllipticLog.BosmaLenstra
import EllipticLog.FormalGroupAnalytic
import EllipticLog.WeierstrassAddition
import EllipticLog.WeierstrassSigma

/-!
# Analytic Bosma–Lenstra Addition Transport and Theta Factorization (Proposition 2.2(b,c))

For a short Weierstrass elliptic curve `Y² Z = X³ + A X Z² + B Z³` with `A, B ∈ ℤ`, period lattice
`L : PeriodPair` satisfying `L.g₂ = -4 A` and `L.g₃ = -4 B`, and a point `Q = (X₁, Y₁, Z₁) ∈ ℂ³`
with `Y₁ ≠ 0`, `Z₁ ≠ 0`, and `z_Q ∉ L.lattice` satisfying `X₁ / Z₁ = ℘(z_Q)` and
`Y₁ / Z₁ = ℘'(z_Q) / 2`, we prove:

1. `F0_fun`, `F1_fun`, `F2_fun` are `AnalyticOnNhd ℂ` on `Metric.ball 0 (FormalGroupAnalytic.rE A B)`,
   with `F0_fun ... 0 = Y₁ * X₁`, `F1_fun ... 0 = Y₁ * Y₁`, `F2_fun ... 0 = Y₁ * Z₁`.
2. **Proposition 2.2(b) (`bosmaLenstra_ratios`):** There exists `r_Q > 0` (`r_Q ≤ rE A B`) such that
   on `Metric.ball 0 r_Q`, `z_Q + ℓ(z) ∉ L.lattice`, `F2_fun z ≠ 0`,
   `F0_fun z / F2_fun z = ℘(z_Q + ℓ(z))`, and `F1_fun z / F2_fun z = ℘'(z_Q + ℓ(z)) / 2`.
3. **Proposition 2.2(c) (`bosmaLenstra_factorization`):** `Phi_Q z := F2_fun z / Θ₂(z_Q + ℓ(z))` is
   `AnalyticOnNhd ℂ` and nonvanishing on `Metric.ball 0 r_Q`, satisfies
   `Phi_Q 0 = Y₁ * Z₁ / σ(z_Q)³`, and gives `Fᵢ_fun z = Phi_Q z * Θᵢ(z_Q + ℓ(z))` for `i = 0, 1, 2`.
-/

namespace EllipticLog.BosmaLenstraAnalytic

open Complex Filter Topology
open EllipticLog.BosmaLenstra
open EllipticLog.FormalGroupAnalytic
open EllipticLog.WeierstrassAddition
open EllipticLog.WeierstrassSigma

/-! ### Section 1: Analytic Bosma–Lenstra Functions `F0_fun, F1_fun, F2_fun` -/

/-- Holomorphic function `z ↦ F₀(Q, R(z))` with `R(z) = (z, -1, w(z))`. -/
noncomputable def F0_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (z : ℂ) : ℂ :=
  F0 (A : ℂ) (B : ℂ) X₁ Y₁ Z₁ z (-1) (wFun A B z)

/-- Holomorphic function `z ↦ F₁(Q, R(z))` with `R(z) = (z, -1, w(z))`. -/
noncomputable def F1_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (z : ℂ) : ℂ :=
  F1 (A : ℂ) (B : ℂ) X₁ Y₁ Z₁ z (-1) (wFun A B z)

/-- Holomorphic function `z ↦ F₂(Q, R(z))` with `R(z) = (z, -1, w(z))`. -/
noncomputable def F2_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (z : ℂ) : ℂ :=
  F2 (A : ℂ) (B : ℂ) X₁ Y₁ Z₁ z (-1) (wFun A B z)

theorem analyticOnNhd_F0_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    AnalyticOnNhd ℂ (F0_fun A B X₁ Y₁ Z₁) (Metric.ball 0 (rE A B)) := by
  intro z hz
  have hw : AnalyticAt ℂ (wFun A B) z := analyticOnNhd_wFun A B z hz
  unfold F0_fun F0
  fun_prop

theorem analyticOnNhd_F1_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    AnalyticOnNhd ℂ (F1_fun A B X₁ Y₁ Z₁) (Metric.ball 0 (rE A B)) := by
  intro z hz
  have hw : AnalyticAt ℂ (wFun A B) z := analyticOnNhd_wFun A B z hz
  unfold F1_fun F1
  fun_prop

theorem analyticOnNhd_F2_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    AnalyticOnNhd ℂ (F2_fun A B X₁ Y₁ Z₁) (Metric.ball 0 (rE A B)) := by
  intro z hz
  have hw : AnalyticAt ℂ (wFun A B) z := analyticOnNhd_wFun A B z hz
  unfold F2_fun F2
  fun_prop

@[simp] theorem F0_fun_zero (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    F0_fun A B X₁ Y₁ Z₁ 0 = Y₁ * X₁ := by
  unfold F0_fun
  rw [wFun_zero]
  exact F0_at_zero (A : ℂ) (B : ℂ) X₁ Y₁ Z₁

@[simp] theorem F1_fun_zero (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    F1_fun A B X₁ Y₁ Z₁ 0 = Y₁ * Y₁ := by
  unfold F1_fun
  rw [wFun_zero]
  exact F1_at_zero (A : ℂ) (B : ℂ) X₁ Y₁ Z₁

@[simp] theorem F2_fun_zero (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    F2_fun A B X₁ Y₁ Z₁ 0 = Y₁ * Z₁ := by
  unfold F2_fun
  rw [wFun_zero]
  exact F2_at_zero (A : ℂ) (B : ℂ) X₁ Y₁ Z₁

theorem F2_fun_zero_ne_zero (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY₁ : Y₁ ≠ 0) (hZ₁ : Z₁ ≠ 0) :
    F2_fun A B X₁ Y₁ Z₁ 0 ≠ 0 := by
  rw [F2_fun_zero]
  exact mul_ne_zero hY₁ hZ₁

/-! ### Section 2: Proposition 2.2(b) — Affine Ratios on a Neighborhood of `0` -/

/-- Helper: `wFun A B z ≠ 0` for `z ∈ Metric.ball 0 (rE A B)` with `z ≠ 0`. -/
private lemma wFun_ne_zero_of_ne_zero (A B : ℤ) {z : ℂ}
    (hz_ball : z ∈ Metric.ball 0 (rE A B)) (hz : z ≠ 0) :
    wFun A B z ≠ 0 := by
  intro hw0
  have heq := wFun_eq A B hz_ball
  rw [hw0] at heq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at heq
  exact hz (eq_zero_of_pow_eq_zero heq.symm)

/-- Proposition 2.2(b): On a neighborhood `Metric.ball 0 r_Q` (`0 < r_Q ≤ rE A B`),
    `z_Q + ℓ(z) ∉ L.lattice`, `F2_fun z ≠ 0`, and the projective ratios `F0_fun / F2_fun`
    and `F1_fun / F2_fun` agree with `℘(z_Q + ℓ(z))` and `℘'(z_Q + ℓ(z)) / 2`. -/
theorem bosmaLenstra_ratios (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (X₁ Y₁ Z₁ z_Q : ℂ) (hY₁ : Y₁ ≠ 0) (hZ₁ : Z₁ ≠ 0) (hz_Q : z_Q ∉ L.lattice)
    (hX₁ : X₁ / Z₁ = L.weierstrassP z_Q) (hY₁_eq : Y₁ / Z₁ = L.derivWeierstrassP z_Q / 2) :
    ∃ r_Q : ℝ, 0 < r_Q ∧ r_Q ≤ rE A B ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r_Q,
        z_Q + ellFun A B z ∉ L.lattice ∧
        F2_fun A B X₁ Y₁ Z₁ z ≠ 0 ∧
        F0_fun A B X₁ Y₁ Z₁ z / F2_fun A B X₁ Y₁ Z₁ z =
          L.weierstrassP (z_Q + ellFun A B z) ∧
        F1_fun A B X₁ Y₁ Z₁ z / F2_fun A B X₁ Y₁ Z₁ z =
          L.derivWeierstrassP (z_Q + ellFun A B z) / 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_le, hbridge⟩ := uniformization_bridge A B L hg₂ hg₃
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r₁ :=
    Metric.ball_mem_nhds 0 hr₁_pos
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z_Q + ellFun A B z ∉ L.lattice := by
    have hcont : ContinuousAt (fun z => z_Q + ellFun A B z) 0 :=
      continuousAt_const.add
        (analyticOnNhd_ellFun A B 0 (Metric.mem_ball_self (rE_pos A B))).continuousAt
    exact hcont.eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa [ellFun_zero] using hz_Q))
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), F2_fun A B X₁ Y₁ Z₁ z ≠ 0 := by
    have hcont : ContinuousAt (F2_fun A B X₁ Y₁ Z₁) 0 :=
      (analyticOnNhd_F2_fun A B X₁ Y₁ Z₁ 0 (Metric.mem_ball_self (rE_pos A B))).continuousAt
    exact hcont.eventually_ne (F2_fun_zero_ne_zero A B hY₁ hZ₁)
  let P₀ : ℂ := L.weierstrassP z_Q
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ),
      (P₀ ^ 3 + (A : ℂ) * P₀ + (B : ℂ)) * (wFun A B z) ^ 2 ≠ 1 := by
    have hcont : ContinuousAt (fun z =>
        (P₀ ^ 3 + (A : ℂ) * P₀ + (B : ℂ)) * (wFun A B z) ^ 2) 0 := by
      have hw_cont : ContinuousAt (wFun A B) 0 :=
        (analyticOnNhd_wFun A B 0 (Metric.mem_ball_self (rE_pos A B))).continuousAt
      fun_prop
    exact hcont.eventually_ne (by simp [wFun_zero])
  have hall := h1.and (h2.and (h3.and h4))
  obtain ⟨r_Q, hr_Q_pos, hr_Q⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨min r_Q r₁, lt_min hr_Q_pos hr₁_pos, (min_le_right _ _).trans hr₁_le, fun z hz => ?_⟩
  have hz_rQ : z ∈ Metric.ball (0 : ℂ) r_Q :=
    Metric.ball_subset_ball (min_le_left _ _) hz
  have hz_r1 : z ∈ Metric.ball (0 : ℂ) r₁ :=
    Metric.ball_subset_ball (min_le_right _ _) hz
  have hz_rE : z ∈ Metric.ball (0 : ℂ) (rE A B) :=
    Metric.ball_subset_ball hr₁_le hz_r1
  obtain ⟨_, hz_lat, hF2_ne, hpoly_ne⟩ := hr_Q z hz_rQ
  refine ⟨hz_lat, hF2_ne, ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨?_, ?_⟩
    · rw [F0_fun_zero, F2_fun_zero, ellFun_zero, add_zero, mul_div_mul_left _ _ hY₁, hX₁]
    · rw [F1_fun_zero, F2_fun_zero, ellFun_zero, add_zero, mul_div_mul_left _ _ hY₁, hY₁_eq]
  · have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_norm_lt : ‖z‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz_r1
    obtain ⟨hu_lat, hPu, hP'u⟩ := hbridge z hz_norm_pos hz_norm_lt
    have hw_ne : wFun A B z ≠ 0 := wFun_ne_zero_of_ne_zero A B hz_rE hz0
    let w : ℂ := wFun A B z
    let x₁ : ℂ := X₁ / Z₁
    let y₁ : ℂ := Y₁ / Z₁
    let x₂ : ℂ := z / w
    let y₂ : ℂ := -1 / w
    have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + (A : ℂ) * x₁ + (B : ℂ) := by
      have hsq := L.derivWeierstrassP_sq z_Q hz_Q
      rw [hg₂, hg₃] at hsq
      dsimp only [x₁, y₁]
      rw [hX₁, hY₁_eq]
      linear_combination hsq / 4
    have hcurve₂ : y₂ ^ 2 = x₂ ^ 3 + (A : ℂ) * x₂ + (B : ℂ) := by
      have hsq := L.derivWeierstrassP_sq (ellFun A B z) hu_lat
      rw [hg₂, hg₃] at hsq
      dsimp only [x₂, y₂, w]
      rw [← hPu, ← hP'u]
      linear_combination hsq / 4
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have hzw : z = P₀ * w := by
        have h1 : z / w = P₀ := by
          change x₂ = L.weierstrassP z_Q
          rw [← heq]
          exact hX₁
        exact (div_eq_iff hw_ne).mp h1
      have hweq : w = z ^ 3 + (A : ℂ) * z * w ^ 2 + (B : ℂ) * w ^ 3 := wFun_eq A B hz_rE
      have hfac : w * ((P₀ ^ 3 + (A : ℂ) * P₀ + (B : ℂ)) * w ^ 2 - 1) = 0 := by
        linear_combination -hweq - (z ^ 2 + z * (P₀ * w) + (P₀ * w) ^ 2 + (A : ℂ) * w ^ 2) * hzw
      exact hpoly_ne (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hw_ne))
    have hX1_eq : Z₁ * x₁ = X₁ := mul_div_cancel₀ X₁ hZ₁
    have hY1_eq : Z₁ * y₁ = Y₁ := mul_div_cancel₀ Y₁ hZ₁
    have hZ1_eq : Z₁ * 1 = Z₁ := mul_one Z₁
    have hx2_eq : w * x₂ = z := mul_div_cancel₀ z hw_ne
    have hy2_eq : w * y₂ = -1 := mul_div_cancel₀ (-1) hw_ne
    have hz2_eq : w * 1 = w := mul_one w
    have hF0_hom : F0_fun A B X₁ Y₁ Z₁ z =
        Z₁ ^ 2 * w ^ 2 * F0 (A : ℂ) (B : ℂ) x₁ y₁ 1 x₂ y₂ 1 := by
      have h := F0_homog (A : ℂ) (B : ℂ) Z₁ w x₁ y₁ 1 x₂ y₂ 1
      rw [hX1_eq, hY1_eq, hZ1_eq, hx2_eq, hy2_eq, hz2_eq] at h
      exact h
    have hF1_hom : F1_fun A B X₁ Y₁ Z₁ z =
        Z₁ ^ 2 * w ^ 2 * F1 (A : ℂ) (B : ℂ) x₁ y₁ 1 x₂ y₂ 1 := by
      have h := F1_homog (A : ℂ) (B : ℂ) Z₁ w x₁ y₁ 1 x₂ y₂ 1
      rw [hX1_eq, hY1_eq, hZ1_eq, hx2_eq, hy2_eq, hz2_eq] at h
      exact h
    have hF2_hom : F2_fun A B X₁ Y₁ Z₁ z =
        Z₁ ^ 2 * w ^ 2 * F2 (A : ℂ) (B : ℂ) x₁ y₁ 1 x₂ y₂ 1 := by
      have h := F2_homog (A : ℂ) (B : ℂ) Z₁ w x₁ y₁ 1 x₂ y₂ 1
      rw [hX1_eq, hY1_eq, hZ1_eq, hx2_eq, hy2_eq, hz2_eq] at h
      exact h
    have hscale_ne : Z₁ ^ 2 * w ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hZ₁) (pow_ne_zero 2 hw_ne)
    have hF2_aff_ne : F2 (A : ℂ) (B : ℂ) x₁ y₁ 1 x₂ y₂ 1 ≠ 0 := by
      intro h0
      rw [hF2_hom, h0, mul_zero] at hF2_ne
      exact hF2_ne rfl
    have hP_ne : L.weierstrassP (ellFun A B z) ≠ L.weierstrassP z_Q := by
      rw [hPu, ← hX₁]
      exact Ne.symm hx_ne
    have hsub_ne : L.weierstrassP (ellFun A B z) - L.weierstrassP z_Q ≠ 0 :=
      sub_ne_zero.mpr hP_ne
    have hP_add := weierstrassP_add L (ellFun A B z) z_Q hu_lat hz_Q
      (by rwa [add_comm]) hP_ne
    have hP'_add := derivWeierstrassP_add L (ellFun A B z) z_Q hu_lat hz_Q
      (by rwa [add_comm]) hP_ne
    refine ⟨?_, ?_⟩
    · have hratio_aff := F0_div_F2_eq_affine_add (A : ℂ) (B : ℂ) x₁ y₁ x₂ y₂
        hcurve₁ hcurve₂ hx_ne hF2_aff_ne
      rw [hF0_hom, hF2_hom, mul_div_mul_left _ _ hscale_ne, hratio_aff, add_comm z_Q, hP_add]
      dsimp only [x₁, y₁, x₂, y₂, w]
      rw [hX₁, hY₁_eq, ← hPu, ← hP'u]
      field_simp [hsub_ne]
      ring
    · have hratio_aff := F1_div_F2_eq_affine_add (A : ℂ) (B : ℂ) x₁ y₁ x₂ y₂
        hcurve₁ hcurve₂ hx_ne hF2_aff_ne
      rw [hF1_hom, hF2_hom, mul_div_mul_left _ _ hscale_ne, hratio_aff, add_comm z_Q, hP'_add, hP_add]
      dsimp only [x₁, y₁, x₂, y₂, w]
      rw [hX₁, hY₁_eq, ← hPu, ← hP'u]
      field_simp [hsub_ne]
      ring

/-! ### Section 3: Proposition 2.2(c) — Uniform Theta Factorization `Fᵢ = Φ_Q · Θᵢ` -/

/-- The holomorphic nonvanishing clearing factor `Φ_Q(z) = F₂(Q, R(z)) / Θ₂(z_Q + ℓ(z))`. -/
noncomputable def Phi_Q (A B : ℤ) (L : PeriodPair) (X₁ Y₁ Z₁ z_Q : ℂ) (z : ℂ) : ℂ :=
  F2_fun A B X₁ Y₁ Z₁ z / Theta2 L (z_Q + ellFun A B z)

@[simp] theorem Phi_Q_zero (A B : ℤ) (L : PeriodPair) (X₁ Y₁ Z₁ z_Q : ℂ) :
    Phi_Q A B L X₁ Y₁ Z₁ z_Q 0 = Y₁ * Z₁ / (sigma L z_Q) ^ 3 := by
  unfold Phi_Q Theta2
  rw [F2_fun_zero, ellFun_zero, add_zero]

/-- Proposition 2.2(c) (given a disc `Metric.ball 0 r_Q` satisfying Proposition 2.2(b)):
    `Phi_Q` is `AnalyticOnNhd ℂ` and nonvanishing on `Metric.ball 0 r_Q`, takes value
    `Y₁ * Z₁ / σ(z_Q)³` at `0`, and yields `Fᵢ_fun z = Phi_Q z * Θᵢ(z_Q + ℓ(z))` for `i = 0, 1, 2`. -/
theorem bosmaLenstra_factorization_on_ball (A B : ℤ) (L : PeriodPair)
    (X₁ Y₁ Z₁ z_Q : ℂ) {r_Q : ℝ} (hr_Q_le : r_Q ≤ rE A B)
    (hratios : ∀ z ∈ Metric.ball (0 : ℂ) r_Q,
      z_Q + ellFun A B z ∉ L.lattice ∧
      F2_fun A B X₁ Y₁ Z₁ z ≠ 0 ∧
      F0_fun A B X₁ Y₁ Z₁ z / F2_fun A B X₁ Y₁ Z₁ z =
        L.weierstrassP (z_Q + ellFun A B z) ∧
      F1_fun A B X₁ Y₁ Z₁ z / F2_fun A B X₁ Y₁ Z₁ z =
        L.derivWeierstrassP (z_Q + ellFun A B z) / 2) :
    AnalyticOnNhd ℂ (Phi_Q A B L X₁ Y₁ Z₁ z_Q) (Metric.ball (0 : ℂ) r_Q) ∧
    Phi_Q A B L X₁ Y₁ Z₁ z_Q 0 = Y₁ * Z₁ / (sigma L z_Q) ^ 3 ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r_Q,
      Phi_Q A B L X₁ Y₁ Z₁ z_Q z ≠ 0 ∧
      F0_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta0 L (z_Q + ellFun A B z) ∧
      F1_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta1 L (z_Q + ellFun A B z) ∧
      F2_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta2 L (z_Q + ellFun A B z) := by
  have hTheta2_ne : ∀ z ∈ Metric.ball (0 : ℂ) r_Q, Theta2 L (z_Q + ellFun A B z) ≠ 0 := by
    intro z hz
    have hlat := (hratios z hz).1
    unfold Theta2
    exact pow_ne_zero 3 ((sigma_zero_iff L _).not.mpr hlat)
  refine ⟨?_, Phi_Q_zero A B L X₁ Y₁ Z₁ z_Q, ?_⟩
  · intro z hz
    have hz_rE : z ∈ Metric.ball (0 : ℂ) (rE A B) := Metric.ball_subset_ball hr_Q_le hz
    have hF2_an : AnalyticAt ℂ (F2_fun A B X₁ Y₁ Z₁) z := analyticOnNhd_F2_fun A B X₁ Y₁ Z₁ z hz_rE
    have hT2_an : AnalyticAt ℂ (fun w => Theta2 L (z_Q + ellFun A B w)) z := by
      have harg : AnalyticAt ℂ (fun w => z_Q + ellFun A B w) z :=
        analyticAt_const.add (analyticOnNhd_ellFun A B z hz_rE)
      have hT2 : AnalyticAt ℂ (Theta2 L) (z_Q + ellFun A B z) :=
        (differentiable_Theta2 L).analyticAt _
      exact hT2.fun_comp (f := fun w => z_Q + ellFun A B w) harg
    exact hF2_an.div hT2_an (hTheta2_ne z hz)
  · intro z hz
    obtain ⟨hlat, hF2_ne, hR0, hR1⟩ := hratios z hz
    have hT2_ne : Theta2 L (z_Q + ellFun A B z) ≠ 0 := hTheta2_ne z hz
    refine ⟨div_ne_zero hF2_ne hT2_ne, ?_, ?_, ?_⟩
    · have hF0 : F0_fun A B X₁ Y₁ Z₁ z =
          F2_fun A B X₁ Y₁ Z₁ z * L.weierstrassP (z_Q + ellFun A B z) := by
        rw [(div_eq_iff hF2_ne).mp hR0, mul_comm]
      rw [hF0, Phi_Q, Theta0, ← Theta2]
      field_simp [hT2_ne]
    · have hF1 : F1_fun A B X₁ Y₁ Z₁ z =
          F2_fun A B X₁ Y₁ Z₁ z * (L.derivWeierstrassP (z_Q + ellFun A B z) / 2) := by
        rw [(div_eq_iff hF2_ne).mp hR1, mul_comm]
      rw [hF1, Phi_Q, Theta1_eq_of_notMem L hlat, ← Theta2]
      field_simp [hT2_ne]
    · rw [Phi_Q, div_mul_cancel₀ _ hT2_ne]

/-- Proposition 2.2(c): Combined existential theorem giving `r_Q > 0` (`r_Q ≤ rE A B`) on which
    `Phi_Q` is `AnalyticOnNhd ℂ` and nonvanishing, `Phi_Q 0 = Y₁ * Z₁ / σ(z_Q)³`, and
    `Fᵢ_fun z = Phi_Q z * Θᵢ(z_Q + ℓ(z))` for `i = 0, 1, 2`. -/
theorem bosmaLenstra_factorization (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (X₁ Y₁ Z₁ z_Q : ℂ) (hY₁ : Y₁ ≠ 0) (hZ₁ : Z₁ ≠ 0) (hz_Q : z_Q ∉ L.lattice)
    (hX₁ : X₁ / Z₁ = L.weierstrassP z_Q) (hY₁_eq : Y₁ / Z₁ = L.derivWeierstrassP z_Q / 2) :
    ∃ r_Q : ℝ, 0 < r_Q ∧ r_Q ≤ rE A B ∧
      AnalyticOnNhd ℂ (Phi_Q A B L X₁ Y₁ Z₁ z_Q) (Metric.ball (0 : ℂ) r_Q) ∧
      Phi_Q A B L X₁ Y₁ Z₁ z_Q 0 = Y₁ * Z₁ / (sigma L z_Q) ^ 3 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r_Q,
        z_Q + ellFun A B z ∉ L.lattice ∧
        F2_fun A B X₁ Y₁ Z₁ z ≠ 0 ∧
        Phi_Q A B L X₁ Y₁ Z₁ z_Q z ≠ 0 ∧
        F0_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta0 L (z_Q + ellFun A B z) ∧
        F1_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta1 L (z_Q + ellFun A B z) ∧
        F2_fun A B X₁ Y₁ Z₁ z = Phi_Q A B L X₁ Y₁ Z₁ z_Q z * Theta2 L (z_Q + ellFun A B z) := by
  obtain ⟨r_Q, hr_Q_pos, hr_Q_le, hratios⟩ :=
    bosmaLenstra_ratios A B L hg₂ hg₃ X₁ Y₁ Z₁ z_Q hY₁ hZ₁ hz_Q hX₁ hY₁_eq
  obtain ⟨hPhi_an, hPhi_zero, hfac⟩ :=
    bosmaLenstra_factorization_on_ball A B L X₁ Y₁ Z₁ z_Q hr_Q_le hratios
  refine ⟨r_Q, hr_Q_pos, hr_Q_le, hPhi_an, hPhi_zero, fun z hz => ?_⟩
  obtain ⟨hlat, hF2_ne, _, _⟩ := hratios z hz
  obtain ⟨hPhi_ne, h0, h1, h2⟩ := hfac z hz
  exact ⟨hlat, hF2_ne, hPhi_ne, h0, h1, h2⟩

end EllipticLog.BosmaLenstraAnalytic
