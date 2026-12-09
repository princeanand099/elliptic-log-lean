import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import EllipticLog.WeierstrassSigma
import EllipticLog.FormalGroupAnalytic
import EllipticLog.BosmaLenstraAnalytic
import Mathlib.Tactic

/-!
# Cauchy Coefficient Bounds and Global Entire Row Expansion (Section 6.1–6.2, Lemma 6.1)

Proves the complex-analytic Cauchy coefficient inequalities and global entire function
bounds used in Lemma 6.1 and Proposition 6.2:
1. `norm_iteratedDeriv_div_factorial_le`: Cauchy's coefficient inequality on `Metric.sphere 0 R`:
   `‖iteratedDeriv k f 0 / k!‖ ≤ M * R ^ (-k)`.
2. `G_entire_differentiable` and `norm_G_entire_le`: for `G_{a₀, b, a; β}(w)` of eq. (6.7),
   `G_entire` is entire and bounded on `‖w‖ ≤ R₂` (`R₂ ≥ 4`) by
   `(C_Θ * exp (c_Θ * R₂²)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁)`.
3. `norm_eps_le`: perturbation bound `‖λ (p_i / q_i - u) + τ_i(z)‖ ≤ C_ε(K) * exp (-ν * w_i)`
   on `‖z‖ ≤ ρ₀` (eq. (6.3)).
-/

namespace EllipticLog.RowExpansionBridge

/-- Cauchy's Taylor coefficient inequality on `Metric.sphere 0 R` (`R > 0`):
    if `f` is `DiffContOnCl ℂ f (Metric.ball 0 R)` and `∀ z ∈ Metric.sphere 0 R, ‖f z‖ ≤ M`,
    then `‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ ≤ M * R ^ (-(k : ℤ))`. -/
theorem norm_iteratedDeriv_div_factorial_le {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ ≤ M * R ^ (-(k : ℤ)) := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hf hM
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ hfact_pos]
  calc ‖iteratedDeriv k f 0‖
      ≤ (Nat.factorial k : ℝ) * M / R ^ k := h1
    _ = M * R ^ (-(k : ℤ)) * (Nat.factorial k : ℝ) := by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
        ring

/-- The global entire function `G_{a₀, b, a; β}(w)` of Lemma 6.1 (eq. (6.7)). -/
noncomputable def G_entire {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) (w : ℂ) : ℂ :=
  (WeierstrassSigma.Theta0 L w) ^ a₀ *
  (WeierstrassSigma.Theta1 L w) ^ b *
  (WeierstrassSigma.Theta2 L w) ^ (d_H - a₀ - b) *
  ∏ i : Fin m, (Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)

/-- `G_entire` is entire (`Differentiable ℂ`) for all `(a₀, b, a, β)`. -/
theorem differentiable_G_entire {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) :
    Differentiable ℂ (G_entire L d_H a₀ b a β) := by
  unfold G_entire
  apply Differentiable.mul
  · apply Differentiable.mul
    · apply Differentiable.mul
      · exact (WeierstrassSigma.differentiable_Theta0 L).pow a₀
      · exact (WeierstrassSigma.differentiable_Theta1 L).pow b
    · exact (WeierstrassSigma.differentiable_Theta2 L).pow (d_H - a₀ - b)
  · exact Differentiable.fun_finsetProd (f := fun i w => (Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)) fun i _ =>
      (differentiable_id.pow _).const_mul _

/-- Elementary bound `Nat.choose n k ≤ 2 ^ n`. -/
lemma choose_le_two_pow (n k : ℕ) : (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : Nat.choose n k ≤ 2 ^ n := by
    calc Nat.choose n k ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by
          by_cases hk : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h

/-- Global entire function uniform bound on `‖w‖ ≤ R₂` (Section 6.2, eq. (6.11)):
    if `max(‖Θ₀ w‖, ‖Θ₁ w‖, ‖Θ₂ w‖) ≤ C_Θ exp(c_Θ ‖w‖²)`, `a₀ + b ≤ d_H ≤ H / w₀`,
    `∑ a_i ≤ H / w₁`, and `1 ≤ R₂`, then
    `‖G_entire L d_H a₀ b a β w‖ ≤ (C_Θ exp(c_Θ R₂²)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁)`. -/
theorem norm_G_entire_le {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) {C_Θ c_Θ R₂ H w₀ w₁ : ℝ}
    (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) (hR₂ : 1 ≤ R₂)
    (hab : a₀ + b ≤ d_H)
    (hdH : (d_H : ℝ) ≤ H / w₀)
    (ha_sum : ((∑ i : Fin m, a i : ℕ) : ℝ) ≤ H / w₁)
    (hΘ : ∀ w : ℂ, max ‖WeierstrassSigma.Theta0 L w‖
        (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤
      C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2))
    {w : ℂ} (hw : ‖w‖ ≤ R₂) :
    ‖G_entire L d_H a₀ b a β w‖ ≤
      (C_Θ * Real.exp (c_Θ * R₂ ^ 2)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁) := by
  set B := C_Θ * Real.exp (c_Θ * R₂ ^ 2)
  have hB_ge1 : 1 ≤ B := by
    have hexp : 1 ≤ Real.exp (c_Θ * R₂ ^ 2) := Real.one_le_exp (by positivity)
    nlinarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hΘw : max ‖WeierstrassSigma.Theta0 L w‖
      (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤ B := by
    refine (hΘ w).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) hc_Θ.le
  have h0 : ‖WeierstrassSigma.Theta0 L w‖ ≤ B := (le_max_left _ _).trans hΘw
  have h1 : ‖WeierstrassSigma.Theta1 L w‖ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hΘw
  have h2 : ‖WeierstrassSigma.Theta2 L w‖ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hΘw
  have hΘ_prod : ‖(WeierstrassSigma.Theta0 L w) ^ a₀ * (WeierstrassSigma.Theta1 L w) ^ b *
      (WeierstrassSigma.Theta2 L w) ^ (d_H - a₀ - b)‖ ≤ B ^ (H / w₀) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    calc ‖WeierstrassSigma.Theta0 L w‖ ^ a₀ * ‖WeierstrassSigma.Theta1 L w‖ ^ b *
          ‖WeierstrassSigma.Theta2 L w‖ ^ (d_H - a₀ - b)
        ≤ B ^ a₀ * B ^ b * B ^ (d_H - a₀ - b) := by
          apply mul_le_mul
          · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 a₀)
              (pow_le_pow_left₀ (norm_nonneg _) h1 b) (pow_nonneg (norm_nonneg _) _) (by positivity)
          · exact pow_le_pow_left₀ (norm_nonneg _) h2 _
          · exact pow_nonneg (norm_nonneg _) _
          · positivity
      _ = B ^ (a₀ + b + (d_H - a₀ - b)) := by rw [← pow_add, ← pow_add]
      _ = B ^ d_H := by congr 1; omega
      _ = B ^ (d_H : ℝ) := (Real.rpow_natCast B d_H).symm
      _ ≤ B ^ (H / w₀) := Real.rpow_le_rpow_of_exponent_le hB_ge1 hdH
  have h2R2_ge1 : 1 ≤ 2 * R₂ := by linarith
  have hpoly_prod : ‖∏ i : Fin m, (Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)‖ ≤
      (2 * R₂) ^ (H / w₁) := by
    rw [norm_prod]
    calc ∏ i : Fin m, ‖(Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)‖
        ≤ ∏ i : Fin m, (2 * R₂) ^ (a i) := by
          have hterm : ∀ i : Fin m, ‖(Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)‖ ≤ (2 * R₂) ^ (a i) := by
            intro i
            rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
            apply mul_le_mul (choose_le_two_pow (a i) (β i)) _ (pow_nonneg (norm_nonneg w) _) (by positivity)
            calc ‖w‖ ^ (a i - β i) ≤ R₂ ^ (a i - β i) := pow_le_pow_left₀ (norm_nonneg w) hw _
              _ ≤ R₂ ^ (a i) := pow_le_pow_right₀ hR₂ (Nat.sub_le (a i) (β i))
          have hind : ∀ s : Finset (Fin m), ∏ i ∈ s, ‖(Nat.choose (a i) (β i) : ℂ) * w ^ (a i - β i)‖ ≤ ∏ i ∈ s, (2 * R₂) ^ (a i) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert x s hxs ih =>
              rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
              exact mul_le_mul (hterm x) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact hind Finset.univ
      _ = (2 * R₂) ^ (∑ i : Fin m, a i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 * R₂) ^ ((∑ i : Fin m, a i : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 * R₂) ^ (H / w₁) := Real.rpow_le_rpow_of_exponent_le h2R2_ge1 ha_sum
  unfold G_entire
  rw [norm_mul]
  exact mul_le_mul hΘ_prod hpoly_prod (norm_nonneg _) (Real.rpow_nonneg hB_pos.le _)

/-- Perturbation bound (Section 6.1, eq. (6.3)):
    if `‖λ‖ ≤ c_τ K^(e/2)`, `|u - p/q| ≤ q^(-ν)`, `w_i - 1 < log q`, and
    `‖τ_i(z)‖ ≤ 2 C_ℓ exp(-ν w_i)`, then `‖λ (p/q - u) + τ_i(z)‖ ≤ C_ε(K) exp(-ν w_i)`. -/
theorem norm_eps_le {lam tau : ℂ} {u p q c_τ C_ℓ K ν w_i : ℝ} {e : ℕ}
    (hq : 1 < q) (hν : 0 < ν) (hK : 0 ≤ K) (hc_τ : 0 ≤ c_τ) (_hC_ℓ : 0 ≤ C_ℓ)
    (hlam : ‖lam‖ ≤ c_τ * K ^ ((e : ℝ) / 2))
    (happrox : |u - p / q| ≤ q ^ (-ν))
    (hw : w_i - 1 < Real.log q)
    (htau : ‖tau‖ ≤ 2 * C_ℓ * Real.exp (-(ν * w_i))) :
    ‖lam * ((p : ℂ) / (q : ℂ) - (u : ℂ)) + tau‖ ≤
      max 1 (c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) + 2 * C_ℓ) * Real.exp (-(ν * w_i)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_rpow : q ^ (-ν) ≤ Real.exp ν * Real.exp (-(ν * w_i)) := by
    rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hdiff : ‖(p : ℂ) / (q : ℂ) - (u : ℂ)‖ = |u - p / q| := by
    have h1 : (p : ℂ) / (q : ℂ) - (u : ℂ) = ((p / q - u : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h1 : ‖lam * ((p : ℂ) / (q : ℂ) - (u : ℂ))‖ ≤
      c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) * Real.exp (-(ν * w_i)) := by
    rw [norm_mul, hdiff]
    calc ‖lam‖ * |u - p / q|
        ≤ (c_τ * K ^ ((e : ℝ) / 2)) * (Real.exp ν * Real.exp (-(ν * w_i))) :=
          mul_le_mul hlam (happrox.trans hq_rpow) (abs_nonneg _) (by positivity)
      _ = c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) * Real.exp (-(ν * w_i)) := by ring
  calc ‖lam * ((p : ℂ) / (q : ℂ) - (u : ℂ)) + tau‖
      ≤ ‖lam * ((p : ℂ) / (q : ℂ) - (u : ℂ))‖ + ‖tau‖ := norm_add_le _ _
    _ ≤ c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) * Real.exp (-(ν * w_i)) +
          2 * C_ℓ * Real.exp (-(ν * w_i)) := add_le_add h1 htau
    _ = (c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) + 2 * C_ℓ) * Real.exp (-(ν * w_i)) := by ring
    _ ≤ max 1 (c_τ * Real.exp ν * K ^ ((e : ℝ) / 2) + 2 * C_ℓ) * Real.exp (-(ν * w_i)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end EllipticLog.RowExpansionBridge
