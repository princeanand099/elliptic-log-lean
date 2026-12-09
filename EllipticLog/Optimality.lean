import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Structural Optimality of the Exponent Threshold (Section 8, Proposition 8.1)

This file formalizes Section 8 (Proposition 8.1) of
*Irrationality Exponents of Real Elliptic Logarithms*:

- **Part (a) Arithmetic barrier:**
  - `exists_large_abs_of_finset_int` and `prop_8_1_a_height_barrier`: among any `K ≥ 2` distinct
    integers `S ⊂ ℤ`, at least one `λ ∈ S` satisfies `|λ| ≥ ⌊K / 2⌋`, so the maximum canonical
    height satisfies `max_{λ ∈ S} λ² h_P ≥ ⌊K / 2⌋² h_P` (Eq. (8.1)).
  - `prop_8_1_a_volume_barrier`: for `e = 2`, if `w_0 ≥ c * K^2` and `K * (w_0 / v_0) * θ^m < 1`,
    then `K^3 < (v_0 / c) * θ^(-m)` (and hence `K < ((v_0 / c) * θ^(-m))^(1/3)`).

- **Part (b) Analytic Bernstein-ellipse optimality:**
  - `nuCrit α := 2 + 1 / α` is strictly decreasing on `(0, ∞)`, satisfies `3 ≤ nuCrit α` for all
    `α ∈ (0, 1]` with equality iff `α = 1`.
  - `prop_8_1_b_limit`: for every `α > 0`,
    `lim_{θ → 1⁻} (1 - θ) / (θ ^ ((1 + α) / (1 + 2 * α)) - θ) = 2 + 1 / α = nuCrit α`
    (Eq. (8.2)).
  - `prop_8_1_b_volume_scaling` and `prop_8_1_b_exponent_identity`: the Bernstein-ellipse volume
    scaling `K^(1 + 2α) ≤ (v_0 / (2c)) * θ^(-m)` and the Case 2 decay exponent identity
    `1 - α / (1 + 2α) = (1 + α) / (1 + 2α)`.
-/

namespace EllipticLog

open Filter Topology

/-! ### Part (a): Arithmetic height and volume barriers -/

/-- Pigeonhole principle on `ℤ`: any finite set `S : Finset ℤ` of cardinality `K ≥ 2` contains an
element `λ ∈ S` with `|λ| ≥ ⌊K / 2⌋`. -/
theorem exists_large_abs_of_finset_int (S : Finset ℤ) (hK : 2 ≤ S.card) :
    ∃ k ∈ S, S.card / 2 ≤ k.natAbs := by
  by_contra h
  push Not at h
  set m : ℕ := S.card / 2 with hm_def
  have hm_pos : 1 ≤ m := by omega
  let box : Finset ℤ := Finset.Ioo (-(m : ℤ)) (m : ℤ)
  have hsub : S ⊆ box := by
    intro k hk
    have hlt : k.natAbs < m := h k hk
    simp only [box, Finset.mem_Ioo]
    omega
  have hcard_le : S.card ≤ box.card := Finset.card_le_card hsub
  have hbox_card : box.card = 2 * m - 1 := by
    simp only [box, Int.card_Ioo]
    omega
  omega

/-- **Proposition 8.1(a), Eq. (8.1) (Arithmetic height barrier):**
For any finite subset `S ⊂ ℤ` of cardinality `K ≥ 2` and any nonnegative height `hP ≥ 0`,
there exists `λ ∈ S` with `λ² · hP ≥ ⌊K / 2⌋² · hP`. -/
theorem prop_8_1_a_height_barrier (S : Finset ℤ) (hK : 2 ≤ S.card) (hP : ℝ) (hhP : 0 ≤ hP) :
    ∃ k ∈ S, ((S.card / 2 : ℕ) : ℝ) ^ 2 * hP ≤ (k : ℝ) ^ 2 * hP := by
  obtain ⟨k, hkS, hkle⟩ := exists_large_abs_of_finset_int S hK
  refine ⟨k, hkS, ?_⟩
  have h1 : ((S.card / 2 : ℕ) : ℝ) ≤ |(k : ℝ)| := by
    have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast]
    exact_mod_cast hkle
  have h2 : ((S.card / 2 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ((S.card / 2 : ℕ) : ℝ) := by positivity
    calc ((S.card / 2 : ℕ) : ℝ) ^ 2
        ≤ |(k : ℝ)| ^ 2 := by nlinarith
      _ = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
  exact mul_le_mul_of_nonneg_right h2 hhP

/-- **Proposition 8.1(a) (Volume-barrier bound for `e = 2`):**
If `w₀ ≥ c · K²` and `K · (w₀ / v₀) · θ^m < 1` (with `c, v₀, θ, K > 0`), then
`K³ < (v₀ / c) · θ^(-m)` and `K < ((v₀ / c) · θ^(-m))^(1/3)`. -/
theorem prop_8_1_a_volume_barrier {c v₀ θ K w₀ : ℝ} {m : ℕ}
    (hc : 0 < c) (hv₀ : 0 < v₀) (hθ : 0 < θ) (hK : 0 < K)
    (hw₀ : c * K ^ 2 ≤ w₀)
    (hvol : K * (w₀ / v₀) * θ ^ m < 1) :
    K ^ 3 < (v₀ / c) * θ ^ (-(m : ℤ)) ∧
    K < ((v₀ / c) * θ ^ (-(m : ℤ))) ^ ((1 : ℝ) / 3) := by
  have hθm_pos : 0 < θ ^ m := pow_pos hθ m
  have hstep1 : c * K ^ 3 / v₀ * θ ^ m < 1 := by
    have hmul : K * (c * K ^ 2 / v₀) * θ ^ m ≤ K * (w₀ / v₀) * θ ^ m := by
      gcongr
    have heq : K * (c * K ^ 2 / v₀) * θ ^ m = c * K ^ 3 / v₀ * θ ^ m := by ring
    linarith
  have hK3 : K ^ 3 < (v₀ / c) * θ ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    have h1 : c * K ^ 3 * θ ^ m < v₀ := by
      have : c * K ^ 3 / v₀ * θ ^ m = (c * K ^ 3 * θ ^ m) / v₀ := by ring
      rw [this, div_lt_one hv₀] at hstep1
      exact hstep1
    have h2 : K ^ 3 < v₀ / (c * θ ^ m) := by
      rw [lt_div_iff₀ (mul_pos hc hθm_pos)]
      linarith
    have h3 : v₀ / (c * θ ^ m) = v₀ / c * (θ ^ m)⁻¹ := by
      field_simp
    rwa [h3] at h2
  refine ⟨hK3, ?_⟩
  have hrhs_pos : 0 < (v₀ / c) * θ ^ (-(m : ℤ)) := by positivity
  have hK_eq : K = (K ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast K 3, ← Real.rpow_mul (le_of_lt hK)]
    norm_num
  rw [hK_eq]
  exact Real.rpow_lt_rpow (by positivity) hK3 (by norm_num)

/-! ### Part (b): Analytic Bernstein-ellipse optimality -/

/-- The critical irrationality exponent threshold `ν_crit(α) = 2 + 1 / α` for the Bernstein
ellipse `ℰ(α)` with semi-minor axis `b = K^α` (`α ∈ (0, 1]`). -/
noncomputable def nuCrit (α : ℝ) : ℝ := 2 + 1 / α

/-- `nuCrit` is strictly decreasing on `(0, ∞)`. -/
theorem nuCrit_strictAntiOn_Ioi : StrictAntiOn nuCrit (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [nuCrit]
  have hdiv : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  linarith

/-- `nuCrit` is strictly decreasing on `(0, 1]`. -/
theorem nuCrit_strictAntiOn : StrictAntiOn nuCrit (Set.Ioc (0 : ℝ) 1) :=
  nuCrit_strictAntiOn_Ioi.mono (fun _ hx => hx.1)

/-- For every `α ∈ (0, 1]`, `3 ≤ nuCrit α`. -/
theorem three_le_nuCrit {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 3 ≤ nuCrit α := by
  simp only [nuCrit]
  have h1 : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  linarith

/-- For `α ∈ (0, 1]`, `nuCrit α = 3` if and only if `α = 1`. -/
theorem nuCrit_eq_three_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    nuCrit α = 3 ↔ α = 1 := by
  constructor
  · intro h
    simp only [nuCrit] at h
    have h1 : 1 / α = 1 := by linarith
    rw [div_eq_iff (ne_of_gt hα0)] at h1
    linarith
  · rintro rfl
    simp [nuCrit]
    norm_num

/-- **Proposition 8.1(b), Eq. (8.2) (Limiting irrationality exponent threshold):**
For every `α > 0`,
`lim_{θ → 1⁻} (1 - θ) / (θ ^ ((1 + α) / (1 + 2α)) - θ) = 2 + 1 / α = nuCrit α`. -/
theorem prop_8_1_b_limit {α : ℝ} (hα : 0 < α) :
    Tendsto (fun θ : ℝ => (1 - θ) / (θ ^ ((1 + α) / (1 + 2 * α)) - θ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (nuCrit α)) := by
  set p : ℝ := (1 + α) / (1 + 2 * α) with hp_def
  have hden_pos : 0 < 1 + 2 * α := by linarith
  have hp_sub_one : p - 1 = -α / (1 + 2 * α) := by
    rw [hp_def]
    field_simp
    ring
  have hp_sub_one_ne : p - 1 ≠ 0 := by
    rw [hp_sub_one]
    exact div_ne_zero (by linarith) (ne_of_gt hden_pos)
  have hderiv : HasDerivAt (fun θ : ℝ => θ ^ p) p 1 := by
    have h := Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
    simpa using h
  have hslope : Tendsto (fun θ : ℝ => (θ - 1)⁻¹ * (θ ^ p - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds p) := by
    have h := (hasDerivAt_iff_tendsto_slope).mp hderiv
    have hfun : slope (fun θ : ℝ => θ ^ p) 1 = fun θ : ℝ => (θ - 1)⁻¹ * (θ ^ p - 1) := by
      ext θ
      simp [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at h
  have hslope_left : Tendsto (fun θ : ℝ => (θ - 1)⁻¹ * (θ ^ p - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds p) :=
    hslope.mono_left (nhdsWithin_mono 1 (fun x hx => ne_of_lt hx))
  have hdenom_lim : Tendsto (fun θ : ℝ => (θ - 1)⁻¹ * (θ ^ p - 1) - 1)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (p - 1)) :=
    hslope_left.sub tendsto_const_nhds
  have hquot_lim : Tendsto (fun θ : ℝ => (-1 : ℝ) / ((θ - 1)⁻¹ * (θ ^ p - 1) - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((-1 : ℝ) / (p - 1))) :=
    tendsto_const_nhds.div hdenom_lim hp_sub_one_ne
  have hval : (-1 : ℝ) / (p - 1) = nuCrit α := by
    rw [hp_sub_one, nuCrit]
    field_simp
    ring
  rw [hval] at hquot_lim
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp only [Set.mem_Iio] at hθ
  have hne : θ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hθ)
  have h1 : (θ - 1)⁻¹ * (θ ^ p - 1) - 1 = (θ ^ p - θ) / (θ - 1) := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

/-- **Proposition 8.1(b) (Volume scaling for the Bernstein ellipse `ℰ(α)`):**
If `w₀ ≥ c · K^(2α)` and `K · (w₀ / v₀) · θ^m ≤ 1 / 2`, then
`K^(1 + 2α) ≤ (v₀ / (2c)) · θ^(-m)`. -/
theorem prop_8_1_b_volume_scaling {α c v₀ θ K w₀ : ℝ} {m : ℕ}
    (hc : 0 < c) (hv₀ : 0 < v₀) (hθ : 0 < θ) (hK : 0 < K)
    (hw₀ : c * K ^ (2 * α) ≤ w₀)
    (hvol : K * (w₀ / v₀) * θ ^ m ≤ 1 / 2) :
    K ^ (1 + 2 * α) ≤ (v₀ / (2 * c)) * θ ^ (-(m : ℤ)) := by
  have hθm_pos : 0 < θ ^ m := pow_pos hθ m
  have hKpow : K ^ (1 + 2 * α) = K * K ^ (2 * α) := by
    rw [Real.rpow_add hK, Real.rpow_one]
  have h1 : K * (c * K ^ (2 * α) / v₀) * θ ^ m ≤ 1 / 2 :=
    le_trans (by gcongr) hvol
  rw [zpow_neg, zpow_natCast, hKpow]
  have h2 : 2 * c * (K * K ^ (2 * α)) * θ ^ m ≤ v₀ := by
    have heq : K * (c * K ^ (2 * α) / v₀) * θ ^ m =
        (c * (K * K ^ (2 * α)) * θ ^ m) / v₀ := by ring
    rw [heq, div_le_iff₀ hv₀] at h1
    linarith
  have h3 : K * K ^ (2 * α) ≤ v₀ / (2 * c * θ ^ m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4 : v₀ / (2 * c * θ ^ m) = v₀ / (2 * c) * (θ ^ m)⁻¹ := by
    field_simp
  rwa [h4] at h3

/-- **Proposition 8.1(b) (Case 2 decay exponent identity):**
For `α > 0`, `1 - α / (1 + 2α) = (1 + α) / (1 + 2α)`, and substituting
`K = C · θ^(-m / (1 + 2α))` gives `K^α · (θ / A)^m = C^α · (θ^((1 + α) / (1 + 2α)) / A)^m`. -/
theorem prop_8_1_b_exponent_identity {α C θ A : ℝ} (m : ℕ)
    (hα : 0 < α) (hC : 0 < C) (hθ : 0 < θ) :
    1 - α / (1 + 2 * α) = (1 + α) / (1 + 2 * α) ∧
    (C * θ ^ (-(m : ℝ) / (1 + 2 * α))) ^ α * (θ / A) ^ m =
      C ^ α * (θ ^ ((1 + α) / (1 + 2 * α)) / A) ^ m := by
  have hden : 1 + 2 * α ≠ 0 := by linarith
  have hexp : 1 - α / (1 + 2 * α) = (1 + α) / (1 + 2 * α) := by
    field_simp
    ring
  refine ⟨hexp, ?_⟩
  rw [Real.mul_rpow (le_of_lt hC) (le_of_lt (Real.rpow_pos_of_pos hθ _))]
  rw [← Real.rpow_mul (le_of_lt hθ)]
  rw [div_pow, div_pow]
  rw [← Real.rpow_natCast θ m, ← Real.rpow_natCast (θ ^ ((1 + α) / (1 + 2 * α))) m]
  rw [← Real.rpow_mul (le_of_lt hθ)]
  have hmul : C ^ α * θ ^ (-(m : ℝ) / (1 + 2 * α) * α) * (θ ^ (m : ℝ) / A ^ m) =
      C ^ α * ((θ ^ (-(m : ℝ) / (1 + 2 * α) * α) * θ ^ (m : ℝ)) / A ^ m) := by ring
  rw [hmul, ← Real.rpow_add hθ]
  have hpow_eq : -(m : ℝ) / (1 + 2 * α) * α + (m : ℝ) = (1 + α) / (1 + 2 * α) * (m : ℝ) := by
    field_simp
    ring
  rw [hpow_eq]

end EllipticLog
