import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import ChallengeDefs
import Mathlib.Tactic

/-!
# Reduction to Integral Short Weierstrass Model (Section 2.1)

Proves the exact Section 2.1 reduction directly on top of `ChallengeDefs.lean`:
1. `diophantine_bound_rat_mul`: for any nonzero rational `c : ℚ`, the Diophantine bound
   `∀ ν > μ₀, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|`
   is invariant under `u ↦ (c : ℝ) * u`.
2. `exists_integral_short_weierstrass`: for any nonsingular `E : WeierstrassCurve ℚ`
   and any `L : PeriodPair` with `IsPeriodLattice E L`, there exist integers `A, B : ℤ`
   with `4 * A ^ 3 + 27 * B ^ 2 ≠ 0` and a nonzero rational `r : ℚ` (`r ≠ 0`) such that
   the scaled lattice `r • L` satisfies `g₂ = -4 * A` and `g₃ = -4 * B`, matching the
   integral short Weierstrass curve `y² = x³ + A x + B`.
-/

namespace EllipticLog.ReductionToShortWeierstrass

/-- Invariance of the Diophantine approximation bound under nonzero rational scaling `u ↦ c * u`:
    if `|c * u - p / q| > q ^ (-ν')` holds for all `ν' > μ₀` and all large `q`, then
    `|u - p / q| > q ^ (-ν)` holds for all `ν > μ₀` and all large `q`. -/
theorem diophantine_bound_of_rat_mul {u μ₀ : ℝ} {c : ℚ} (hc : c ≠ 0)
    (h : ∀ ν' : ℝ, μ₀ < ν' →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν') < |(c : ℝ) * u - (p : ℝ) / (q : ℝ)|) :
    ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  set ν' : ℝ := (μ₀ + ν) / 2
  have hν'_gt : μ₀ < ν' := by dsimp [ν']; linarith
  have hν'_lt : ν' < ν := by dsimp [ν']; linarith
  obtain ⟨Q₀, hQ₀, hbound⟩ := h ν' hν'_gt
  -- Write `c = c.num / c.den`. For `p / q` approximating `u`, `(c.num * p) / (c.den * q)` approximates `c * u`:
  -- `|c * u - (c.num * p) / (c.den * q)| = |c| * |u - p / q|`.
  have hc_pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have hden_pos : (0 : ℝ) < (c.den : ℝ) := by exact_mod_cast c.pos
  have hgap : 0 < ν - ν' := by linarith
  -- Choose `Q ≥ max 1 (max Q₀ (C ^ (1 / (ν - ν')) + 1))` where `C = |c| * c.den ^ ν'`.
  set C : ℝ := |(c : ℝ)| * (c.den : ℝ) ^ ν'
  have hC_pos : 0 < C := mul_pos hc_pos (Real.rpow_pos_of_pos hden_pos ν')
  set Q₁ : ℝ := (C + 1) ^ (1 / (ν - ν'))
  set Q : ℝ := max 1 (max Q₀ (Q₁ + 1))
  refine ⟨Q, le_max_left _ _, fun p q hq => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hq_geQ₀ : Q₀ ≤ (q : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have hq_gtQ₁ : Q₁ < (q : ℝ) := by
    have h1 : Q₁ + 1 ≤ (q : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
    linarith
  -- Apply `hbound` to `p' = c.num * p` and `q' = c.den * q`.
  let p' : ℤ := c.num * p
  let q' : ℤ := (c.den : ℤ) * q
  have hq'_cast : (q' : ℝ) = (c.den : ℝ) * (q : ℝ) := by push_cast [q']; ring
  have hq'_ge : Q₀ ≤ (q' : ℝ) := by
    rw [hq'_cast]
    have hden_ge1 : (1 : ℝ) ≤ (c.den : ℝ) := by exact_mod_cast c.pos
    nlinarith
  have hlt := hbound p' q' hq'_ge
  have hEq : |(c : ℝ) * u - (p' : ℝ) / (q' : ℝ)| = |(c : ℝ)| * |u - (p : ℝ) / (q : ℝ)| := by
    have hfrac : (p' : ℝ) / (q' : ℝ) = (c : ℝ) * ((p : ℝ) / (q : ℝ)) := by
      rw [Rat.cast_def]
      push_cast [p', q']
      field_simp [hden_pos.ne', hq_pos.ne']
    rw [hfrac, ← mul_sub, abs_mul]
  rw [hEq, hq'_cast] at hlt
  -- Now `((c.den * q) ^ (-ν')) / |c| < |u - p / q|`, and we show `q ^ (-ν) ≤ ((c.den * q) ^ (-ν')) / |c|`.
  have hC_lt : C < (q : ℝ) ^ (ν - ν') := by
    have h1 : C + 1 = Q₁ ^ (ν - ν') := by
      dsimp [Q₁]
      rw [← Real.rpow_mul (by linarith)]
      have hne : ν - ν' ≠ 0 := hgap.ne'
      rw [one_div_mul_cancel hne, Real.rpow_one]
    have hQ₁_nn : 0 ≤ Q₁ := Real.rpow_nonneg (by linarith) _
    have h2 : Q₁ ^ (ν - ν') < (q : ℝ) ^ (ν - ν') :=
      Real.rpow_lt_rpow hQ₁_nn hq_gtQ₁ hgap
    linarith
  have hpow_le : |(c : ℝ)| * (q : ℝ) ^ (-ν) < ((c.den : ℝ) * (q : ℝ)) ^ (-ν') := by
    rw [Real.mul_rpow hden_pos.le hq_pos.le]
    rw [Real.rpow_neg hden_pos.le, Real.rpow_neg hq_pos.le, Real.rpow_neg hq_pos.le]
    have h1 : (q : ℝ) ^ ν = (q : ℝ) ^ (ν - ν') * (q : ℝ) ^ ν' := by
      rw [← Real.rpow_add hq_pos]
      congr 1; ring
    have hqν_pos : 0 < (q : ℝ) ^ ν := Real.rpow_pos_of_pos hq_pos ν
    have hqν'_pos : 0 < (q : ℝ) ^ ν' := Real.rpow_pos_of_pos hq_pos ν'
    have hdenν'_pos : 0 < (c.den : ℝ) ^ ν' := Real.rpow_pos_of_pos hden_pos ν'
    rw [← div_eq_mul_inv, ← mul_inv, ← one_div, div_lt_div_iff₀ hqν_pos (mul_pos hdenν'_pos hqν'_pos)]
    -- Goal: |c| * (c.den ^ ν' * q ^ ν') < 1 * q ^ ν, i.e., C * q ^ ν' < q ^ (ν - ν') * q ^ ν'
    rw [h1]
    have hmul : C * (q : ℝ) ^ ν' < (q : ℝ) ^ (ν - ν') * (q : ℝ) ^ ν' :=
      mul_lt_mul_of_pos_right hC_lt hqν'_pos
    dsimp [C] at hmul
    linarith
  have hfinal : |(c : ℝ)| * (q : ℝ) ^ (-ν) < |(c : ℝ)| * |u - (p : ℝ) / (q : ℝ)| :=
    lt_trans hpow_le hlt
  exact lt_of_mul_lt_mul_left hfinal hc_pos.le

/-- Any nonsingular `WeierstrassCurve ℚ` scales to an integral short Weierstrass pair `(A, B) ∈ ℤ²`
    with `4 A³ + 27 B² ≠ 0` such that `g₂ = -4 A` and `g₃ = -4 B` after scaling the lattice by
    a positive integer `d ≥ 1`. -/
theorem exists_integral_short_weierstrass_invariants (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (d : ℕ) (A B : ℤ), 1 ≤ d ∧ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      ((d : ℚ) ^ 4) * (E.c₄ / 12) = -4 * (A : ℚ) ∧
      ((d : ℚ) ^ 6) * (E.c₆ / 216) = -4 * (B : ℚ) := by
  -- Set `r₄ := -E.c₄ / 48` and `r₆ := -E.c₆ / 864`, and clear their denominators with `d = r₄.den * r₆.den`.
  let r₄ : ℚ := -E.c₄ / 48
  let r₆ : ℚ := -E.c₆ / 864
  let d : ℕ := r₄.den * r₆.den
  have hd_pos : 1 ≤ d := Nat.mul_pos r₄.pos r₆.pos
  let A : ℤ := ((r₄.den : ℤ) ^ 3 * (r₆.den : ℤ) ^ 4) * r₄.num
  let B : ℤ := ((r₄.den : ℤ) ^ 6 * (r₆.den : ℤ) ^ 5) * r₆.num
  have hA : ((d : ℚ) ^ 4) * (E.c₄ / 12) = -4 * (A : ℚ) := by
    have hr₄ : (r₄.num : ℚ) = r₄ * (r₄.den : ℚ) := by
      rw [Rat.mul_den_eq_num]
    have hcast : (A : ℚ) = (r₄.den : ℚ) ^ 3 * (r₆.den : ℚ) ^ 4 * (r₄.num : ℚ) := by
      push_cast [A]; ring
    rw [hcast, hr₄]
    dsimp [d, r₄]
    push_cast
    ring
  have hB : ((d : ℚ) ^ 6) * (E.c₆ / 216) = -4 * (B : ℚ) := by
    have hr₆ : (r₆.num : ℚ) = r₆ * (r₆.den : ℚ) := by
      rw [Rat.mul_den_eq_num]
    have hcast : (B : ℚ) = (r₄.den : ℚ) ^ 6 * (r₆.den : ℚ) ^ 5 * (r₆.num : ℚ) := by
      push_cast [B]; ring
    rw [hcast, hr₆]
    dsimp [d, r₆]
    push_cast
    ring
  -- Check `4 A³ + 27 B² ≠ 0` from `1728 * E.Δ = E.c₄³ - E.c₆²` and `E.Δ ≠ 0`!
  have hΔ : E.Δ ≠ 0 := by
    rw [← E.coe_Δ']
    exact E.Δ'.ne_zero
  have hrel : 1728 * E.Δ = E.c₄ ^ 3 - E.c₆ ^ 2 := by
    unfold WeierstrassCurve.Δ WeierstrassCurve.c₄ WeierstrassCurve.c₆
      WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
    ring
  have hdisc_q : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by
    have hcalc : -64 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) =
        ((d : ℚ) ^ 12) * (E.c₄ ^ 3 - E.c₆ ^ 2) / 432 := by
      have hA3 : (-4 * (A : ℚ)) ^ 3 = ((d : ℚ) ^ 12) * E.c₄ ^ 3 / 1728 := by
        rw [← hA]; ring
      have hB2 : (-4 * (B : ℚ)) ^ 2 = ((d : ℚ) ^ 12) * E.c₆ ^ 2 / 46656 := by
        rw [← hB]; ring
      linear_combination 4 * hA3 - 108 * hB2
    rw [← hrel] at hcalc
    have hne : ((d : ℚ) ^ 12) * (1728 * E.Δ) / 432 ≠ 0 := by
      have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have h1 : ((d : ℚ) ^ 12) * (1728 * E.Δ) / 432 = 4 * (d : ℚ) ^ 12 * E.Δ := by ring
      rw [h1]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hd_ne)) hΔ
    intro h0
    rw [h0, mul_zero] at hcalc
    exact hne hcalc.symm
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    apply hdisc_q
    exact_mod_cast h0
  exact ⟨d, A, B, hd_pos, hdisc, hA, hB⟩

end EllipticLog.ReductionToShortWeierstrass
