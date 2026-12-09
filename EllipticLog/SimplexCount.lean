import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Weighted Simplex Bounds and Unitriangular Filtration Preservation (Section 5.1–5.2)

This module formalizes the exact algebraic/order bounds of Section 5.1–5.2:
1. Degree clearing bound: for any `b ∈ {0, 1}` and `a₀ ∈ ℕ`, if `w₀ * (2 * a₀ + 3 * b) + s ≤ H`
   with `w₀ > 0` and `s ≥ 0`, then `a₀ + b ≤ ⌊H / (2 * w₀)⌋₊`.
2. Truncation weight inequality (Proposition 5.1): if `v₀ * (N_i + 1) > w_i / θ` for all `i`,
   then any term `(t, α)` with `α ≤ β` (componentwise) and `t ≥ k + ∑ (β_i - α_i) (N_i + 1)`
   satisfies `v₀ * t + θ⁻¹ * (w · α) ≥ v₀ * k + θ⁻¹ * (w · β)`, with strict inequality
   whenever `α ≠ β`.
3. Exact ratio of leading simplex constants (Lemma 5.2):
   `(K * θ^m / ((m + 1)! * v₀ * ∏ w_i)) / (A^m / (m! * ∏ w_i)) = K / ((m + 1) * v₀) * (θ / A)^m`.
-/

namespace EllipticLog.SimplexCount

/-- Section 5.1 clearing bound: every basis monomial `x^{a₀} y^b X^a ∈ S_W(H)` (`b ∈ {0, 1}`)
    satisfies `a₀ + b ≤ ⌊H / (2 * w₀)⌋₊`, so `d_H - a₀ - b ≥ 0`. -/
theorem deg_clearing_le_dH {a₀ b : ℕ} {w₀ s H : ℝ}
    (hb : b = 0 ∨ b = 1) (hw₀ : 0 < w₀) (hs : 0 ≤ s)
    (hH : w₀ * ((2 * a₀ + 3 * b : ℕ) : ℝ) + s ≤ H) :
    a₀ + b ≤ Nat.floor (H / (2 * w₀)) := by
  have h1 : (a₀ + b : ℝ) ≤ H / (2 * w₀) := by
    rw [le_div_iff₀ (by positivity)]
    rcases hb with rfl | rfl
    · simp only [Nat.cast_zero, add_zero, mul_zero, Nat.cast_mul, Nat.cast_ofNat] at hH ⊢
      linarith
    · simp only [Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hH ⊢
      linarith
  have h2 : ((a₀ + b : ℕ) : ℝ) ≤ H / (2 * w₀) := by
    push_cast; exact h1
  exact Nat.le_floor h2

/-- Proposition 5.1 unitriangularity inequality (weak): the substitution `u_i ↦ u_i + τ_i(z)`
    never decreases `V`-weight `v₀ * t + θ⁻¹ * (w · α)`. -/
theorem truncation_preserves_V_weight {m : ℕ}
    (v₀ θ : ℝ) (_hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (k t : ℕ) (α β : Fin m → ℕ)
    (hαβ : ∀ i : Fin m, α i ≤ β i)
    (ht : k + ∑ i : Fin m, (β i - α i) * (N i + 1) ≤ t)
    (hv₀ : 0 < v₀) :
    v₀ * (k : ℝ) + θ⁻¹ * (∑ i : Fin m, w i * (β i : ℝ)) ≤
      v₀ * (t : ℝ) + θ⁻¹ * (∑ i : Fin m, w i * (α i : ℝ)) := by
  have ht_real : (k : ℝ) + ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast ht
  have hdiff : ∑ i : Fin m, w i * (β i : ℝ) - ∑ i : Fin m, w i * (α i : ℝ) =
      ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (hαβ i)]
    ring
  have hsum_le : θ⁻¹ * ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) ≤
      v₀ * ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : w i / θ ≤ v₀ * ((N i + 1 : ℕ) : ℝ) := (hN i).le
    have hnn : (0 : ℝ) ≤ ((β i - α i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hi hnn
    calc θ⁻¹ * (w i * ((β i - α i : ℕ) : ℝ))
        = ((β i - α i : ℕ) : ℝ) * (w i / θ) := by ring
      _ ≤ ((β i - α i : ℕ) : ℝ) * (v₀ * ((N i + 1 : ℕ) : ℝ)) := hmul
      _ = v₀ * (((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ)) := by ring
  have hvt : v₀ * (k : ℝ) + v₀ * ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) ≤
      v₀ * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_real hv₀.le
    linarith
  have hdiff' : θ⁻¹ * (∑ i : Fin m, w i * (β i : ℝ)) - θ⁻¹ * (∑ i : Fin m, w i * (α i : ℝ)) = θ⁻¹ * ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) := by rw [← mul_sub, hdiff]
  linarith

/-- Proposition 5.1 unitriangularity inequality (strict): if `α ≠ β`, the `V`-weight
    strictly increases. -/
theorem truncation_strictly_increases_V_weight {m : ℕ}
    (v₀ θ : ℝ) (_hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (k t : ℕ) (α β : Fin m → ℕ)
    (hαβ : ∀ i : Fin m, α i ≤ β i)
    (hne : α ≠ β)
    (ht : k + ∑ i : Fin m, (β i - α i) * (N i + 1) ≤ t)
    (hv₀ : 0 < v₀) :
    v₀ * (k : ℝ) + θ⁻¹ * (∑ i : Fin m, w i * (β i : ℝ)) <
      v₀ * (t : ℝ) + θ⁻¹ * (∑ i : Fin m, w i * (α i : ℝ)) := by
  have hex : ∃ i₀ : Fin m, α i₀ < β i₀ := by
    by_contra h
    push Not at h
    apply hne
    ext i
    exact le_antisymm (hαβ i) (h i)
  obtain ⟨i₀, hi₀⟩ := hex
  have ht_real : (k : ℝ) + ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast ht
  have hdiff : ∑ i : Fin m, w i * (β i : ℝ) - ∑ i : Fin m, w i * (α i : ℝ) =
      ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (hαβ i)]
    ring
  have hsum_lt : θ⁻¹ * ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) <
      v₀ * ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hi : w i / θ ≤ v₀ * ((N i + 1 : ℕ) : ℝ) := (hN i).le
      have hnn : (0 : ℝ) ≤ ((β i - α i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hi hnn
      calc θ⁻¹ * (w i * ((β i - α i : ℕ) : ℝ))
          = ((β i - α i : ℕ) : ℝ) * (w i / θ) := by ring
        _ ≤ ((β i - α i : ℕ) : ℝ) * (v₀ * ((N i + 1 : ℕ) : ℝ)) := hmul
        _ = v₀ * (((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ)) := by ring
    · have hpos : (0 : ℝ) < ((β i₀ - α i₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hi₀
      have hmul := mul_lt_mul_of_pos_left (hN i₀) hpos
      calc θ⁻¹ * (w i₀ * ((β i₀ - α i₀ : ℕ) : ℝ))
          = ((β i₀ - α i₀ : ℕ) : ℝ) * (w i₀ / θ) := by ring
        _ < ((β i₀ - α i₀ : ℕ) : ℝ) * (v₀ * ((N i₀ + 1 : ℕ) : ℝ)) := hmul
        _ = v₀ * (((β i₀ - α i₀ : ℕ) : ℝ) * ((N i₀ + 1 : ℕ) : ℝ)) := by ring
  have hvt : v₀ * (k : ℝ) + v₀ * ∑ i : Fin m, ((β i - α i : ℕ) : ℝ) * ((N i + 1 : ℕ) : ℝ) ≤
      v₀ * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_real hv₀.le
    linarith
  have hdiff' : θ⁻¹ * (∑ i : Fin m, w i * (β i : ℝ)) - θ⁻¹ * (∑ i : Fin m, w i * (α i : ℝ)) = θ⁻¹ * ∑ i : Fin m, w i * ((β i - α i : ℕ) : ℝ) := by rw [← mul_sub, hdiff]
  linarith

/-- Exact algebraic ratio of leading simplex constants in Lemma 5.2 / Proposition 6.2 Case 2. -/
theorem simplex_leading_ratio (m : ℕ) (K θ A v₀ Wprod : ℝ)
    (hA : A ≠ 0) (hv₀ : v₀ ≠ 0) (hW : Wprod ≠ 0) :
    (K * θ ^ m / (((Nat.factorial (m + 1) : ℕ) : ℝ) * v₀ * Wprod)) /
      (A ^ m / (((Nat.factorial m : ℕ) : ℝ) * Wprod)) =
      K / (((m + 1 : ℕ) : ℝ) * v₀) * (θ / A) ^ m := by
  have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfact_ne : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfact, div_pow]
  field_simp [hA, hv₀, hW, hfact_ne, hm1_ne]

end EllipticLog.SimplexCount
