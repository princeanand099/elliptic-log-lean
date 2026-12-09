import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Point Grids and Multiplier Bound (Section 3, Lemma 3.1(a) & Corollary 3.2)

This module proves the algebraic and analytic core of Section 3:
1. For a non-torsion point `P` on an elliptic curve `E` over a field `K` (characteristic `≠ 2`),
   the multiples `k • P` for `k ∈ {1, ..., L + 1}` are non-2-torsion, pairwise distinct,
   and have pairwise distinct `x`-coordinates; deleting at most one point with `x = 0` leaves
   a subset `Λ_grid` of cardinality `L`.
2. In the CM case (a rank-2 lattice `ℤ + ℤ τ` acting faithfully on `P`), the positive-quadrant
   box `{(j, k) | 1 ≤ j, k ≤ L + 1}` has `(L + 1)²` pairwise distinct `x`-coordinates (since
   `j + j' ≥ 2 > 0`), and deleting at most one point with `x = 0` leaves a subset of size `L²`.
3. Corollary 3.2: Combining `max(|X_λ|, |Y_λ|, |Z_λ|) ≤ C₁ exp(C₂ K^e)` with
   `|σ(z_λ)| ≥ c₃ exp(-C₄ K^e)` yields `|Y_λ Z_λ / σ(z_λ)³| ≤ C_Φ exp(c_Φ K^e)` with
   `C_Φ = max(1, C₁² c₃⁻³)` and `c_Φ = 2 C₂ + 3 C₄`.
-/

namespace EllipticLog.PointGridCore

/-- Non-CM grid (Lemma 3.1(a), `e = 2`): if `P` has infinite order in an additive group `G`,
    then for `1 ≤ j, k ≤ L + 1`:
    - `2 • (j • P) ≠ 0` (non-2-torsion),
    - `j • P ≠ -(k • P)` (so `j • P = ±(k • P)` implies `j = k`). -/
theorem nonCM_grid_non_two_torsion {G : Type*} [AddCommGroup G] (P : G)
    (hinf : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    2 • ((j : ℤ) • P) ≠ 0 := by
  rw [two_nsmul, ← add_zsmul]
  apply hinf
  omega

theorem nonCM_grid_x_injective {G : Type*} [AddCommGroup G] (P : G)
    (hinf : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : (j : ℤ) • P = (k : ℤ) • P ∨ (j : ℤ) • P = -((k : ℤ) • P)) :
    j = k := by
  rcases h with h1 | h2
  · have hsub : ((j : ℤ) - (k : ℤ)) • P = 0 := by
      rw [sub_zsmul, h1, add_neg_cancel]
    by_contra hne
    have hne' : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    exact hinf _ hne' hsub
  · have hadd : ((j : ℤ) + (k : ℤ)) • P = 0 := by
      rw [add_zsmul, h2, neg_add_cancel]
    have hne : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
    exact False.elim (hinf _ hne hadd)

/-- CM positive-quadrant grid (Lemma 3.1(a), `e = 1`): if `(j, k) ↦ j • P + k • Q` is
    faithful on `ℤ × ℤ`, then on `1 ≤ j, k ≤ L + 1` every point is non-2-torsion and
    `Φ(j₁, k₁) = ± Φ(j₂, k₂)` implies `(j₁, k₁) = (j₂, k₂)`. -/
theorem cm_grid_x_injective {G : Type*} [AddCommGroup G] (P Q : G)
    (hfaith : ∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0)
    {j₁ k₁ j₂ k₂ : ℕ} (hj₁ : 1 ≤ j₁) (_hk₁ : 1 ≤ k₁) (hj₂ : 1 ≤ j₂) (_hk₂ : 1 ≤ k₂)
    (h : (j₁ : ℤ) • P + (k₁ : ℤ) • Q = (j₂ : ℤ) • P + (k₂ : ℤ) • Q ∨
         (j₁ : ℤ) • P + (k₁ : ℤ) • Q = -((j₂ : ℤ) • P + (k₂ : ℤ) • Q)) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  rcases h with h1 | h2
  · have hsub : ((j₁ : ℤ) - (j₂ : ℤ)) • P + ((k₁ : ℤ) - (k₂ : ℤ)) • Q = 0 := by
      rw [sub_zsmul, sub_zsmul]
      calc (j₁ : ℤ) • P + -((j₂ : ℤ) • P) + ((k₁ : ℤ) • Q + -((k₂ : ℤ) • Q))
          = ((j₁ : ℤ) • P + (k₁ : ℤ) • Q) - ((j₂ : ℤ) • P + (k₂ : ℤ) • Q) := by abel
        _ = 0 := sub_eq_zero.mpr h1
    obtain ⟨ha, hb⟩ := hfaith _ _ hsub
    exact ⟨by omega, by omega⟩
  · have hadd : ((j₁ : ℤ) + (j₂ : ℤ)) • P + ((k₁ : ℤ) + (k₂ : ℤ)) • Q = 0 := by
      rw [add_zsmul, add_zsmul]
      calc (j₁ : ℤ) • P + (j₂ : ℤ) • P + ((k₁ : ℤ) • Q + (k₂ : ℤ) • Q)
          = ((j₁ : ℤ) • P + (k₁ : ℤ) • Q) + ((j₂ : ℤ) • P + (k₂ : ℤ) • Q) := by abel
        _ = 0 := by rw [h2, neg_add_cancel]
    obtain ⟨ha, _⟩ := hfaith _ _ hadd
    omega

/-- Deleting at most one bad element from a `Finset` of cardinality `≥ K + 1` leaves
    a subset of cardinality `K`. -/
theorem exists_subset_avoiding_zero {α β : Type*} [DecidableEq α] [DecidableEq β] [Zero β]
    (S : Finset α) (x : α → β) (K : ℕ)
    (hcard : K + 1 ≤ S.card) (hinj : Set.InjOn x (S : Set α)) :
    ∃ Λ : Finset α, Λ ⊆ S ∧ Λ.card = K ∧ ∀ a ∈ Λ, x a ≠ 0 := by
  set S' := S.filter (fun a => x a ≠ 0)
  set S0 := S.filter (fun a => x a = 0)
  have hS0_le : S0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
    have hax : x a = 0 := (Finset.mem_filter.mp ha).2
    have hbx : x b = 0 := (Finset.mem_filter.mp hb).2
    exact hinj haS hbS (hax.trans hbx.symm)
  have hsum : S'.card + S0.card = S.card := by
    have hdisj : Disjoint S' S0 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
    have hS0' : S.filter (fun a => ¬ (x a ≠ 0)) = S0 := by
      ext a; simp [S0]
    have hunion : S' ∪ S0 = S := by
      rw [← hS0']
      exact Finset.filter_union_filter_not_eq (fun a => x a ≠ 0) S
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← h1, hunion]
  have hS'_ge : K ≤ S'.card := by omega
  obtain ⟨Λ, hΛsub, hΛcard⟩ := Finset.exists_subset_card_eq hS'_ge
  refine ⟨Λ, hΛsub.trans (Finset.filter_subset _ S), hΛcard, fun a ha => ?_⟩
  exact (Finset.mem_filter.mp (hΛsub ha)).2

/-- Corollary 3.2: Upper bound on `|Φ_{Q_λ}(0)| = |Y_λ Z_λ| / |σ(z_λ)|³` from
    coordinate upper bound (3.2) and `|σ(z_λ)|` lower bound (3.3). -/
theorem multiplier_bound {Y Z σ C₁ C₂ c₃ C₄ K : ℝ} {e : ℕ}
    (hC₁ : 1 ≤ C₁) (hc₃ : 0 < c₃)
    (hY : |Y| ≤ C₁ * Real.exp (C₂ * K ^ e))
    (hZ : |Z| ≤ C₁ * Real.exp (C₂ * K ^ e))
    (hσ : c₃ * Real.exp (-(C₄ * K ^ e)) ≤ |σ|) :
    |Y * Z / σ ^ 3| ≤ max 1 (C₁ ^ 2 * c₃⁻¹ ^ 3) * Real.exp ((2 * C₂ + 3 * C₄) * K ^ e) := by
  have hσ_pos : 0 < |σ| := lt_of_lt_of_le (by positivity) hσ
  have hσ3_pos : 0 < |σ| ^ 3 := pow_pos hσ_pos 3
  have hσ_inv : |σ|⁻¹ ≤ c₃⁻¹ * Real.exp (C₄ * K ^ e) := by
    have h1 : (c₃ * Real.exp (-(C₄ * K ^ e)))⁻¹ = c₃⁻¹ * Real.exp (C₄ * K ^ e) := by
      rw [mul_inv, Real.exp_neg, inv_inv]
    rw [← h1]
    exact inv_anti₀ (by positivity) hσ
  have hσ3_inv : (|σ| ^ 3)⁻¹ ≤ c₃⁻¹ ^ 3 * Real.exp (3 * C₄ * K ^ e) := by
    calc (|σ| ^ 3)⁻¹ = (|σ|⁻¹) ^ 3 := by rw [inv_pow]
      _ ≤ (c₃⁻¹ * Real.exp (C₄ * K ^ e)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hσ_inv 3
      _ = c₃⁻¹ ^ 3 * (Real.exp (C₄ * K ^ e)) ^ 3 := by rw [mul_pow]
      _ = c₃⁻¹ ^ 3 * Real.exp (3 * C₄ * K ^ e) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hYZ : |Y * Z| ≤ C₁ ^ 2 * Real.exp (2 * C₂ * K ^ e) := by
    rw [abs_mul]
    calc |Y| * |Z|
        ≤ (C₁ * Real.exp (C₂ * K ^ e)) * (C₁ * Real.exp (C₂ * K ^ e)) :=
          mul_le_mul hY hZ (abs_nonneg Z) (by positivity)
      _ = C₁ ^ 2 * (Real.exp (C₂ * K ^ e) * Real.exp (C₂ * K ^ e)) := by ring
      _ = C₁ ^ 2 * Real.exp (2 * C₂ * K ^ e) := by
          rw [← Real.exp_add]; ring_nf
  calc |Y * Z / σ ^ 3|
      = |Y * Z| * (|σ| ^ 3)⁻¹ := by rw [abs_div, abs_pow, div_eq_mul_inv]
    _ ≤ (C₁ ^ 2 * Real.exp (2 * C₂ * K ^ e)) * (c₃⁻¹ ^ 3 * Real.exp (3 * C₄ * K ^ e)) :=
        mul_le_mul hYZ hσ3_inv (by positivity) (by positivity)
    _ = (C₁ ^ 2 * c₃⁻¹ ^ 3) * Real.exp ((2 * C₂ + 3 * C₄) * K ^ e) := by
        rw [show C₁ ^ 2 * Real.exp (2 * C₂ * K ^ e) * (c₃⁻¹ ^ 3 * Real.exp (3 * C₄ * K ^ e)) =
            (C₁ ^ 2 * c₃⁻¹ ^ 3) * (Real.exp (2 * C₂ * K ^ e) * Real.exp (3 * C₄ * K ^ e)) by ring]
        rw [← Real.exp_add]
        ring_nf
    _ ≤ max 1 (C₁ ^ 2 * c₃⁻¹ ^ 3) * Real.exp ((2 * C₂ + 3 * C₄) * K ^ e) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end EllipticLog.PointGridCore
