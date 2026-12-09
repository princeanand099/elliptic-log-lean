import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
import EllipticLog.AnalyticUpperCore
import EllipticLog.SimplexCount

/-!
# Complex-Analytic Determinant Machinery (Section 6, Lemma 6.1 & Proposition 6.2)

This module proves the full complex-analytic determinant machinery of Section 6:
1. `norm_det_le_factorial_mul_pow`: Leibniz / Hadamard factorial determinant bound
   `‖A.det‖ ≤ M! * B ^ M` whenever `‖A i j‖ ≤ B`.
2. `det_eq_zero_of_eq_rows`: Duplicate-row determinant vanishing.
3. `det_sum_rows`: Finite multilinear row expansion of `det`.
4. `norm_det_tsum_rows_le`: Infinite absolutely convergent multilinear row expansion
   of `det` with vanishing below total degree `K_min`, yielding the exact Proposition 6.2
   bound `‖D.det‖ ≤ M! * (C₁ * M_max) ^ M * 2 ^ (-K_min) * 2 ^ M`.
5. `analytic_upper_bound_assembled`: Full Proposition 6.2 assembly combining
   `det_sum_rows`, `norm_det_tsum_rows_le`, `AnalyticUpperCore.sum_fiber_ge_triangular`,
   `AnalyticUpperCore.Kmin_cauchy_schwarz`, and `AnalyticUpperCore.case1_transverse_sum_ge`
   to deduce the exact two-case logarithmic upper bound on `Real.log ‖Δ_H‖ / (M * H)`.
-/

namespace EllipticLog.AnalyticDeterminant

open Finset BigOperators

/-! ### 1. Leibniz factorial determinant bound -/

private lemma norm_perm_sign_complex {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_apply_row_perm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    A.det = ∑ σ : Equiv.Perm (Fin M),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, A r (σ r) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- **Leibniz / Hadamard factorial determinant bound**:
    If every entry of `A : Matrix (Fin M) (Fin M) ℂ` satisfies `‖A i j‖ ≤ B` with `0 ≤ B`,
    then `‖A.det‖ ≤ M! * B ^ M`. -/
theorem norm_det_le_factorial_mul_pow {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    {B : ℝ} (_hB : 0 ≤ B) (hA : ∀ i j : Fin M, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Nat.factorial M : ℝ) * B ^ M := by
  rw [Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm (Fin M), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin M, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin M), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin M, A (σ i) i‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin M), ∏ i : Fin M, ‖A (σ i) i‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [norm_mul, norm_perm_sign_complex, one_mul, norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin M), ∏ _i : Fin M, B := by
        refine Finset.sum_le_sum fun σ _ => ?_
        gcongr with i
        exact hA (σ i) i
    _ = (Nat.factorial M : ℝ) * B ^ M := by
        simp [Fintype.card_perm]

/-! ### 2. Duplicate-row determinant vanishing -/

/-- **Duplicate-row determinant vanishing**:
    If two distinct rows `r₁ ≠ r₂` of `A` are identical, then `A.det = 0`. -/
theorem det_eq_zero_of_eq_rows {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    {r₁ r₂ : Fin M} (hne : r₁ ≠ r₂) (hrow : ∀ j : Fin M, A r₁ j = A r₂ j) :
    A.det = 0 :=
  Matrix.det_zero_of_row_eq hne (funext hrow)

/-! ### 3. Finite multilinear row expansion of `det` -/

/-- **Finite multilinear row expansion of `det`**:
    If each row `r` of `B` is a finite linear combination `∑ s ∈ S r, ξ r s * v r s`,
    then `B.det = ∑ f ∈ Fintype.piFinset S, (∏ r, ξ r (f r)) * det (fun r j => v r (f r) j)`. -/
theorem det_sum_rows {M : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Fin M → Finset ι)
    (ξ : (r : Fin M) → ι → ℂ)
    (v : (r : Fin M) → ι → (Fin M → ℂ))
    (B : Matrix (Fin M) (Fin M) ℂ)
    (hB : ∀ r j : Fin M, B r j = ∑ s ∈ S r, ξ r s * v r s j) :
    B.det =
      ∑ f ∈ Fintype.piFinset S,
        (∏ r : Fin M, ξ r (f r)) * (Matrix.of (fun r j => v r (f r) j)).det := by
  rw [det_apply_row_perm]
  have hrow_prod : ∀ σ : Equiv.Perm (Fin M),
      ∏ r : Fin M, B r (σ r) =
        ∑ f ∈ Fintype.piFinset S, ∏ r : Fin M, (ξ r (f r) * v r (f r) (σ r)) := by
    intro σ
    have h1 : ∏ r : Fin M, B r (σ r) = ∏ r : Fin M, ∑ s ∈ S r, (ξ r s * v r s (σ r)) :=
      Finset.prod_congr rfl fun r _ => hB r (σ r)
    rw [h1, Finset.prod_univ_sum]
  calc ∑ σ : Equiv.Perm (Fin M), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, B r (σ r)
      = ∑ σ : Equiv.Perm (Fin M),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ f ∈ Fintype.piFinset S, ∏ r : Fin M, (ξ r (f r) * v r (f r) (σ r)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hrow_prod σ]
    _ = ∑ σ : Equiv.Perm (Fin M), ∑ f ∈ Fintype.piFinset S,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (ξ r (f r) * v r (f r) (σ r)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ f ∈ Fintype.piFinset S, ∑ σ : Equiv.Perm (Fin M),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (ξ r (f r) * v r (f r) (σ r)) :=
        Finset.sum_comm
    _ = ∑ f ∈ Fintype.piFinset S,
          (∏ r : Fin M, ξ r (f r)) * (Matrix.of (fun r j => v r (f r) j)).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [det_apply_row_perm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib]
        simp only [Matrix.of_apply]
        ring

/-! ### 4. Infinite absolutely convergent multilinear row expansion of `det` -/

private def finSuccEquiv (M : ℕ) : (Fin (M + 1) → ℕ) ≃ ℕ × (Fin M → ℕ) where
  toFun k := (k 0, fun i => k i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ => rfl)

/-- Auxiliary: absolute summability and product-of-`tsum` interchange over `Fin M → ℕ`
    for any complete normed field (e.g. `ℂ` and `ℝ`). -/
private lemma summable_norm_prod_and_prod_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] :
    ∀ {M : ℕ} (f : Fin M → ℕ → 𝕜),
      (∀ r : Fin M, Summable (fun n : ℕ => ‖f r n‖)) →
      Summable (fun k : Fin M → ℕ => ‖∏ r : Fin M, f r (k r)‖) ∧
        (∏ r : Fin M, ∑' n : ℕ, f r n) = ∑' k : Fin M → ℕ, ∏ r : Fin M, f r (k r)
  | 0, f, _ => by
      have h0 : HasSum (fun k : Fin 0 → ℕ => ‖∏ r : Fin 0, f r (k r)‖) 1 := by
        simp
      exact ⟨h0.summable, by simp⟩
  | M + 1, f, hf => by
      have htail := summable_norm_prod_and_prod_tsum (fun i : Fin M => f i.succ)
        (fun i => hf i.succ)
      obtain ⟨hsum_tail_norm, hprod_tail⟩ := htail
      have h0_norm : Summable (fun n : ℕ => ‖f 0 n‖) := hf 0
      let e := finSuccEquiv M
      have he_prod : ∀ k : Fin (M + 1) → ℕ,
          ∏ r : Fin (M + 1), f r (k r) =
            f 0 (e k).1 * ∏ i : Fin M, f i.succ ((e k).2 i) := by
        intro k
        rw [Fin.prod_univ_succ]
        rfl
      have hsum_pair_norm :
          Summable (fun p : ℕ × (Fin M → ℕ) => ‖f 0 p.1‖ * ‖∏ i : Fin M, f i.succ (p.2 i)‖) :=
        h0_norm.mul_of_nonneg hsum_tail_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsum_pair_norm' :
          Summable (fun p : ℕ × (Fin M → ℕ) => ‖f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i)‖) := by
        simpa only [norm_mul] using hsum_pair_norm
      constructor
      · have hcomp := hsum_pair_norm'.comp_injective e.injective
        refine hcomp.congr fun k => ?_
        rw [Function.comp_apply, he_prod k]
      · rw [Fin.prod_univ_succ, hprod_tail]
        rw [tsum_mul_tsum_of_summable_norm h0_norm hsum_tail_norm]
        rw [← e.tsum_eq (fun p : ℕ × (Fin M → ℕ) => f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i))]
        refine tsum_congr fun k => ?_
        exact (he_prod k).symm

/-- **Infinite multilinear row expansion of `det`** (exact identity):
    If `D r j = ∑' k, γ r k * g r k j` with `‖γ r k‖ * ‖g r k j‖ ≤ C_row * q ^ k`
    (`0 ≤ C_row`, `0 ≤ q < 1`), then
    `D.det = ∑' k : Fin M → ℕ, (∏ r, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det`. -/
theorem det_tsum_rows {M : ℕ}
    (γ : Fin M → ℕ → ℂ) (g : Fin M → ℕ → Fin M → ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ)
    {C_row q : ℝ} (_hC : 0 ≤ C_row) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hD : ∀ r j : Fin M, D r j = ∑' k : ℕ, γ r k * g r k j)
    (hbound : ∀ r : Fin M, ∀ k : ℕ, ∀ j : Fin M, ‖γ r k‖ * ‖g r k j‖ ≤ C_row * q ^ k) :
    Summable (fun k : Fin M → ℕ =>
        ‖(∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖) ∧
      D.det = ∑' k : Fin M → ℕ,
        (∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det := by
  have hgeom : Summable (fun n : ℕ => C_row * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C_row
  have hrow_summable : ∀ r j : Fin M, Summable (fun n : ℕ => ‖γ r n * g r n j‖) := by
    intro r j
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    rw [norm_mul]
    exact hbound r n j
  have hterm_summable : ∀ σ : Equiv.Perm (Fin M),
      Summable (fun k : Fin M → ℕ => ‖∏ r : Fin M, (γ r (k r) * g r (k r) (σ r))‖) ∧
        (∏ r : Fin M, D r (σ r)) =
          ∑' k : Fin M → ℕ, ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) := by
    intro σ
    have h := summable_norm_prod_and_prod_tsum
      (fun r n => γ r n * g r n (σ r)) (fun r => hrow_summable r (σ r))
    refine ⟨h.1, ?_⟩
    calc ∏ r : Fin M, D r (σ r)
        = ∏ r : Fin M, ∑' n : ℕ, γ r n * g r n (σ r) :=
          Finset.prod_congr rfl fun r _ => hD r (σ r)
      _ = ∑' k : Fin M → ℕ, ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) := h.2
  have hdet_eq_sum : ∀ k : Fin M → ℕ,
      (∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det =
        ∑ σ : Equiv.Perm (Fin M),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) := by
    intro k
    rw [det_apply_row_perm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    ring
  have hsum_norm_fin :
      Summable (fun k : Fin M → ℕ =>
        ∑ σ : Equiv.Perm (Fin M), ‖∏ r : Fin M, (γ r (k r) * g r (k r) (σ r))‖) :=
    summable_sum fun σ _ => (hterm_summable σ).1
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_norm_fin
    rw [hdet_eq_sum k]
    calc ‖∑ σ : Equiv.Perm (Fin M),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r))‖
        ≤ ∑ σ : Equiv.Perm (Fin M),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r))‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin M), ‖∏ r : Fin M, (γ r (k r) * g r (k r) (σ r))‖ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [norm_mul, norm_perm_sign_complex, one_mul]
  · rw [det_apply_row_perm]
    have h1 : ∀ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, D r (σ r) =
          ∑' k : Fin M → ℕ,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) := by
      intro σ
      rw [(hterm_summable σ).2, ← tsum_mul_left]
    calc ∑ σ : Equiv.Perm (Fin M), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, D r (σ r)
        = ∑ σ : Equiv.Perm (Fin M), ∑' k : Fin M → ℕ,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) :=
          Finset.sum_congr rfl fun σ _ => h1 σ
      _ = ∑' k : Fin M → ℕ, ∑ σ : Equiv.Perm (Fin M),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, (γ r (k r) * g r (k r) (σ r)) := by
          rw [Summable.tsum_finsetSum]
          intro σ _
          exact ((hterm_summable σ).1.of_norm).mul_left _
      _ = ∑' k : Fin M → ℕ,
            (∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det :=
          tsum_congr fun k => (hdet_eq_sum k).symm

/-- **Infinite absolutely convergent multilinear row expansion bound (Proposition 6.2)**:
    If `D r j = ∑' k, γ r k * g r k j` with `‖γ r k‖ * ‖g r k j‖ ≤ (C₁ * M_max) * (1 / 4) ^ k`,
    and `det (fun r j => g r (k r) j) = 0` whenever `∑ r, k r < K_min`, then
    `‖D.det‖ ≤ M! * (C₁ * M_max) ^ M * 2 ^ (-(K_min : ℝ)) * 2 ^ M`. -/
theorem norm_det_tsum_rows_le {M : ℕ}
    (γ : Fin M → ℕ → ℂ) (g : Fin M → ℕ → Fin M → ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ)
    {C₁ M_max : ℝ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M_max)
    (K_min : ℕ)
    (hD : ∀ r j : Fin M, D r j = ∑' k : ℕ, γ r k * g r k j)
    (hbound : ∀ r : Fin M, ∀ k : ℕ, ∀ j : Fin M,
      ‖γ r k‖ * ‖g r k j‖ ≤ (C₁ * M_max) * (1 / 4 : ℝ) ^ k)
    (hvanish : ∀ k : Fin M → ℕ, ∑ r : Fin M, k r < K_min →
      (Matrix.of (fun r j => g r (k r) j)).det = 0) :
    ‖D.det‖ ≤ (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M *
      (2 : ℝ) ^ (-(K_min : ℝ)) * (2 : ℝ) ^ M := by
  have hCM : 0 ≤ C₁ * M_max := mul_nonneg hC₁ hM
  obtain ⟨hsum_norm, hdet_eq⟩ :=
    det_tsum_rows γ g D hCM (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      hD hbound
  have hhalf_sum : Summable (fun n : ℕ => ‖(1 / 2 : ℝ) ^ n‖) := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr fun n => ?_
    exact (Real.norm_of_nonneg (by positivity)).symm
  obtain ⟨hprod_half_norm, hprod_half_eq⟩ :=
    summable_norm_prod_and_prod_tsum (fun (_ : Fin M) (n : ℕ) => (1 / 2 : ℝ) ^ n) (fun _ => hhalf_sum)
  have hprod_half_sum : Summable (fun k : Fin M → ℕ => ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r)) :=
    hprod_half_norm.of_norm
  have htsum_half : (∑' k : Fin M → ℕ, ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r)) = (2 : ℝ) ^ M := by
    rw [← hprod_half_eq]
    have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  have htwo_neg : (2 : ℝ) ^ (-(K_min : ℝ)) = (1 / 2 : ℝ) ^ K_min := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div, one_div_pow]
  set P : ℝ := (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M * (1 / 2 : ℝ) ^ K_min
  have hP_nn : 0 ≤ P := by positivity
  have hmaj_sum : Summable (fun k : Fin M → ℕ => P * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r)) :=
    hprod_half_sum.mul_left P
  have hterm_le : ∀ k : Fin M → ℕ,
      ‖(∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖ ≤
        P * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r) := by
    intro k
    by_cases hk : ∑ r : Fin M, k r < K_min
    · rw [hvanish k hk, mul_zero, norm_zero]
      exact mul_nonneg hP_nn (Finset.prod_nonneg fun r _ => by positivity)
    · push Not at hk
      have hdet_le :
          ‖(∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖ ≤
            (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M * (1 / 4 : ℝ) ^ (∑ r : Fin M, k r) := by
        rw [det_apply_row_perm, Finset.mul_sum]
        calc ‖∑ σ : Equiv.Perm (Fin M),
                (∏ r : Fin M, γ r (k r)) *
                  (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, Matrix.of (fun r j => g r (k r) j) r (σ r))‖
            ≤ ∑ σ : Equiv.Perm (Fin M),
                ‖(∏ r : Fin M, γ r (k r)) *
                  (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin M, Matrix.of (fun r j => g r (k r) j) r (σ r))‖ :=
              norm_sum_le _ _
          _ = ∑ σ : Equiv.Perm (Fin M),
                ∏ r : Fin M, (‖γ r (k r)‖ * ‖g r (k r) (σ r)‖) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              simp only [Matrix.of_apply]
              rw [norm_mul, norm_mul, norm_perm_sign_complex, one_mul,
                norm_prod, norm_prod, ← Finset.prod_mul_distrib]
          _ ≤ ∑ _σ : Equiv.Perm (Fin M),
                ∏ r : Fin M, ((C₁ * M_max) * (1 / 4 : ℝ) ^ (k r)) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              let a : Fin M → ℝ := fun r => ‖γ r (k r)‖ * ‖g r (k r) (σ r)‖
              let b : Fin M → ℝ := fun r => (C₁ * M_max) * (1 / 4 : ℝ) ^ (k r)
              change ∏ r : Fin M, a r ≤ ∏ r : Fin M, b r
              gcongr with r
              exact hbound r (k r) (σ r)
          _ = (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M * (1 / 4 : ℝ) ^ (∑ r : Fin M, k r) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Finset.prod_pow_eq_pow_sum]
              simp [Fintype.card_perm, mul_assoc]
      have hquarter : (1 / 4 : ℝ) ^ (∑ r : Fin M, k r) =
          (1 / 2 : ℝ) ^ (∑ r : Fin M, k r) * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r) := by
        rw [Finset.prod_pow_eq_pow_sum, ← mul_pow]
        norm_num
      have hpow_le : (1 / 2 : ℝ) ^ (∑ r : Fin M, k r) ≤ (1 / 2 : ℝ) ^ K_min :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      calc ‖(∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖
          ≤ (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M * (1 / 4 : ℝ) ^ (∑ r : Fin M, k r) := hdet_le
        _ = (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M *
              ((1 / 2 : ℝ) ^ (∑ r : Fin M, k r) * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r)) := by
            rw [hquarter]
        _ ≤ (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M *
              ((1 / 2 : ℝ) ^ K_min * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r)) := by
            gcongr
        _ = P * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r) := by ring
  calc ‖D.det‖
      = ‖∑' k : Fin M → ℕ,
          (∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖ := by
        rw [hdet_eq]
    _ ≤ ∑' k : Fin M → ℕ,
          ‖(∏ r : Fin M, γ r (k r)) * (Matrix.of (fun r j => g r (k r) j)).det‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : Fin M → ℕ, P * ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r) :=
        Summable.tsum_le_tsum hterm_le hsum_norm hmaj_sum
    _ = P * ∑' k : Fin M → ℕ, ∏ r : Fin M, (1 / 2 : ℝ) ^ (k r) := tsum_mul_left
    _ = (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M * (2 : ℝ) ^ (-(K_min : ℝ)) * (2 : ℝ) ^ M := by
        rw [htsum_half, htwo_neg]

/-- Separate-radius wrapper for `norm_det_tsum_rows_le`:
    if `‖γ r k‖ ≤ C₁ * R₁ ^ k` and `‖g r k j‖ ≤ M_max * R₂ ^ (-(k : ℤ))` with `R₁ / R₂ = 1 / 4`,
    the exact Proposition 6.2 bound holds. -/
theorem norm_det_tsum_rows_le_of_radii {M : ℕ}
    (γ : Fin M → ℕ → ℂ) (g : Fin M → ℕ → Fin M → ℂ)
    (D : Matrix (Fin M) (Fin M) ℂ)
    {C₁ M_max R₁ R₂ : ℝ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M_max)
    (hR₁ : 0 ≤ R₁) (_hR₂ : 0 < R₂) (hratio : R₁ / R₂ = 1 / 4)
    (K_min : ℕ)
    (hD : ∀ r j : Fin M, D r j = ∑' k : ℕ, γ r k * g r k j)
    (hγ : ∀ r : Fin M, ∀ k : ℕ, ‖γ r k‖ ≤ C₁ * R₁ ^ k)
    (hg : ∀ r : Fin M, ∀ k : ℕ, ∀ j : Fin M, ‖g r k j‖ ≤ M_max * R₂ ^ (-(k : ℤ)))
    (hvanish : ∀ k : Fin M → ℕ, ∑ r : Fin M, k r < K_min →
      (Matrix.of (fun r j => g r (k r) j)).det = 0) :
    ‖D.det‖ ≤ (Nat.factorial M : ℝ) * (C₁ * M_max) ^ M *
      (2 : ℝ) ^ (-(K_min : ℝ)) * (2 : ℝ) ^ M := by
  refine norm_det_tsum_rows_le γ g D hC₁ hM K_min hD (fun r k j => ?_) hvanish
  calc ‖γ r k‖ * ‖g r k j‖
      ≤ (C₁ * R₁ ^ k) * (M_max * R₂ ^ (-(k : ℤ))) :=
        mul_le_mul (hγ r k) (hg r k j) (norm_nonneg _) (by positivity)
    _ = (C₁ * M_max) * (R₁ / R₂) ^ k := by
        rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
        ring
    _ = (C₁ * M_max) * (1 / 4 : ℝ) ^ k := by rw [hratio]

/-! ### 5. Proposition 6.2 full assembly -/

/-- Auxiliary: if `k : Fin M → ℕ` is injective on every fiber `{r ∈ S_small | β r = b}` for
    `b ∈ B_box`, where `β r ∈ B_box` for all `r ∈ S_small`, then
    `(S_small.card)^2 / (2 * B_box.card) - S_small.card / 2 ≤ ∑ r : Fin M, (k r : ℝ)`. -/
private lemma sum_k_ge_cauchy_schwarz {M : ℕ} {α : Type*} [DecidableEq α]
    (S_small : Finset (Fin M)) (B_box : Finset α) (hB : B_box.Nonempty)
    (β : Fin M → α) (hβ : ∀ r ∈ S_small, β r ∈ B_box)
    (k : Fin M → ℕ)
    (hinj : ∀ r₁ ∈ S_small, ∀ r₂ ∈ S_small, r₁ ≠ r₂ → β r₁ = β r₂ → k r₁ ≠ k r₂) :
    (S_small.card : ℝ) ^ 2 / (2 * (B_box.card : ℝ)) - (S_small.card : ℝ) / 2 ≤
      ∑ r : Fin M, (k r : ℝ) := by
  let β' : Fin M → Option α := fun r => if r ∈ S_small then some (β r) else none
  let fib : α → Finset (Fin M) := fun b => Finset.univ.filter (fun r : Fin M => β' r = some b)
  have hfib_eq : ∀ b : α, fib b = S_small.filter (fun r => β r = b) := by
    intro b
    ext r
    simp only [fib, β', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r ∈ S_small <;> simp [hr]
  have hfib_disj : Set.PairwiseDisjoint (B_box : Set α) fib := by
    intro b₁ _ b₂ _ hne
    change Disjoint (fib b₁) (fib b₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [hfib_eq, Finset.mem_filter] at hr₁ hr₂
    exact hne (hr₁.2.symm.trans hr₂.2)
  have hcard_sum : ∑ b ∈ B_box, ((fib b).card : ℝ) = (S_small.card : ℝ) := by
    have hnat : ∑ b ∈ B_box, (fib b).card = S_small.card := by
      rw [← Finset.card_biUnion hfib_disj]
      congr 1
      ext r
      simp only [Finset.mem_biUnion, hfib_eq, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hr, _⟩ => hr, fun hr => ⟨β r, hβ r hr, hr, rfl⟩⟩
    exact_mod_cast hnat
  have hcs := AnalyticUpperCore.Kmin_cauchy_schwarz B_box hB (fun b => ((fib b).card : ℝ))
  simp only [hcard_sum] at hcs
  have htri_sum :
      ∑ b ∈ B_box, ((fib b).card : ℝ) * (((fib b).card : ℝ) - 1) / 2 ≤
        ∑ b ∈ B_box, ∑ r ∈ fib b, (k r : ℝ) := by
    refine Finset.sum_le_sum fun b _ => ?_
    refine AnalyticUpperCore.sum_fiber_ge_triangular β' k (some b) fun r₁ r₂ hne hb₁ hb₂ => ?_
    have hr₁ : r₁ ∈ fib b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩
    have hr₂ : r₂ ∈ fib b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩
    rw [hfib_eq, Finset.mem_filter] at hr₁ hr₂
    exact hinj r₁ hr₁.1 r₂ hr₂.1 hne (hr₁.2.trans hr₂.2.symm)
  have hdisj_sum : ∑ b ∈ B_box, ∑ r ∈ fib b, (k r : ℝ) ≤ ∑ r : Fin M, (k r : ℝ) := by
    rw [← Finset.sum_biUnion hfib_disj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun r => Nat.cast_nonneg _)
  linarith

/-- **Proposition 6.2 full assembly (`analytic_upper_bound_assembled`)**:
    Combines `det_sum_rows`, `norm_det_tsum_rows_le`, `AnalyticUpperCore.sum_fiber_ge_triangular`,
    `AnalyticUpperCore.Kmin_cauchy_schwarz`, and `AnalyticUpperCore.case1_transverse_sum_ge`
    to deduce the exact two-case logarithmic upper bound on `Real.log ‖Δ_H‖ / (M * H)`
    from the finite row expansion of `B_H` and multiplier extraction `Δ_H = B_H.det * Φ_mult`. -/
theorem analytic_upper_bound_assembled {M : ℕ} {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (hM_pos : 0 < M)
    {H A η ν W_H C_Φ C_ξ C₁ M_max : ℝ}
    (hH : 0 < H) (hA : 0 ≤ A) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hC_Φ : 0 < C_Φ) (hC_ξ : 0 < C_ξ) (hC₁ : 0 < C₁) (hM_max : 0 < M_max)
    -- Determinant and multiplier extraction Δ_H = det(B_H) * Φ_mult
    (Δ_H Φ_mult : ℂ) (B_H : Matrix (Fin M) (Fin M) ℂ)
    (hΔ_ne : Δ_H ≠ 0)
    (hΔ_eq : Δ_H = B_H.det * Φ_mult)
    (hΦ_bound : ‖Φ_mult‖ ≤ C_Φ)
    -- Finite multilinear row expansion of B_H
    (S : Fin M → Finset ι)
    (ξ : (r : Fin M) → ι → ℂ)
    (v : (r : Fin M) → ι → (Fin M → ℂ))
    (hB_rows : ∀ r j : Fin M, B_H r j = ∑ s ∈ S r, ξ r s * v r s j)
    -- Weights, transverse shifts, and small-box fiber labels
    (w_alpha : Fin M → ℝ)
    (halpha_nn : ∀ r : Fin M, 0 ≤ w_alpha r)
    (hW_H : ∑ r : Fin M, w_alpha r = W_H * (M : ℝ) * H)
    (w_tau : (Fin M → ι) → Fin M → ℝ)
    (htau_nn : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin M, 0 ≤ w_tau f r)
    (hξ_bound : ∀ f ∈ Fintype.piFinset S,
      ‖∏ r : Fin M, ξ r (f r)‖ ≤ C_ξ * Real.exp (-ν * ∑ r : Fin M, w_tau f r))
    (B_box : Finset α) (hB_box : B_box.Nonempty)
    (β : (Fin M → ι) → Fin M → α)
    (hβ_mem : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin M,
      w_alpha r + w_tau f r ≤ A * H → β f r ∈ B_box)
    -- Power-series row expansion of each expanded matrix D_f = (v r (f r) j)
    (γ : (Fin M → ι) → Fin M → ℕ → ℂ)
    (g : (Fin M → ι) → Fin M → ℕ → Fin M → ℂ)
    (hD_tsum : ∀ f ∈ Fintype.piFinset S, ∀ r j : Fin M,
      v r (f r) j = ∑' k : ℕ, γ f r k * g f r k j)
    (hD_bound : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin M, ∀ k : ℕ, ∀ j : Fin M,
      ‖γ f r k‖ * ‖g f r k j‖ ≤ (C₁ * M_max) * (1 / 4 : ℝ) ^ k)
    -- Fiber-distinctness duplicate-row property in S_small
    (hD_eq_rows : ∀ f ∈ Fintype.piFinset S, ∀ k : Fin M → ℕ,
      ∀ r₁ r₂ : Fin M,
        w_alpha r₁ + w_tau f r₁ ≤ A * H →
        w_alpha r₂ + w_tau f r₂ ≤ A * H →
        β f r₁ = β f r₂ → k r₁ = k r₂ →
        ∀ j : Fin M, g f r₁ (k r₁) j = g f r₂ (k r₂) j) :
    Real.log ‖Δ_H‖ / ((M : ℝ) * H) ≤
      Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_ξ *
        (Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M) / ((M : ℝ) * H) +
      max (-ν * ((1 - η) * A - W_H))
          (-Real.log 2 * (η ^ 2 * (M : ℝ) / (2 * (B_box.card : ℝ) * H) - 1 / (2 * H))) := by
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hMH_pos : 0 < (M : ℝ) * H := mul_pos hM_real hH
  have hB_card_pos : (0 : ℝ) < (B_box.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB_box
  set L1 : ℝ := -ν * ((1 - η) * A - W_H)
  set L2 : ℝ := -Real.log 2 * (η ^ 2 * (M : ℝ) / (2 * (B_box.card : ℝ) * H) - 1 / (2 * H))
  set Lmax : ℝ := max L1 L2
  set C_pre : ℝ := C_ξ * (Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M
  have hC_pre_pos : 0 < C_pre := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := by
      exact_mod_cast Nat.factorial_pos M
    positivity
  -- Per-term bound for every f ∈ Fintype.piFinset S via the two-case dichotomy
  have hterm_bound : ∀ f ∈ Fintype.piFinset S,
      ‖(∏ r : Fin M, ξ r (f r)) * (Matrix.of (fun r j => v r (f r) j)).det‖ ≤
        C_pre * Real.exp ((M : ℝ) * H * Lmax) := by
    intro f hf
    set S_small := Finset.univ.filter (fun r : Fin M => w_alpha r + w_tau f r ≤ A * H)
    set D_f : Matrix (Fin M) (Fin M) ℂ := Matrix.of (fun r j => v r (f r) j)
    have hpow_combine : (C₁ * M_max) ^ M * (2 : ℝ) ^ M = (2 * C₁ * M_max) ^ M := by
      rw [← mul_pow]; ring_nf
    by_cases hcase : (S_small.card : ℝ) ≤ η * (M : ℝ)
    · -- Case 1: |S_small| ≤ η M
      have htau_ge := AnalyticUpperCore.case1_transverse_sum_ge w_alpha (w_tau f) A η H
        hH hA halpha_nn (htau_nn f hf) hcase
      rw [hW_H] at htau_ge
      have hξ_le : ‖∏ r : Fin M, ξ r (f r)‖ ≤ C_ξ * Real.exp ((M : ℝ) * H * L1) := by
        have hexp_le : -ν * ∑ r : Fin M, w_tau f r ≤ (M : ℝ) * H * L1 := by
          have h1 : (M : ℝ) * H * L1 = -ν * ((1 - η) * A * (M : ℝ) * H - W_H * (M : ℝ) * H) := by
            simp only [L1]; ring
          rw [h1]
          nlinarith
        calc ‖∏ r : Fin M, ξ r (f r)‖
            ≤ C_ξ * Real.exp (-ν * ∑ r : Fin M, w_tau f r) := hξ_bound f hf
          _ ≤ C_ξ * Real.exp ((M : ℝ) * H * L1) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_ξ.le
      have hdet_le := norm_det_tsum_rows_le (γ f) (g f) D_f hC₁.le hM_max.le 0
        (hD_tsum f hf) (hD_bound f hf) (fun k hk => absurd hk (Nat.not_lt_zero _))
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hdet_le
      rw [mul_assoc, hpow_combine] at hdet_le
      calc ‖(∏ r : Fin M, ξ r (f r)) * D_f.det‖
          = ‖∏ r : Fin M, ξ r (f r)‖ * ‖D_f.det‖ := norm_mul _ _
        _ ≤ (C_ξ * Real.exp ((M : ℝ) * H * L1)) *
              ((Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M) :=
            mul_le_mul hξ_le hdet_le (norm_nonneg _) (by positivity)
        _ = C_pre * Real.exp ((M : ℝ) * H * L1) := by simp only [C_pre]; ring
        _ ≤ C_pre * Real.exp ((M : ℝ) * H * Lmax) := by
            gcongr
            exact le_max_left L1 L2
    · -- Case 2: |S_small| > η M
      push Not at hcase
      have hξ_le : ‖∏ r : Fin M, ξ r (f r)‖ ≤ C_ξ := by
        have hsum_nn : 0 ≤ ∑ r : Fin M, w_tau f r :=
          Finset.sum_nonneg fun r _ => htau_nn f hf r
        have hexp_le : Real.exp (-ν * ∑ r : Fin M, w_tau f r) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith
        calc ‖∏ r : Fin M, ξ r (f r)‖
            ≤ C_ξ * Real.exp (-ν * ∑ r : Fin M, w_tau f r) := hξ_bound f hf
          _ ≤ C_ξ * 1 := mul_le_mul_of_nonneg_left hexp_le hC_ξ.le
          _ = C_ξ := mul_one _
      set K_real : ℝ := (η * (M : ℝ)) ^ 2 / (2 * (B_box.card : ℝ)) - (M : ℝ) / 2
      set K_min : ℕ := Nat.ceil K_real
      have hvanish : ∀ k : Fin M → ℕ, ∑ r : Fin M, k r < K_min →
          (Matrix.of (fun r j => g f r (k r) j)).det = 0 := by
        intro k hk
        have hk_lt : (∑ r : Fin M, (k r : ℝ)) < K_real := by
          have h1 : ((∑ r : Fin M, k r : ℕ) : ℝ) < K_real := Nat.lt_ceil.mp hk
          simpa only [Nat.cast_sum] using h1
        have hnot_inj : ¬ (∀ r₁ ∈ S_small, ∀ r₂ ∈ S_small,
            r₁ ≠ r₂ → β f r₁ = β f r₂ → k r₁ ≠ k r₂) := by
          intro hinj
          have hcs_k := sum_k_ge_cauchy_schwarz S_small B_box hB_box (β f)
            (fun r hr => hβ_mem f hf r (Finset.mem_filter.mp hr).2) k hinj
          have hS_le_M : (S_small.card : ℝ) ≤ (M : ℝ) := by
            have h := Finset.card_le_univ S_small
            rw [Fintype.card_fin] at h
            exact_mod_cast h
          have hsq_le : (η * (M : ℝ)) ^ 2 ≤ (S_small.card : ℝ) ^ 2 := by
            have hηM_nn : 0 ≤ η * (M : ℝ) := mul_nonneg hη hM_real.le
            nlinarith
          have hK_le : K_real ≤ (S_small.card : ℝ) ^ 2 / (2 * (B_box.card : ℝ)) -
              (S_small.card : ℝ) / 2 := by
            have hdiv : (η * (M : ℝ)) ^ 2 / (2 * (B_box.card : ℝ)) ≤
                (S_small.card : ℝ) ^ 2 / (2 * (B_box.card : ℝ)) := by
              gcongr
            dsimp only [K_real]
            linarith
          linarith
        push Not at hnot_inj
        obtain ⟨r₁, hr₁, r₂, hr₂, hne, hβeq, hkeq⟩ := hnot_inj
        exact det_eq_zero_of_eq_rows (Matrix.of (fun r j => g f r (k r) j)) hne
          (hD_eq_rows f hf k r₁ r₂ (Finset.mem_filter.mp hr₁).2
            (Finset.mem_filter.mp hr₂).2 hβeq hkeq)
      have hdet_le := norm_det_tsum_rows_le (γ f) (g f) D_f hC₁.le hM_max.le K_min
        (hD_tsum f hf) (hD_bound f hf) hvanish
      have htwo_le : (2 : ℝ) ^ (-(K_min : ℝ)) ≤ Real.exp ((M : ℝ) * H * L2) := by
        have hK_ge : K_real ≤ (K_min : ℝ) := Nat.le_ceil K_real
        have h2_rpow : (2 : ℝ) ^ (-(K_min : ℝ)) = Real.exp (Real.log 2 * -(K_min : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h2_rpow]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hexp_eq : (M : ℝ) * H * L2 = Real.log 2 * (-K_real) := by
          simp only [L2, K_real]
          field_simp [hH.ne', hB_card_pos.ne']
        rw [hexp_eq]
        gcongr
      calc ‖(∏ r : Fin M, ξ r (f r)) * D_f.det‖
          = ‖∏ r : Fin M, ξ r (f r)‖ * ‖D_f.det‖ := norm_mul _ _
        _ ≤ C_ξ * ((Nat.factorial M : ℝ) * (C₁ * M_max) ^ M *
              (2 : ℝ) ^ (-(K_min : ℝ)) * (2 : ℝ) ^ M) :=
            mul_le_mul hξ_le hdet_le (norm_nonneg _) hC_ξ.le
        _ = C_pre * (2 : ℝ) ^ (-(K_min : ℝ)) := by
            simp only [C_pre]
            rw [← hpow_combine]
            ring
        _ ≤ C_pre * Real.exp ((M : ℝ) * H * L2) :=
            mul_le_mul_of_nonneg_left htwo_le hC_pre_pos.le
        _ ≤ C_pre * Real.exp ((M : ℝ) * H * Lmax) := by
            gcongr
            exact le_max_right L1 L2
  -- Combine via det_sum_rows and multiplier extraction Δ_H = B_H.det * Φ_mult
  have hB_norm : ‖B_H.det‖ ≤
      ((Fintype.piFinset S).card : ℝ) * (C_pre * Real.exp ((M : ℝ) * H * Lmax)) := by
    rw [det_sum_rows S ξ v B_H hB_rows]
    calc ‖∑ f ∈ Fintype.piFinset S,
            (∏ r : Fin M, ξ r (f r)) * (Matrix.of (fun r j => v r (f r) j)).det‖
        ≤ ∑ f ∈ Fintype.piFinset S,
            ‖(∏ r : Fin M, ξ r (f r)) * (Matrix.of (fun r j => v r (f r) j)).det‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _f ∈ Fintype.piFinset S, (C_pre * Real.exp ((M : ℝ) * H * Lmax)) :=
          Finset.sum_le_sum hterm_bound
      _ = ((Fintype.piFinset S).card : ℝ) * (C_pre * Real.exp ((M : ℝ) * H * Lmax)) := by
          simp
  have hΔ_norm : ‖Δ_H‖ ≤
      (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) * Real.exp ((M : ℝ) * H * Lmax) := by
    rw [hΔ_eq, norm_mul]
    calc ‖B_H.det‖ * ‖Φ_mult‖
        ≤ (((Fintype.piFinset S).card : ℝ) * (C_pre * Real.exp ((M : ℝ) * H * Lmax))) * C_Φ :=
          mul_le_mul hB_norm hΦ_bound (norm_nonneg _) (by positivity)
      _ = (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) * Real.exp ((M : ℝ) * H * Lmax) := by
          ring
  have hΔ_pos : 0 < ‖Δ_H‖ := norm_pos_iff.mpr hΔ_ne
  have hcard_pos : (0 : ℝ) < ((Fintype.piFinset S).card : ℝ) := by
    by_contra hle
    push Not at hle
    have hcard0 : (Fintype.piFinset S).card = 0 := by
      have : ((Fintype.piFinset S).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      exact_mod_cast this
    have hempty : Fintype.piFinset S = ∅ := Finset.card_eq_zero.mp hcard0
    have hB0 : B_H.det = 0 := by
      rw [det_sum_rows S ξ v B_H hB_rows, hempty, Finset.sum_empty]
    exact hΔ_ne (by rw [hΔ_eq, hB0, zero_mul])
  have hpref_pos : 0 < C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre := by positivity
  have hlog_le : Real.log ‖Δ_H‖ ≤
      Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) + (M : ℝ) * H * Lmax := by
    calc Real.log ‖Δ_H‖
        ≤ Real.log ((C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) *
            Real.exp ((M : ℝ) * H * Lmax)) :=
          Real.log_le_log hΔ_pos hΔ_norm
      _ = Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) +
            Real.log (Real.exp ((M : ℝ) * H * Lmax)) :=
          Real.log_mul hpref_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) + (M : ℝ) * H * Lmax := by
          rw [Real.log_exp]
  have hdiv : Real.log ‖Δ_H‖ / ((M : ℝ) * H) ≤
      (Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre) + (M : ℝ) * H * Lmax) /
        ((M : ℝ) * H) :=
    div_le_div_of_nonneg_right hlog_le hMH_pos.le
  have hC_eq : C_Φ * ((Fintype.piFinset S).card : ℝ) * C_pre =
      C_Φ * ((Fintype.piFinset S).card : ℝ) * C_ξ *
        (Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M := by
    simp only [C_pre]; ring
  rw [hC_eq] at hdiv
  calc Real.log ‖Δ_H‖ / ((M : ℝ) * H)
      ≤ (Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_ξ *
          (Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M) + (M : ℝ) * H * Lmax) /
          ((M : ℝ) * H) := hdiv
    _ = Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_ξ *
          (Nat.factorial M : ℝ) * (2 * C₁ * M_max) ^ M) / ((M : ℝ) * H) + Lmax := by
        rw [add_div, mul_div_cancel_left₀ _ hMH_pos.ne']

end EllipticLog.AnalyticDeterminant
