import EllipticLog.EllipticInterpolation
import EllipticLog.ConcreteColengthAndOffLine
import EllipticLog.ConcreteEvalAndRowExpansion
import EllipticLog.OriginPeriodEval
import EllipticLog.SectionSpaceEquiv
import EllipticLog.MatrixDetBoundsAssembly

/-!
# Separated-Weight Threshold Upgrade, Canonical Common-Multiple `R`, and Origin-Period Fixed-`g` Transfer

This module provides a threshold-upgraded closure layer on top of `EllipticInterpolation`,
`ConcreteEvalAndRowExpansion`, `OriginPeriodEval`, `SectionSpaceEquiv`, `MatrixDetBoundsAssembly`,
and `ConcreteColengthAndOffLine` without modifying any existing file:

1. **Section 1 — Separated-Weight Recursive Thresholds:**
   - `sepWeightThreshold`: recursive threshold `(i : Fin m) → (Fin i.val → ℕ) → ℕ` enforcing:
     * `SeparatedWeights (Fin.cons (w₀ : ℝ) wR) (Fin.cons (v₀ : ℝ) (fun j => wR j / θ)) C_star`
       for any explicit separation constant `C_star ≥ 1` (`separatedWeights_of_sepThresholds`),
     * `2 * (K : ℝ) * θ * wR ⟨0, hm_pos⟩ ≤ wR ⟨m - 1, ...⟩` whenever `2 ≤ m` (`hsep2_of_sepThresholds`),
     * `(w₀ : ℝ) ≤ wR ⟨0, hm_pos⟩` (`hw₀_le_of_sepWeightThreshold`).
   - `sepOracleThresholds` and `sepOriginThresholds`: combine `oracleThresholds` (resp.
     `originThresholds`), `nonzeroThreshold u`, and `sepWeightThreshold`.

2. **Section 2 — Exact Common-Multiple `R` Construction (`canonicalCommonMultipleR`):**
   - `canonicalCommonMultipleRNat w₀ w := 6 * w₀ * Finset.univ.lcm w`,
     `canonicalCommonMultipleR w₀ w := (canonicalCommonMultipleRNat w₀ w : ℝ)`.
   - Proves `0 < R`, `3 * (w₀ : ℝ) ≤ R`, `∀ i, (w i : ℝ) ≤ R`, `hk0_div`, and `hki_div`,
     discharging all `R`-divisibility hypotheses of
     `ConcreteColengthAndOffLine.prime_hcurve_horiz_of_local_curve_ineq`.

3. **Section 3 — Origin-Period Fixed-`g` Remainder Transfer:**
   - Expresses `F0Formal, F1Formal, F2Formal` at a constant non-2-torsion point `(x₀, y₀, 1)` as
     homogeneous degree-2 polynomials in `(F0_O, F1_O, F2_O A B)`.
   - Proves `surjective_originEvFormal_of_concreteEvFormal_const` (via `T2Matrix_psiSeries_bijective`
     and `coeff_C_mul_eq_sum_T2`) and `surjective_originEvFormal_of_fixed_g_jet_surjective`,
     the exact origin-period counterpart of
     `EllipticInterpolation.surjective_concreteEvFormal_of_fixed_g_jet_surjective`.

4. **Section 4 — Upgraded Oracles and Dichotomy Closure Theorems:**
   - `sepNonTorsionFormalOracle_of_surj`, `sepOriginContradictionData_of_surj`,
     `thm_cm_of_sep_interpolation`, and `thm_general_of_sep_interpolation`, supplying `hsep`,
     `hsep2`, `hw₀_le`, and `∃ i, p i ≠ 0` directly to both surjectivity branches.
-/

noncomputable section

open Finset BigOperators Matrix Complex Filter Topology
open scoped Classical
open EllipticLog
open EllipticLog.NormalBasis
open EllipticLog.InvariantFrame
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.FormalToUnifEquiv
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.EllipticCurveInequality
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
open EllipticLog.OriginPeriodEval
open EllipticLog.SectionSpaceEquiv
open EllipticLog.JetParameterBridge
open EllipticLog.EllipticInterpolation
open EllipticLog.ConcreteColengthAndOffLine

namespace EllipticLog.SeparatedThresholdUpgrade

/-! ## Section 1: Separated-Weight Recursive Thresholds -/

section SeparatedThresholds

/-- Recursive threshold function enforcing `(w₀ : ℝ) ≤ wR 0`,
`SeparatedWeights (Fin.cons (w₀ : ℝ) wR) (Fin.cons (v₀ : ℝ) (fun j => wR j / θ)) C_star`,
and (when `2 ≤ m`) `2 * (K : ℝ) * θ * wR 0 ≤ wR (m - 1)`. -/
def sepWeightThreshold (m K w₀ v₀ : ℕ) (θ C_star : ℝ)
    (i : Fin m) (prev : Fin i.val → ℕ) : ℕ :=
  let M_rat : ℝ := max ((v₀ : ℝ) / (w₀ : ℝ)) (1 / θ)
  let sepBound : ℕ :=
    Nat.ceil (C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
      ∏ j : Fin i.val, (max 1 (prev j : ℝ) / θ))
  let hsep2Bound : ℕ :=
    if h : 0 < i.val then
      Nat.ceil (2 * (K : ℝ) * θ * (prev ⟨0, h⟩ : ℝ))
    else 0
  max (max w₀ sepBound) hsep2Bound

lemma hw₀_le_of_sepWeightThreshold {m K w₀ v₀ : ℕ} {θ C_star : ℝ}
    (hm_pos : 0 < m) (w : Fin m → ℕ)
    (hsep : ∀ i : Fin m,
      sepWeightThreshold m K w₀ v₀ θ C_star i
        (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) :
    (w₀ : ℝ) ≤ (w ⟨0, hm_pos⟩ : ℝ) := by
  have h0 := hsep ⟨0, hm_pos⟩
  have hle : w₀ ≤ sepWeightThreshold m K w₀ v₀ θ C_star ⟨0, hm_pos⟩
      (fun j => w ⟨j.val, lt_trans j.isLt hm_pos⟩) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hlt : w₀ < w ⟨0, hm_pos⟩ := lt_of_le_of_lt hle h0
  exact_mod_cast hlt.le

/-- Whenever `2 ≤ m` and `w` strictly dominates `sepWeightThreshold`,
`2 * K * θ * w 0 ≤ w (m - 1)`. -/
theorem hsep2_of_sepThresholds {m K w₀ v₀ : ℕ} {θ C_star : ℝ}
    (hm2 : 2 ≤ m) (w : Fin m → ℕ)
    (hsep : ∀ i : Fin m,
      sepWeightThreshold m K w₀ v₀ θ C_star i
        (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) :
    2 * (K : ℝ) * θ * (w ⟨0, by omega⟩ : ℝ) ≤ (w ⟨m - 1, by omega⟩ : ℝ) := by
  let i_last : Fin m := ⟨m - 1, by omega⟩
  have hi_pos : 0 < i_last.val := by dsimp [i_last]; omega
  have hlast := hsep i_last
  have hle_max :
      Nat.ceil (2 * (K : ℝ) * θ * (w ⟨0, by omega⟩ : ℝ)) ≤
        sepWeightThreshold m K w₀ v₀ θ C_star i_last
          (fun j => w ⟨j.val, lt_trans j.isLt i_last.isLt⟩) := by
    unfold sepWeightThreshold
    dsimp only
    rw [dite_eq_left hi_pos]
    exact le_max_right _ _
  have hlt_nat : Nat.ceil (2 * (K : ℝ) * θ * (w ⟨0, by omega⟩ : ℝ)) < w i_last :=
    lt_of_le_of_lt hle_max hlast
  have hlt_real : (Nat.ceil (2 * (K : ℝ) * θ * (w ⟨0, by omega⟩ : ℝ)) : ℝ) < (w i_last : ℝ) := by
    exact_mod_cast hlt_nat
  exact le_trans (Nat.le_ceil _) hlt_real.le

/-- Any integer weight tuple `w : Fin m → ℕ` (`∀ i, 1 ≤ w i`) strictly dominating
`sepWeightThreshold m K w₀ v₀ θ C_star` satisfies `NormalBasis.SeparatedWeights` with constant
`C_star`. -/
theorem separatedWeights_of_sepThresholds {m K w₀ v₀ : ℕ} {θ C_star : ℝ}
    (hw₀ : 1 ≤ w₀) (hv₀ : 1 ≤ v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC_star : 1 ≤ C_star)
    (w : Fin m → ℕ) (hw1 : ∀ i : Fin m, 1 ≤ w i)
    (hsep : ∀ i : Fin m,
      sepWeightThreshold m K w₀ v₀ θ C_star i
        (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) :
    SeparatedWeights
      (Fin.cons (w₀ : ℝ) (fun j => (w j : ℝ)))
      (Fin.cons (v₀ : ℝ) (fun j => (w j : ℝ) / θ))
      C_star := by
  let w' : Fin (m + 1) → ℝ := Fin.cons (w₀ : ℝ) (fun j => (w j : ℝ))
  let v' : Fin (m + 1) → ℝ := Fin.cons (v₀ : ℝ) (fun j => (w j : ℝ) / θ)
  have hw'_ge1 : ∀ x : Fin (m + 1), 1 ≤ w' x := by
    refine Fin.cases ?_ (fun j => ?_)
    · simp only [w', Fin.cons_zero]; exact_mod_cast hw₀
    · simp only [w', Fin.cons_succ]; exact_mod_cast hw1 j
  have hw'_pos : ∀ x : Fin (m + 1), 0 < w' x :=
    fun x => lt_of_lt_of_le zero_lt_one (hw'_ge1 x)
  have hv'_ge1 : ∀ x : Fin (m + 1), 1 ≤ v' x := by
    refine Fin.cases ?_ (fun j => ?_)
    · simp only [v', Fin.cons_zero]; exact_mod_cast hv₀
    · simp only [v', Fin.cons_succ]
      rw [le_div_iff₀ hθ0, one_mul]
      have h1 : (1 : ℝ) ≤ (w j : ℝ) := by exact_mod_cast hw1 j
      linarith
  have hv'_pos : ∀ x : Fin (m + 1), 0 < v' x :=
    fun x => lt_of_lt_of_le zero_lt_one (hv'_ge1 x)
  let M_rat : ℝ := max ((v₀ : ℝ) / (w₀ : ℝ)) (1 / θ)
  have hM_ge1 : 1 ≤ M_rat := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hθ0, one_mul]
    exact hθ1.le
  have hv_le_Mw : ∀ x : Fin (m + 1), v' x ≤ M_rat * w' x := by
    refine Fin.cases ?_ (fun j => ?_)
    · simp only [v', w', Fin.cons_zero]
      have hw0_pos : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hw₀)
      calc (v₀ : ℝ) = ((v₀ : ℝ) / (w₀ : ℝ)) * (w₀ : ℝ) := (div_mul_cancel₀ _ hw0_pos.ne').symm
        _ ≤ M_rat * (w₀ : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0_pos.le
    · simp only [v', w', Fin.cons_succ]
      have hwj_nn : (0 : ℝ) ≤ (w j : ℝ) := Nat.cast_nonneg _
      calc (w j : ℝ) / θ = (1 / θ) * (w j : ℝ) := by ring
        _ ≤ M_rat * (w j : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hwj_nn
  intro A B hcard hne hmax_mem
  let k : Fin (m + 1) := (symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne)
  have hk_symm : k ∈ symmDiff A B := Finset.max'_mem _ _
  have hk_notB : k ∉ B := by
    rw [Finset.mem_symmDiff] at hk_symm
    rcases hk_symm with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
    · exact hnotB
    · exact absurd hmax_mem hnotA
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hBsub : B ⊆ A := by
      intro x hxB
      by_contra hxA
      have hx_symm : x ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)
      have hx_le : x ≤ k := Finset.le_max' _ _ hx_symm
      rw [hk0] at hx_le
      have hx0 : x = 0 := Fin.le_zero_iff.mp hx_le
      rw [hx0, ← hk0] at hxB
      exact hk_notB hxB
    have hEq : B = A := Finset.eq_of_subset_of_card_le hBsub hcard.le
    exact hne hEq.symm
  obtain ⟨i, hi_eq⟩ := Fin.exists_succ_eq_of_ne_zero hk_ne0
  have hk_eq : k = i.succ := hi_eq.symm
  have hprodA : ∏ a ∈ A, w' a = (∏ a ∈ A \ B, w' a) * (∏ x ∈ A ∩ B, w' x) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hprodB : ∏ b ∈ B, v' b = (∏ b ∈ B \ A, v' b) * (∏ x ∈ A ∩ B, v' x) := by
    rw [Finset.inter_comm A B, ← Finset.prod_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hAB_pos : 0 < ∏ x ∈ A ∩ B, w' x :=
    Finset.prod_pos fun x _ => hw'_pos x
  have hinter_le : ∏ x ∈ A ∩ B, v' x ≤ M_rat ^ (m + 1) * ∏ x ∈ A ∩ B, w' x := by
    calc ∏ x ∈ A ∩ B, v' x
        ≤ ∏ x ∈ A ∩ B, (M_rat * w' x) := by
          induction (A ∩ B) using Finset.cons_induction with
          | empty => simp
          | cons x s hx ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (hv_le_Mw x) ih (Finset.prod_nonneg fun y _ => (hv'_pos y).le)
              (mul_nonneg (le_trans zero_le_one hM_ge1) (hw'_pos x).le)
      _ = M_rat ^ (A ∩ B).card * ∏ x ∈ A ∩ B, w' x := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ M_rat ^ (m + 1) * ∏ x ∈ A ∩ B, w' x := by
          gcongr
          exact (Finset.card_le_univ _).trans (by simp)
  have hBA_sub : B \ A ⊆ Finset.univ.filter (fun x : Fin (m + 1) => x < i.succ) := by
    intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ b, ?_⟩
    rw [Finset.mem_sdiff] at hb
    have hb_symm : b ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr hb)
    have hb_le : b ≤ i.succ := by rw [← hk_eq]; exact Finset.le_max' _ _ hb_symm
    have hb_ne : b ≠ i.succ := by
      intro heq
      rw [heq, ← hk_eq] at hb
      exact hb.2 hmax_mem
    exact lt_of_le_of_ne hb_le hb_ne
  have hBA_prod_le :
      ∏ b ∈ B \ A, v' b ≤
        (v₀ : ℝ) * ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ) := by
    have hsub_le :
        ∏ b ∈ B \ A, v' b ≤
          ∏ x ∈ Finset.univ.filter (fun x : Fin (m + 1) => x < i.succ), v' x := by
      rw [← Finset.prod_sdiff hBA_sub]
      have h1 : (1 : ℝ) ≤ ∏ x ∈ (Finset.univ.filter (fun x : Fin (m + 1) => x < i.succ)) \ (B \ A), v' x := by
        calc (1 : ℝ) = ∏ x ∈ (Finset.univ.filter (fun x : Fin (m + 1) => x < i.succ)) \ (B \ A), (1 : ℝ) := by simp
          _ ≤ _ := by
            gcongr with x _
            exact hv'_ge1 x
      have hnn : 0 ≤ ∏ b ∈ B \ A, v' b := Finset.prod_nonneg fun b _ => (hv'_pos b).le
      nlinarith
    have hfilt_eq :
        (Finset.univ.filter (fun x : Fin (m + 1) => x < i.succ)) =
          insert (0 : Fin (m + 1))
            ((Finset.univ : Finset (Fin i.val)).image
              (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m).succ)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx0
          have hj_lt : j.val < i.val := by
            change j.val + 1 < i.val + 1 at hx
            omega
          exact ⟨⟨j.val, hj_lt⟩, rfl⟩
      · intro hx
        rcases hx with rfl | ⟨j, rfl⟩
        · exact Fin.succ_pos i
        · exact Fin.succ_lt_succ_iff.mpr (show (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m) < i from j.isLt)
    have h0_not :
        (0 : Fin (m + 1)) ∉
          (Finset.univ : Finset (Fin i.val)).image
            (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m).succ) := by
      simp
    have hinj :
        Function.Injective
          (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin m).succ) := by
      intro j₁ j₂ h
      have h1 : (⟨j₁.val, lt_trans j₁.isLt i.isLt⟩ : Fin m) = ⟨j₂.val, lt_trans j₂.isLt i.isLt⟩ :=
        Fin.succ_injective _ h
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    rw [hfilt_eq, Finset.prod_insert h0_not, Finset.prod_image (fun a _ b _ h => hinj h)] at hsub_le
    refine hsub_le.trans ?_
    simp only [v', Fin.cons_zero, Fin.cons_succ]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg v₀)
    gcongr with j _
    exact le_max_right _ _
  have hAB_ge : (w i : ℝ) ≤ ∏ a ∈ A \ B, w' a := by
    have hi_mem : i.succ ∈ A \ B := Finset.mem_sdiff.mpr ⟨hk_eq ▸ hmax_mem, hk_eq ▸ hk_notB⟩
    rw [← Finset.mul_prod_erase (A \ B) w' hi_mem]
    have hrest : (1 : ℝ) ≤ ∏ a ∈ (A \ B).erase i.succ, w' a := by
      calc (1 : ℝ) = ∏ a ∈ (A \ B).erase i.succ, (1 : ℝ) := by simp
        _ ≤ _ := by
          gcongr with a _
          exact hw'_ge1 a
    have hwi_eq : w' i.succ = (w i : ℝ) := by simp [w']
    rw [hwi_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) (w i)]
  have hthr_lt :
      C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
        ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ) <
      (w i : ℝ) := by
    have hsep_i := hsep i
    have hle_sep :
        Nat.ceil (C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
          ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ)) ≤
        sepWeightThreshold m K w₀ v₀ θ C_star i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hlt_nat :
        Nat.ceil (C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
          ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ)) < w i :=
      lt_of_le_of_lt hle_sep hsep_i
    have hlt_real :
        (Nat.ceil (C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
          ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ)) : ℝ) <
        (w i : ℝ) := by exact_mod_cast hlt_nat
    exact lt_of_le_of_lt (Nat.le_ceil _) hlt_real
  have hC_pos : 0 < C_star := lt_of_lt_of_le zero_lt_one hC_star
  have hBA_nn : 0 ≤ ∏ b ∈ B \ A, v' b := Finset.prod_nonneg fun b _ => (hv'_pos b).le
  change C_star * ∏ b ∈ B, v' b < ∏ a ∈ A, w' a
  rw [hprodA, hprodB]
  calc C_star * ((∏ b ∈ B \ A, v' b) * (∏ x ∈ A ∩ B, v' x))
      ≤ C_star * (((v₀ : ℝ) *
          ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ)) *
          (M_rat ^ (m + 1) * ∏ x ∈ A ∩ B, w' x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        exact mul_le_mul hBA_prod_le hinter_le
          (Finset.prod_nonneg fun x _ => (hv'_pos x).le)
          (mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun j _ => div_nonneg (le_trans zero_le_one (le_max_left _ _)) hθ0.le))
    _ = (C_star * M_rat ^ (m + 1) * (v₀ : ℝ) *
          ∏ j : Fin i.val, (max 1 ((w ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℕ) : ℝ) / θ)) *
          (∏ x ∈ A ∩ B, w' x) := by ring
    _ < (w i : ℝ) * (∏ x ∈ A ∩ B, w' x) :=
        mul_lt_mul_of_pos_right hthr_lt hAB_pos
    _ ≤ (∏ a ∈ A \ B, w' a) * (∏ x ∈ A ∩ B, w' x) :=
        mul_le_mul_of_nonneg_right hAB_ge hAB_pos.le

/-- Upgraded non-torsion recursive threshold dominating `oracleThresholds`, `nonzeroThreshold u`,
and `sepWeightThreshold` for an arbitrary parameter-dependent separation constant `C_star`. -/
def sepOracleThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (i : Fin P.m) (prev : Fin i.val → ℕ) : ℕ :=
  max (max (oracleThresholds pkg ν hν P i prev) (nonzeroThreshold u))
    (sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i prev)

/-- Upgraded origin-period recursive threshold dominating `originThresholds`, `nonzeroThreshold u`,
and `sepWeightThreshold` for an arbitrary parameter-dependent separation constant `C_star`. -/
def sepOriginThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (i : Fin P.m) (prev : Fin i.val → ℕ) : ℕ :=
  max (max (originThresholds pkg ν hν P i prev) (nonzeroThreshold u))
    (sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i prev)

lemma oracleThresholds_le_sepOracleThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    oracleThresholds pkg ν hν P i prev ≤ sepOracleThresholds pkg C_star ν hν P i prev :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma nonzeroThreshold_le_sepOracleThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    nonzeroThreshold u ≤ sepOracleThresholds pkg C_star ν hν P i prev :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma sepWeightThreshold_le_sepOracleThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i prev ≤
      sepOracleThresholds pkg C_star ν hν P i prev :=
  le_max_right _ _

lemma originThresholds_le_sepOriginThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    originThresholds pkg ν hν P i prev ≤ sepOriginThresholds pkg C_star ν hν P i prev :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma nonzeroThreshold_le_sepOriginThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    nonzeroThreshold u ≤ sepOriginThresholds pkg C_star ν hν P i prev :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma sepWeightThreshold_le_sepOriginThresholds
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : OriginPeriodGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (i : Fin P.m) (prev : Fin i.val → ℕ) :
    sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i prev ≤
      sepOriginThresholds pkg C_star ν hν P i prev :=
  le_max_right _ _

private lemma one_le_w0_of_params {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : 1 ≤ P.w₀ := by
  rw [P.hw₀_eq]
  exact Nat.mul_pos P.hCw_ge1 (Nat.one_le_pow _ _ P.hK_ge1)

private lemma one_le_ceil_log_of_ge2 {q : ℕ} (hq2 : 2 ≤ q) :
    1 ≤ Nat.ceil (Real.log (q : ℝ)) := by
  have h1 : (1 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos h1
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog).ne'

end SeparatedThresholds

/-! ## Section 2: Exact Common-Multiple `R` Construction (`canonicalCommonMultipleR`) -/

section CanonicalCommonMultipleR

/-- Natural-number canonical common multiple `R_nat := 6 * w₀ * lcm_i w_i`. -/
def canonicalCommonMultipleRNat {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) : ℕ :=
  6 * w₀ * (Finset.univ.lcm w)

/-- Real-valued canonical common multiple `R := (6 * w₀ * lcm_i w_i : ℝ)`. -/
def canonicalCommonMultipleR {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) : ℝ :=
  (canonicalCommonMultipleRNat w₀ w : ℝ)

lemma univ_lcm_pos_of_one_le {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i : Fin m, 1 ≤ w i) :
    0 < Finset.univ.lcm w := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi0⟩
  have := hw i
  omega

theorem canonicalCommonMultipleR_pos {m : ℕ} {w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (w : Fin m → ℕ) (hw : ∀ i : Fin m, 1 ≤ w i) :
    0 < canonicalCommonMultipleR w₀ w := by
  unfold canonicalCommonMultipleR canonicalCommonMultipleRNat
  have hlcm : 0 < Finset.univ.lcm w := univ_lcm_pos_of_one_le w hw
  have hpos : 0 < 6 * w₀ * Finset.univ.lcm w := by positivity
  exact_mod_cast hpos

theorem three_mul_le_canonicalCommonMultipleR {m : ℕ} {w₀ : ℕ}
    (w : Fin m → ℕ) (hw : ∀ i : Fin m, 1 ≤ w i) :
    3 * (w₀ : ℝ) ≤ canonicalCommonMultipleR w₀ w := by
  unfold canonicalCommonMultipleR canonicalCommonMultipleRNat
  have hlcm : 1 ≤ Finset.univ.lcm w := univ_lcm_pos_of_one_le w hw
  have hnat : 3 * w₀ ≤ 6 * w₀ * Finset.univ.lcm w := by
    calc 3 * w₀ ≤ 6 * w₀ := by omega
      _ = 6 * w₀ * 1 := (mul_one _).symm
      _ ≤ 6 * w₀ * Finset.univ.lcm w := Nat.mul_le_mul_left _ hlcm
  exact_mod_cast hnat

theorem weight_le_canonicalCommonMultipleR {m : ℕ} {w₀ : ℕ} (hw₀ : 1 ≤ w₀)
    (w : Fin m → ℕ) (hw : ∀ i : Fin m, 1 ≤ w i) (i : Fin m) :
    (w i : ℝ) ≤ canonicalCommonMultipleR w₀ w := by
  unfold canonicalCommonMultipleR canonicalCommonMultipleRNat
  have hlcm_pos : 0 < Finset.univ.lcm w := univ_lcm_pos_of_one_le w hw
  have hR_pos : 0 < 6 * w₀ * Finset.univ.lcm w := by positivity
  have hdvd : w i ∣ 6 * w₀ * Finset.univ.lcm w :=
    dvd_mul_of_dvd_right (Finset.dvd_lcm (Finset.mem_univ i)) _
  exact_mod_cast Nat.le_of_dvd hR_pos hdvd

theorem canonicalCommonMultipleR_hk0_div {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) :
    ∃ k₀ : ℕ, 2 * (w₀ : ℝ) * (k₀ : ℝ) = canonicalCommonMultipleR w₀ w := by
  refine ⟨3 * Finset.univ.lcm w, ?_⟩
  unfold canonicalCommonMultipleR canonicalCommonMultipleRNat
  push_cast
  ring

theorem canonicalCommonMultipleR_hk0_div_symm {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) :
    ∃ k₀ : ℕ, canonicalCommonMultipleR w₀ w = 2 * (w₀ : ℝ) * (k₀ : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := canonicalCommonMultipleR_hk0_div w₀ w
  exact ⟨k₀, hk₀.symm⟩

theorem canonicalCommonMultipleR_hki_div {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) (i : Fin m) :
    ∃ kᵢ : ℕ, (w i : ℝ) * (kᵢ : ℝ) = canonicalCommonMultipleR w₀ w := by
  obtain ⟨d, hd⟩ := Finset.dvd_lcm (s := Finset.univ) (f := w) (Finset.mem_univ i)
  refine ⟨6 * w₀ * d, ?_⟩
  unfold canonicalCommonMultipleR canonicalCommonMultipleRNat
  rw [hd]
  push_cast
  ring

theorem canonicalCommonMultipleR_hki_div_symm {m : ℕ} (w₀ : ℕ) (w : Fin m → ℕ) (i : Fin m) :
    ∃ kᵢ : ℕ, canonicalCommonMultipleR w₀ w = (w i : ℝ) * (kᵢ : ℝ) := by
  obtain ⟨kᵢ, hkᵢ⟩ := canonicalCommonMultipleR_hki_div w₀ w i
  exact ⟨kᵢ, hkᵢ.symm⟩

end CanonicalCommonMultipleR

/-! ## Section 3: Origin-Period Fixed-`g` Remainder Transfer -/

section OriginFixedGTransfer

/-- The origin-centered formal coordinate triple `![F0_O, F1_O, F2_O A B]`. -/
private def originCoordVec (A B : ℤ) : Fin 3 → PowerSeries ℂ :=
  ![F0_O, F1_O, F2_O A B]

/-- Homogeneous quadratic polynomial in `(X₀, X₁, X₂)` realizing `F0Formal A B x₀ y₀ 1`
when evaluated at `(F0_O, F1_O, F2_O A B)`. -/
private def bosmaPoly0 (A B : ℤ) (x₀ y₀ : ℂ) : MvPolynomial (Fin 3) ℂ :=
  BosmaLenstra.F0 (MvPolynomial.C (A : ℂ)) (MvPolynomial.C (B : ℂ))
    (MvPolynomial.C x₀) (MvPolynomial.C y₀) 1
    (-MvPolynomial.X 0) (-MvPolynomial.X 1) (-MvPolynomial.X 2)

/-- Homogeneous quadratic polynomial in `(X₀, X₁, X₂)` realizing `F1Formal A B x₀ y₀ 1`
when evaluated at `(F0_O, F1_O, F2_O A B)`. -/
private def bosmaPoly1 (A B : ℤ) (x₀ y₀ : ℂ) : MvPolynomial (Fin 3) ℂ :=
  BosmaLenstra.F1 (MvPolynomial.C (A : ℂ)) (MvPolynomial.C (B : ℂ))
    (MvPolynomial.C x₀) (MvPolynomial.C y₀) 1
    (-MvPolynomial.X 0) (-MvPolynomial.X 1) (-MvPolynomial.X 2)

/-- Homogeneous quadratic polynomial in `(X₀, X₁, X₂)` realizing `F2Formal A B x₀ y₀ 1`
when evaluated at `(F0_O, F1_O, F2_O A B)`. -/
private def bosmaPoly2 (A B : ℤ) (x₀ y₀ : ℂ) : MvPolynomial (Fin 3) ℂ :=
  BosmaLenstra.F2 (MvPolynomial.C (A : ℂ)) (MvPolynomial.C (B : ℂ))
    (MvPolynomial.C x₀) (MvPolynomial.C y₀) 1
    (-MvPolynomial.X 0) (-MvPolynomial.X 1) (-MvPolynomial.X 2)

private lemma isHomogeneous_neg_X (i : Fin 3) :
    (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ i).neg

private lemma isHomogeneous_C_mul_neg_X (c : ℂ) (i : Fin 3) :
    (MvPolynomial.C c * (-MvPolynomial.X i) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (isHomogeneous_neg_X i)

private lemma isHomogeneous_neg_X_mul_C (i : Fin 3) (c : ℂ) :
    ((-MvPolynomial.X i) * MvPolynomial.C c : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
  simpa using (isHomogeneous_neg_X i).mul (MvPolynomial.isHomogeneous_C (Fin 3) c)

private lemma bosmaPoly0_isHomogeneous (A B : ℤ) (x₀ y₀ : ℂ) :
    (bosmaPoly0 A B x₀ y₀).IsHomogeneous 2 := by
  unfold bosmaPoly0 BosmaLenstra.F0
  have h1 : (MvPolynomial.C x₀ * -MvPolynomial.X 1 + -MvPolynomial.X 0 * MvPolynomial.C y₀ :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_neg_X x₀ 1).add (isHomogeneous_neg_X_mul_C 0 y₀)
  have h2 : (MvPolynomial.C y₀ * -MvPolynomial.X 1 -
      MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) -
      3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have h2a : (MvPolynomial.C y₀ * -MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      isHomogeneous_C_mul_neg_X y₀ 1
    have h2b : (MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hsub : (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1 :
          MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        (isHomogeneous_C_mul_neg_X x₀ 2).add (by simpa using isHomogeneous_neg_X 0)
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (A : ℂ)).mul hsub
    have h2c : (3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (3 * MvPolynomial.C (B : ℂ) * 1 : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C (3 * (B : ℂ)) := by rw [mul_one, map_mul, map_ofNat]
      rw [hc]
      exact isHomogeneous_C_mul_neg_X _ 2
    exact (h2a.sub h2b).sub h2c
  have h3 : (MvPolynomial.C y₀ * -MvPolynomial.X 2 + -MvPolynomial.X 1 * 1 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_neg_X y₀ 2).add (by simpa using isHomogeneous_neg_X 1)
  have h4 : (MvPolynomial.C (A : ℂ) * MvPolynomial.C x₀ * -MvPolynomial.X 0 +
      3 * MvPolynomial.C (B : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) -
      MvPolynomial.C (A : ℂ) ^ 2 * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have h4a : (MvPolynomial.C (A : ℂ) * MvPolynomial.C x₀ * -MvPolynomial.X 0 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      rw [← map_mul]; exact isHomogeneous_C_mul_neg_X _ 0
    have h4b : (3 * MvPolynomial.C (B : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (3 * MvPolynomial.C (B : ℂ) : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C (3 * (B : ℂ)) := by rw [map_mul, map_ofNat]
      rw [hc]
      have hsub : (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1 :
          MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        (isHomogeneous_C_mul_neg_X x₀ 2).add (by simpa using isHomogeneous_neg_X 0)
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 * (B : ℂ))).mul hsub
    have h4c : (MvPolynomial.C (A : ℂ) ^ 2 * 1 * -MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (MvPolynomial.C (A : ℂ) ^ 2 * 1 : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C ((A : ℂ) ^ 2) := by simp [map_pow]
      rw [hc]
      exact isHomogeneous_C_mul_neg_X _ 2
    exact (h4a.add h4b).sub h4c
  exact (h1.mul h2).sub (h3.mul h4)

private lemma bosmaPoly1_isHomogeneous (A B : ℤ) (x₀ y₀ : ℂ) :
    (bosmaPoly1 A B x₀ y₀).IsHomogeneous 2 := by
  unfold bosmaPoly1 BosmaLenstra.F1
  have h1 : (3 * MvPolynomial.C x₀ * -MvPolynomial.X 0 + MvPolynomial.C (A : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have h1a : (3 * MvPolynomial.C x₀ * -MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (3 * MvPolynomial.C x₀ : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (3 * x₀) := by
        rw [map_mul, map_ofNat]
      rw [hc]; exact isHomogeneous_C_mul_neg_X _ 0
    have h1b : (MvPolynomial.C (A : ℂ) * 1 * -MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      simpa using isHomogeneous_C_mul_neg_X (A : ℂ) 2
    exact h1a.add h1b
  have h2 : (MvPolynomial.C (A : ℂ) * MvPolynomial.C x₀ * -MvPolynomial.X 0 +
      3 * MvPolynomial.C (B : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) -
      MvPolynomial.C (A : ℂ) ^ 2 * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have h2a : (MvPolynomial.C (A : ℂ) * MvPolynomial.C x₀ * -MvPolynomial.X 0 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      rw [← map_mul]; exact isHomogeneous_C_mul_neg_X _ 0
    have h2b : (3 * MvPolynomial.C (B : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (3 * MvPolynomial.C (B : ℂ) : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C (3 * (B : ℂ)) := by rw [map_mul, map_ofNat]
      rw [hc]
      have hsub : (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1 :
          MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
        (isHomogeneous_C_mul_neg_X x₀ 2).add (by simpa using isHomogeneous_neg_X 0)
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 * (B : ℂ))).mul hsub
    have h2c : (MvPolynomial.C (A : ℂ) ^ 2 * 1 * -MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (MvPolynomial.C (A : ℂ) ^ 2 * 1 : MvPolynomial (Fin 3) ℂ) =
          MvPolynomial.C ((A : ℂ) ^ 2) := by simp [map_pow]
      rw [hc]; exact isHomogeneous_C_mul_neg_X _ 2
    exact (h2a.add h2b).sub h2c
  have h3a : (MvPolynomial.C y₀ * -MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    isHomogeneous_C_mul_neg_X y₀ 1
  have h3b : (MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have hsub : (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_neg_X x₀ 2).add (by simpa using isHomogeneous_neg_X 0)
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (A : ℂ)).mul hsub
  have h3c : (3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have hc : (3 * MvPolynomial.C (B : ℂ) * 1 : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.C (3 * (B : ℂ)) := by rw [mul_one, map_mul, map_ofNat]
    rw [hc]; exact isHomogeneous_C_mul_neg_X _ 2
  have h3 : (MvPolynomial.C y₀ * -MvPolynomial.X 1 +
      MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) +
      3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (h3a.add h3b).add h3c
  have h4 : (MvPolynomial.C y₀ * -MvPolynomial.X 1 -
      MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) -
      3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (h3a.sub h3b).sub h3c
  exact (h1.mul h2).add (h3.mul h4)

private lemma bosmaPoly2_isHomogeneous (A B : ℤ) (x₀ y₀ : ℂ) :
    (bosmaPoly2 A B x₀ y₀).IsHomogeneous 2 := by
  unfold bosmaPoly2 BosmaLenstra.F2
  have h1 : (MvPolynomial.C y₀ * -MvPolynomial.X 2 + -MvPolynomial.X 1 * 1 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_neg_X y₀ 2).add (by simpa using isHomogeneous_neg_X 1)
  have h2a : (MvPolynomial.C y₀ * -MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    isHomogeneous_C_mul_neg_X y₀ 1
  have h2b : (MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have hsub : (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1 :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_neg_X x₀ 2).add (by simpa using isHomogeneous_neg_X 0)
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (A : ℂ)).mul hsub
  have h2c : (3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have hc : (3 * MvPolynomial.C (B : ℂ) * 1 : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.C (3 * (B : ℂ)) := by rw [mul_one, map_mul, map_ofNat]
    rw [hc]; exact isHomogeneous_C_mul_neg_X _ 2
  have h2 : (MvPolynomial.C y₀ * -MvPolynomial.X 1 +
      MvPolynomial.C (A : ℂ) * (MvPolynomial.C x₀ * -MvPolynomial.X 2 + -MvPolynomial.X 0 * 1) +
      3 * MvPolynomial.C (B : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (h2a.add h2b).add h2c
  have h3 : (MvPolynomial.C x₀ * -MvPolynomial.X 1 + -MvPolynomial.X 0 * MvPolynomial.C y₀ :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_neg_X x₀ 1).add (isHomogeneous_neg_X_mul_C 0 y₀)
  have h4 : (3 * MvPolynomial.C x₀ * -MvPolynomial.X 0 + MvPolynomial.C (A : ℂ) * 1 * -MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    have h4a : (3 * MvPolynomial.C x₀ * -MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      have hc : (3 * MvPolynomial.C x₀ : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C (3 * x₀) := by
        rw [map_mul, map_ofNat]
      rw [hc]; exact isHomogeneous_C_mul_neg_X _ 0
    have h4b : (MvPolynomial.C (A : ℂ) * 1 * -MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
      simpa using isHomogeneous_C_mul_neg_X (A : ℂ) 2
    exact h4a.add h4b
  exact (h1.mul h2).add (h3.mul h4)

private lemma aeval_bosmaPoly0 (A B : ℤ) (x₀ y₀ : ℂ) :
    MvPolynomial.aeval (originCoordVec A B) (bosmaPoly0 A B x₀ y₀) = F0Formal A B x₀ y₀ 1 := by
  unfold bosmaPoly0 F0Formal BosmaLenstra.F0 originCoordVec F0_O F1_O F2_O wSeriesComplex
  simp [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one, MvPolynomial.aeval_X]
  ring

private lemma aeval_bosmaPoly1 (A B : ℤ) (x₀ y₀ : ℂ) :
    MvPolynomial.aeval (originCoordVec A B) (bosmaPoly1 A B x₀ y₀) = F1Formal A B x₀ y₀ 1 := by
  unfold bosmaPoly1 F1Formal BosmaLenstra.F1 originCoordVec F0_O F1_O F2_O wSeriesComplex
  simp [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one, MvPolynomial.aeval_X]
  ring

private lemma aeval_bosmaPoly2 (A B : ℤ) (x₀ y₀ : ℂ) :
    MvPolynomial.aeval (originCoordVec A B) (bosmaPoly2 A B x₀ y₀) = F2Formal A B x₀ y₀ 1 := by
  unfold bosmaPoly2 F2Formal BosmaLenstra.F2 originCoordVec F0_O F1_O F2_O wSeriesComplex
  simp [map_add, map_mul, map_neg, map_ofNat, map_one, MvPolynomial.aeval_X]

/-- **Origin-vs-Constant-Point Surjectivity Transfer (`surjective_originEvFormal_of_concreteEvFormal_const`):**
For ANY fixed non-2-torsion point `(x₀, y₀)` (`y₀ ≠ 0`) and `2 * d' ≤ d_H`, surjectivity of
`concreteEvFormal (d_H := d')` at the constant elliptic point `(x₀, y₀, 1)` implies surjectivity of
`originEvFormal (d_H := d_H)`!

Proof: multiplying by the unit `psiSeries A B x₀ y₀ 1 d' = F2Formal^{d'}` is bijective on each
`l`-block (`T2Matrix_psiSeries_bijective`) and sends every `(F0/F2)^{a₀} (F1/F2)^b` (`a₀ + b ≤ d'`)
to `F0^{a₀} F1^b F2^{d' - a₀ - b}`, which is homogeneous of degree `2 * d'` in `(F0_O, F1_O, F2_O)`
and hence (using `F1_O = 1` and `2 * d' ≤ d_H`) lies in the span of `originFormalMonomialSeries`
of degree `d_H`. -/
theorem surjective_originEvFormal_of_concreteEvFormal_const {m K d' d_H : ℕ}
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam : Fin K → ℂ) (x₀ y₀ : ℂ) (hy₀ : y₀ ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hd_le : 2 * d' ≤ d_H)
    (hsurj :
      let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
      let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
      let I_V := weightedSimplex v hv H
      let idx := ivJetIdx v₀ θ wR I_V
      Function.Surjective (concreteEvFormal (d_H := d') wR hwR H A B
        lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1) p q idx)) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
    let I_V := weightedSimplex v hv H
    let idx := ivJetIdx v₀ θ wR I_V
    Function.Surjective (originEvFormal (d_H := d_H) wR hwR H A B lam p q idx) := by
  dsimp only
  let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
  let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
  let I_V := weightedSimplex v hv H
  let idx := ivJetIdx v₀ θ wR I_V
  have hidx_inj : Function.Injective idx := ivJetIdx_injective v₀ θ wR I_V
  have hidx_mono : Monotone (fun j : Fin I_V.card => VWeight v₀ θ wR (idx j)) :=
    ivJetIdx_monotone v₀ θ wR I_V
  let ψ : PowerSeries ℂ := psiSeries A B x₀ y₀ 1 d'
  have hT2_bij : Function.Bijective (T2Matrix idx ψ).mulVecLin :=
    T2Matrix_psiSeries_bijective v₀ θ hv₀ wR A B x₀ y₀ 1 d' hy₀ one_ne_zero idx hidx_inj hidx_mono
  -- For each concrete basis index `c` of degree `≤ d'`, build its degree-`2 d'` homogeneous
  -- polynomial `Q c` in `(F0_O, F1_O, F2_O)` and lift it to `ConcreteSectionSpace m d_H wR hwR H`.
  let Q : ConcreteBasisIdx m d' wR hwR H → MvPolynomial (Fin 3) ℂ := fun c =>
    (bosmaPoly0 A B x₀ y₀) ^ (basisA0 c) *
    (bosmaPoly1 A B x₀ y₀) ^ (basisB c) *
    (bosmaPoly2 A B x₀ y₀) ^ (d' - basisA0 c - basisB c)
  have hQ_hom : ∀ c : ConcreteBasisIdx m d' wR hwR H, (Q c).IsHomogeneous (2 * d') := by
    intro c
    have hab : basisA0 c + basisB c ≤ d' := basisA0_add_basisB_le c
    have h1 := ((bosmaPoly0_isHomogeneous A B x₀ y₀).pow (basisA0 c)).mul
      ((bosmaPoly1_isHomogeneous A B x₀ y₀).pow (basisB c))
    have h2 := h1.mul ((bosmaPoly2_isHomogeneous A B x₀ y₀).pow (d' - basisA0 c - basisB c))
    have hdeg : 2 * basisA0 c + 2 * basisB c + 2 * (d' - basisA0 c - basisB c) = 2 * d' := by omega
    rw [hdeg] at h2
    exact h2
  have hQ_eval : ∀ c : ConcreteBasisIdx m d' wR hwR H,
      MvPolynomial.aeval (originCoordVec A B) (Q c) =
        ψ * ((F0Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ (basisA0 c) *
             (F1Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ (basisB c)) := by
    intro c
    have hab : basisA0 c + basisB c ≤ d' := basisA0_add_basisB_le c
    have hmul1 : F2Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1 = 1 :=
      F2Formal_mul_F2Inv A B hy₀ one_ne_zero
    have hsplit : d' = basisA0 c + basisB c + (d' - basisA0 c - basisB c) := by omega
    dsimp only [Q, ψ, psiSeries]
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      aeval_bosmaPoly0, aeval_bosmaPoly1, aeval_bosmaPoly2]
    have hpow : (F2Formal A B x₀ y₀ 1) ^ d' =
        (F2Formal A B x₀ y₀ 1) ^ basisA0 c * (F2Formal A B x₀ y₀ 1) ^ basisB c *
          (F2Formal A B x₀ y₀ 1) ^ (d' - basisA0 c - basisB c) := by
      rw [← pow_add, ← pow_add, ← hsplit]
    rw [hpow]
    have hcancel0 : (F2Formal A B x₀ y₀ 1) ^ basisA0 c *
        (F0Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisA0 c =
        (F0Formal A B x₀ y₀ 1) ^ basisA0 c := by
      rw [mul_pow, ← mul_assoc, mul_comm ((F2Formal A B x₀ y₀ 1) ^ basisA0 c), mul_assoc,
        ← mul_pow, hmul1, one_pow, mul_one]
    have hcancel1 : (F2Formal A B x₀ y₀ 1) ^ basisB c *
        (F1Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisB c =
        (F1Formal A B x₀ y₀ 1) ^ basisB c := by
      rw [mul_pow, ← mul_assoc, mul_comm ((F2Formal A B x₀ y₀ 1) ^ basisB c), mul_assoc,
        ← mul_pow, hmul1, one_pow, mul_one]
    calc (F0Formal A B x₀ y₀ 1) ^ basisA0 c * (F1Formal A B x₀ y₀ 1) ^ basisB c *
          (F2Formal A B x₀ y₀ 1) ^ (d' - basisA0 c - basisB c)
        = ((F2Formal A B x₀ y₀ 1) ^ basisA0 c *
            (F0Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisA0 c) *
          ((F2Formal A B x₀ y₀ 1) ^ basisB c *
            (F1Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisB c) *
          (F2Formal A B x₀ y₀ 1) ^ (d' - basisA0 c - basisB c) := by
          rw [hcancel0, hcancel1]
      _ = (F2Formal A B x₀ y₀ 1) ^ basisA0 c * (F2Formal A B x₀ y₀ 1) ^ basisB c *
          (F2Formal A B x₀ y₀ 1) ^ (d' - basisA0 c - basisB c) *
          ((F0Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisA0 c *
           (F1Formal A B x₀ y₀ 1 * F2Inv A B x₀ y₀ 1) ^ basisB c) := by ring
  -- Lift each basis element `c` to `ConcreteSectionSpace m d_H wR hwR H`.
  let liftBasis : ConcreteBasisIdx m d' wR hwR H → ConcreteSectionSpace m d_H wR hwR H :=
    fun c =>
      ∑ e ∈ (Q c).support.attach,
        (Q c).coeff e.1 •
          concreteBasis (d_H := d_H) (wR := wR) (hwR := hwR) (H := H)
            ⟨((e.1 0, e.1 1 + (d_H - 2 * d')), basisA c), by
              have he_deg : e.1 0 + e.1 1 + e.1 2 = 2 * d' := by
                have hmem := (hQ_hom c) (MvPolynomial.mem_support_iff.mp e.2)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hmem
                simpa [Fin.sum_univ_three, add_assoc] using hmem
              have hle : e.1 0 + (e.1 1 + (d_H - 2 * d')) ≤ d_H := by omega
              have hc_mem := c.2
              unfold concreteBasisFinset at hc_mem ⊢
              rw [Finset.mem_product] at hc_mem ⊢
              refine ⟨?_, hc_mem.2⟩
              rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
              dsimp only
              exact ⟨⟨by omega, by omega⟩, hle⟩⟩
  have hlift_eval : ∀ (c : ConcreteBasisIdx m d' wR hwR H) (l : Fin K) (j : Fin I_V.card),
      originEvFormal (d_H := d_H) wR hwR H A B lam p q idx (liftBasis c) (l, j) =
        ∑ k : Fin I_V.card,
          T2Matrix idx ψ j k *
            concreteEvFormal (d_H := d') wR hwR H A B lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1)
              p q idx (concreteBasis c) (l, k) := by
    intro c l j
    dsimp only [liftBasis]
    rw [map_sum]
    simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      originEvFormal_concreteBasis, concreteEvFormal_concreteBasis]
    rw [← coeff_C_mul_eq_sum_T2 hv₀ hθ hH wR hwR ψ
      (formalMonomialSeries A B (lam l) x₀ y₀ 1 p q (basisA0 c) (basisB c) (basisA c)) j]
    let G : MvPolynomial (Fin m) (PowerSeries ℂ) :=
      ∏ i : Fin m,
        (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
          MvPolynomial.X i) ^ (basisA c i)
    have hpoly_eq :
        (∑ e ∈ (Q c).support.attach,
          MvPolynomial.C (PowerSeries.C ((Q c).coeff e.1)) *
            originFormalMonomialSeries A B d_H (lam l) p q
              (e.1 0) (e.1 1 + (d_H - 2 * d')) (basisA c)) =
        MvPolynomial.C ψ *
          formalMonomialSeries A B (lam l) x₀ y₀ 1 p q (basisA0 c) (basisB c) (basisA c) := by
      have hrhs_eq :
          MvPolynomial.C ψ *
            formalMonomialSeries A B (lam l) x₀ y₀ 1 p q (basisA0 c) (basisB c) (basisA c) =
          MvPolynomial.C (MvPolynomial.aeval (originCoordVec A B) (Q c)) * G := by
        unfold formalMonomialSeries
        rw [← mul_assoc, ← map_mul, ← hQ_eval c]
      rw [hrhs_eq]
      have haeval_sum :
          MvPolynomial.aeval (originCoordVec A B) (Q c) =
            ∑ e ∈ (Q c).support,
              PowerSeries.C ((Q c).coeff e) *
                (F0_O ^ (e 0) * F1_O ^ (e 1) * (F2_O A B) ^ (e 2)) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        rw [Fin.prod_univ_three]
        simp [originCoordVec, mul_assoc]
      rw [haeval_sum, map_sum, Finset.sum_mul, ← Finset.sum_attach (Q c).support]
      refine Finset.sum_congr rfl fun e _ => ?_
      have he_deg : e.1 0 + e.1 1 + e.1 2 = 2 * d' := by
        have hmem := (hQ_hom c) (MvPolynomial.mem_support_iff.mp e.2)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hmem
        simpa [Fin.sum_univ_three, add_assoc] using hmem
      have hsub_eq : d_H - e.1 0 - (e.1 1 + (d_H - 2 * d')) = e.1 2 := by omega
      unfold originFormalMonomialSeries
      rw [hsub_eq, ← mul_assoc, ← map_mul]
      have hF1 : F1_O ^ (e.1 1 + (d_H - 2 * d')) = F1_O ^ (e.1 1) := by simp [F1_O]
      rw [hF1]
    have hcoeff_eq := congrArg
      (fun P => PowerSeries.coeff (idx j).1 (P.coeff (Finsupp.equivFunOnFinite.symm (idx j).2)))
      hpoly_eq
    rw [← hcoeff_eq, MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_C_mul, PowerSeries.coeff_C_mul]
    rfl
  -- Now transfer surjectivity!
  intro z
  have hpull : ∀ l : Fin K, ∃ y_l : Fin I_V.card → ℂ,
      (T2Matrix idx ψ).mulVecLin y_l = fun j => z (l, j) :=
    fun l => hT2_bij.2 (fun j => z (l, j))
  choose y hy using hpull
  obtain ⟨f, hf⟩ := hsurj (fun lj => y lj.1 lj.2)
  let g_sec : ConcreteSectionSpace m d_H wR hwR H :=
    ∑ c : ConcreteBasisIdx m d' wR hwR H, f c • liftBasis c
  refine ⟨g_sec, ?_⟩
  funext ⟨l, j⟩
  dsimp only [g_sec]
  rw [map_sum]
  simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ c : ConcreteBasisIdx m d' wR hwR H,
      f c * originEvFormal (d_H := d_H) wR hwR H A B lam p q idx (liftBasis c) (l, j) = z (l, j)
  simp_rw [hlift_eval]
  calc ∑ c : ConcreteBasisIdx m d' wR hwR H,
        f c * ∑ k : Fin I_V.card,
          T2Matrix idx ψ j k *
            concreteEvFormal (d_H := d') wR hwR H A B lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1)
              p q idx (concreteBasis c) (l, k)
      = ∑ k : Fin I_V.card, T2Matrix idx ψ j k *
          (∑ c : ConcreteBasisIdx m d' wR hwR H,
            f c * concreteEvFormal (d_H := d') wR hwR H A B lam (fun _ => x₀) (fun _ => y₀)
              (fun _ => 1) p q idx (concreteBasis c) (l, k)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ k : Fin I_V.card, T2Matrix idx ψ j k *
          concreteEvFormal (d_H := d') wR hwR H A B lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1)
            p q idx f (l, k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hf_decomp : f = ∑ c : ConcreteBasisIdx m d' wR hwR H, f c • concreteBasis c := by
          ext c'; simp [concreteBasis, Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf_decomp, map_sum]
        simp [Finset.sum_apply]
    _ = ∑ k : Fin I_V.card, T2Matrix idx ψ j k * y l k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [congrFun hf (l, k)]
    _ = z (l, j) := congrFun (hy l) j

/-- **Origin-Period Fixed-`g` `T^{(1)}` Remainder Surjectivity Transfer
(`surjective_originEvFormal_of_fixed_g_jet_surjective`):**
Exact origin-period counterpart of
`EllipticInterpolation.surjective_concreteEvFormal_of_fixed_g_jet_surjective`:
given any non-2-torsion affine point `(x₀, y₀)` (`y₀ ≠ 0`), `w₀ ≤ w₀_pol`, and a fixed polynomial
tuple `g : Fin K → Fin m → Polynomial ℂ` matching `ellSeriesComplex A B` along
`bosmaTSeries A B x₀ y₀ 1` through fixed order `N_g i` (`wR i / θ < v₀ * (N_g i + 1)`),
surjectivity of `formalExpand` on `polarSectionSubmodule A B w₀_pol _ wR H` for `v' = (1/2) • v`
IMMEDIATELY implies `Function.Surjective (originEvFormal (d_H := ⌊H / w₀⌋₊) ...)`! -/
theorem surjective_originEvFormal_of_fixed_g_jet_surjective {m K : ℕ}
    {w₀ w₀_pol v₀ θ H : ℝ}
    (hw₀ : 0 < w₀) (hw₀_pol : 0 < w₀_pol) (hw_le : w₀ ≤ w₀_pol)
    (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 < H)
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
      let v' : Fin (m + 1) → ℝ := fun a => (Fin.cons v₀ (fun i => wR i / θ) : Fin (m + 1) → ℝ) a / 2
      Function.Surjective
        (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H =>
          fun l : Fin K =>
            jetTrunc v' H
              (formalExpand (Pt l) (by rw [hyP l]; exact hy₀) (g l) s.1))) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
    let I_V := weightedSimplex v hv H
    let idx := ivJetIdx v₀ θ wR I_V
    Function.Surjective
      (originEvFormal (d_H := Nat.floor (H / w₀)) wR hwR H A B lam p q idx) := by
  have hsurj_conc :=
    surjective_concreteEvFormal_of_fixed_g_jet_surjective
      (w₀ := 2 * w₀) (w₀_pol := w₀_pol) (by linarith) hw₀_pol (by linarith)
      hv₀ hθ hH wR hwR A B lam (fun _ => x₀) (fun _ => y₀) (fun _ => 1)
      (fun _ => hy₀) (fun _ => one_ne_zero) p q Pt
      (fun l => by simp [hxP l]) (fun l => by simp [hyP l]) hcP
      N_g hN_g g hg_trunc
      (by
        simpa only [div_one] using hsurj_jet)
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

/-- Every Weierstrass curve `y² = x³ + A x + B` over `ℂ` admits a non-2-torsion affine point
`(x₀, y₀)` with `y₀ ≠ 0`. -/
theorem exists_nonTwoTorsion_complex_point (A B : ℂ) :
    ∃ x₀ y₀ : ℂ, y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B ∧ y₀ ≠ 0 := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hP_ne : P ≠ 0 := by
    have hmon : P.Monic := by
      have hd1 : (Polynomial.C A * Polynomial.X + Polynomial.C B).degree <
          (Polynomial.X ^ 3 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le A) (by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hEq : P = Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
        dsimp [P]; ring
      rw [hEq]
      exact (Polynomial.monic_X_pow 3).add_of_left hd1
    exact hmon.ne_zero
  have hex : ∃ x₀ : ℂ, P.eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite {x : ℂ | P.eval x = 0} := by
      have : {x : ℂ | P.eval x = 0} = Set.univ := Set.eq_univ_of_forall hall
      rw [this]
      exact Set.infinite_univ
    have hfin : {x : ℂ | P.eval x = 0}.Finite := by
      refine (P.roots.toFinset.finite_toSet).subset ?_
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
        Polynomial.IsRoot.def]
      exact hx
    exact hinf hfin
  obtain ⟨x₀, hx₀⟩ := hex
  have hval : x₀ ^ 3 + A * x₀ + B ≠ 0 := by
    simpa [P] using hx₀
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ ^ 3 + A * x₀ + B) (by norm_num : 0 < 2)
  refine ⟨x₀, y₀, hy₀, ?_⟩
  intro h0
  rw [h0, zero_pow (by norm_num)] at hy₀
  exact hval hy₀.symm

end OriginFixedGTransfer

/-! ## Section 4: Threshold-Upgraded Oracles & Dichotomy Closure Theorems -/

section UpgradedClosure

/-- Threshold-upgraded non-torsion `FormalSurjectivityOracle` supplying `∃ i, p i ≠ 0`,
`SeparatedWeights`, `hsep2`, and `(P.w₀ : ℝ) ≤ wR 0` to `hsurj_all`. -/
def sepNonTorsionFormalOracle_of_surj
    {A B : ℤ} {L : PeriodPair} {u : ℝ} (hu : u ≠ 0) {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (hC_star : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
      1 ≤ C_star ν hν P)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOracleThresholds pkg C_star ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg he pkg hx0 P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx)) :
    FormalSurjectivityOracle u e where
  A_curve := A
  B_curve := B
  L_per := L
  C_tot := oracleCtot pkg
  hC_tot := oracleCtot_pos pkg
  r_E' := pkg.r_E'
  hr_E' := pkg.hr_E'
  C_ε := oracleCε pkg
  hC_ε := fun k => lt_of_lt_of_le zero_lt_one (oracleCε_ge_one pkg k)
  R_2 := oracleR2 pkg
  hR_2 := oracleR2_ge_one pkg
  C_Φ_pt := oracleCΦpt pkg
  hC_Φ_pt := oracleCΦpt_pos pkg
  C_Θ := pkg.C_Θ
  hC_Θ := pkg.hC_Θ
  c_Θ := pkg.c_Θ
  hc_Θ := pkg.hc_Θ
  hΘ := pkg.htheta
  O_ring := pkgORing pkg
  hamb := pkgSinglePlaceAmbient he pkg
  thresholds := sepOracleThresholds pkg C_star
  surjectivity_oracle := fun ν hν P p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε => by
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    have hν1 : 1 < ν := by
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      linarith
    have hw_sep_oracle : ∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
      fun i => lt_of_le_of_lt (oracleThresholds_le_sepOracleThresholds pkg C_star ν hν P i _) (hw_sep i)
    have hw_sep_wt : ∀ i : Fin P.m,
        sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
      fun i => lt_of_le_of_lt (sepWeightThreshold_le_sepOracleThresholds pkg C_star ν hν P i _) (hw_sep i)
    have hp_ne : ∃ i : Fin P.m, p i ≠ 0 := by
      refine ⟨⟨0, P.hm_pos⟩, p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1
        (hq2 ⟨0, P.hm_pos⟩) (happrox ⟨0, P.hm_pos⟩) ?_⟩
      exact lt_of_le_of_lt (nonzeroThreshold_le_sepOracleThresholds pkg C_star ν hν P ⟨0, P.hm_pos⟩ _)
        (hw_sep ⟨0, P.hm_pos⟩)
    have hsep_W := separatedWeights_of_sepThresholds (one_le_w0_of_params P) P.hv₀_ge1
      P.hθ0 P.hθ1 (hC_star ν hν P) w (fun i => one_le_ceil_log_of_ge2 (hq2 i)) hw_sep_wt
    have hsep2 : ∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * (w ⟨0, P.hm_pos⟩ : ℝ) ≤ (w ⟨P.m - 1, by omega⟩ : ℝ) :=
      fun hm2 => hsep2_of_sepThresholds hm2 w hw_sep_wt
    have hw₀_le : (P.w₀ : ℝ) ≤ (w ⟨0, P.hm_pos⟩ : ℝ) :=
      hw₀_le_of_sepWeightThreshold P.hm_pos w hw_sep_wt
    exact concrete_oracle_step_of_surjectivity he hg₂ hg₃ pkg hx0 hν P
      p q hq2 happrox hw_min hw_mono hw_sep_oracle ε H₀ hε
      (hsurj_all ν hν P p q hq2 happrox hp_ne hw_min hw_mono hsep_W hsep2 hw₀_le hw_sep)

/-- Single-tuple origin-centered contradiction step, factored out so any threshold function
dominating `originThresholds` plugs in cleanly. -/
theorem origin_contradiction_step_of_surjectivity
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : OriginPeriodGridPackage A B L u e)
    {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (hw_min : P.W_min ≤ (Nat.ceil (Real.log (q ⟨0, P.hm_pos⟩ : ℝ)) : ℝ))
    (hw_mono : ∀ i j : Fin P.m, i ≤ j →
      Nat.ceil (Real.log (q i : ℝ)) ≤ Nat.ceil (Real.log (q j : ℝ)))
    (hw_sep : ∀ i : Fin P.m,
      originThresholds pkg ν hν P i
        (fun j => Nat.ceil (Real.log (q ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) <
        Nat.ceil (Real.log (q i : ℝ)))
    (ε H₀ : ℝ) (hε : 0 < ε)
    (hsurj_wit : ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
      let lam := originLamOfParams he pkg P
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
        (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
      let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
      Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx)) :
    ∃ (H : ℝ) (Δ_H : ℂ), max 1 H₀ ≤ H ∧ Δ_H ≠ 0 ∧ (
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      let hwR : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
      let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR i) P.hθ0)
      let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
      let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR i) P.hA_pos
      let I_V := weightedSimplex v hv H
      let B_A := weightedSimplex wA hwA H
      let M_H : ℕ := P.K * I_V.card
      let W_H : ℝ := (∑ idx ∈ I_V, ∑ i : Fin P.m, wR i * (idx i.succ : ℝ)) / ((I_V.card : ℝ) * H)
      let E_err : ℝ := pkg.C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
        Real.log (4 * pkg.C_ε P.K * pkg.R_2 P.K) / wR ⟨0, P.hm_pos⟩;
      -(1 - W_H) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / wR ⟨0, P.hm_pos⟩ ≤
        Real.log ‖Δ_H‖ / ((M_H : ℝ) * H) ∧
      Real.log ‖Δ_H‖ / ((M_H : ℝ) * H) ≤
        E_err + ε +
          max (-ν * ((1 - P.η) * (P.A : ℝ) - W_H))
            (-Real.log 2 * (P.η ^ 2 * (M_H : ℝ) / (2 * (B_A.card : ℝ) * H) - 1 / (2 * H)))) := by
  let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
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
  obtain ⟨H, hH_ge_min, hsurj⟩ := hsurj_wit (max (max 1 H₀) H_pref)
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

/-- Threshold-upgraded origin-period `HasSeparatedWeightContradictionData` supplying
`∃ i, p i ≠ 0`, `SeparatedWeights`, `hsep2`, and `(P.w₀ : ℝ) ≤ wR 0` to `hsurj_all`. -/
def sepOriginContradictionData_of_surj
    {A B : ℤ} {L : PeriodPair} {u : ℝ} (hu : u ≠ 0) {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : OriginPeriodGridPackage A B L u e)
    (C_star : ∀ (ν : ℝ) (_ : (e : ℝ) + 1 < ν),
      NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (hC_star : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2),
      1 ≤ C_star ν hν P)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOriginThresholds pkg C_star ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams he pkg P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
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
  thresholds := sepOriginThresholds pkg C_star
  contradiction_step := fun ν hν P p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε => by
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    have hν1 : 1 < ν := by
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      linarith
    have hw_sep_origin : ∀ i : Fin P.m,
        originThresholds pkg ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
      fun i => lt_of_le_of_lt (originThresholds_le_sepOriginThresholds pkg C_star ν hν P i _) (hw_sep i)
    have hw_sep_wt : ∀ i : Fin P.m,
        sepWeightThreshold P.m P.K P.w₀ P.v₀ (P.θ : ℝ) (C_star ν hν P) i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i :=
      fun i => lt_of_le_of_lt (sepWeightThreshold_le_sepOriginThresholds pkg C_star ν hν P i _) (hw_sep i)
    have hp_ne : ∃ i : Fin P.m, p i ≠ 0 := by
      refine ⟨⟨0, P.hm_pos⟩, p_ne_zero_of_weight_gt_nonzeroThreshold hu hν1
        (hq2 ⟨0, P.hm_pos⟩) (happrox ⟨0, P.hm_pos⟩) ?_⟩
      exact lt_of_le_of_lt (nonzeroThreshold_le_sepOriginThresholds pkg C_star ν hν P ⟨0, P.hm_pos⟩ _)
        (hw_sep ⟨0, P.hm_pos⟩)
    have hsep_W := separatedWeights_of_sepThresholds (one_le_w0_of_params P) P.hv₀_ge1
      P.hθ0 P.hθ1 (hC_star ν hν P) w (fun i => one_le_ceil_log_of_ge2 (hq2 i)) hw_sep_wt
    have hsep2 : ∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * (w ⟨0, P.hm_pos⟩ : ℝ) ≤ (w ⟨P.m - 1, by omega⟩ : ℝ) :=
      fun hm2 => hsep2_of_sepThresholds hm2 w hw_sep_wt
    have hw₀_le : (P.w₀ : ℝ) ≤ (w ⟨0, P.hm_pos⟩ : ℝ) :=
      hw₀_le_of_sepWeightThreshold P.hm_pos w hw_sep_wt
    exact origin_contradiction_step_of_surjectivity he hg₂ hg₃ pkg hν P
      p q hq2 happrox hw_min hw_mono hw_sep_origin ε H₀ hε
      (hsurj_all ν hν P p q hq2 happrox hp_ne hw_min hw_mono hsep_W hsep2 hw₀_le hw_sep)

/-- **Upgraded CM Dichotomy Closure (`thm_cm_of_sep_interpolation`):**
Exact counterpart of `EllipticInterpolation.thm_cm_of_interpolation` where both `hnonTors` and
`horigin` receive `SeparatedWeights` (for any chosen `C_star ≥ 1`), `hsep2`, `hw₀_le`, and
`∃ i, p i ≠ 0`. -/
theorem thm_cm_of_sep_interpolation
    (C_star_nonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : EllipticGridPackage A B L u 1) (ν : ℝ) (_ : ((1 : ℕ) : ℝ) + 1 < ν),
      NonCircularParams 1 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (hC_nonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : EllipticGridPackage A B L u 1) (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
      1 ≤ C_star_nonTors pkg ν hν P)
    (C_star_origin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : OriginPeriodGridPackage A B L u 1) (ν : ℝ) (_ : ((1 : ℕ) : ℝ) + 1 < ν),
      NonCircularParams 1 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (hC_origin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : OriginPeriodGridPackage A B L u 1) (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2),
      1 ≤ C_star_origin pkg ν hν P)
    (hnonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : EllipticGridPackage A B L u 1) (hx0 : pkg.x0 = 0)
      (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star_nonTors pkg ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOracleThresholds pkg (C_star_nonTors pkg) ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg (Or.inl rfl) pkg hx0 P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx))
    (horigin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : OriginPeriodGridPackage A B L u 1)
      (ν : ℝ) (hν : ((1 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 1 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star_origin pkg ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOriginThresholds pkg (C_star_origin pkg) ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inl rfl) pkg P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx))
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
  obtain ⟨A, B, L, c, hc, hg₂, hg₃, hbranch⟩ :=
    short_weierstrass_dichotomy_cm E F hCM ω P u hu hlog
  have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
  rcases hbranch with hpkg | ⟨pkg, hx0⟩
  · obtain ⟨pkg⟩ := hpkg
    exact cm_conclusion_of_rat_mul_pipeline hc
      (sepOriginContradictionData_of_surj hcu (Or.inl rfl) hg₂ hg₃ pkg
        (C_star_origin pkg) (hC_origin pkg) (horigin hg₂ hg₃ pkg))
  · exact cm_conclusion_of_rat_mul_formal_surjectivity hc
      (sepNonTorsionFormalOracle_of_surj hcu (Or.inl rfl) hg₂ hg₃ pkg hx0
        (C_star_nonTors pkg) (hC_nonTors pkg) (hnonTors hg₂ hg₃ pkg hx0))

/-- **Upgraded General Dichotomy Closure (`thm_general_of_sep_interpolation`):**
Exact counterpart of `EllipticInterpolation.thm_general_of_interpolation` where both `hnonTors`
and `horigin` receive `SeparatedWeights` (for any chosen `C_star ≥ 1`), `hsep2`, `hw₀_le`, and
`∃ i, p i ≠ 0`. -/
theorem thm_general_of_sep_interpolation
    (C_star_nonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : EllipticGridPackage A B L u 2) (ν : ℝ) (_ : ((2 : ℕ) : ℝ) + 1 < ν),
      NonCircularParams 2 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg) → ℝ)
    (hC_nonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : EllipticGridPackage A B L u 2) (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)),
      1 ≤ C_star_nonTors pkg ν hν P)
    (C_star_origin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : OriginPeriodGridPackage A B L u 2) (ν : ℝ) (_ : ((2 : ℕ) : ℝ) + 1 < ν),
      NonCircularParams 2 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2 → ℝ)
    (hC_origin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (pkg : OriginPeriodGridPackage A B L u 2) (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2),
      1 ≤ C_star_origin pkg ν hν P)
    (hnonTors : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : EllipticGridPackage A B L u 2) (hx0 : pkg.x0 = 0)
      (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star_nonTors pkg ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOracleThresholds pkg (C_star_nonTors pkg) ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg (Or.inr rfl) pkg hx0 P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx))
    (horigin : ∀ {A B : ℤ} {L : PeriodPair} {u : ℝ}
      (_hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
      (pkg : OriginPeriodGridPackage A B L u 2)
      (ν : ℝ) (hν : ((2 : ℕ) : ℝ) + 1 < ν)
      (P : NonCircularParams 2 ν C_cheb_uncond pkg.C_tot pkg.r_E' pkg.C_ε pkg.R_2)
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      (∃ i : Fin P.m, p i ≠ 0) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      SeparatedWeights (Fin.cons (P.w₀ : ℝ) wR)
        (Fin.cons (P.v₀ : ℝ) (fun j => wR j / (P.θ : ℝ))) (C_star_origin pkg ν hν P) →
      (∀ hm2 : 2 ≤ P.m,
        2 * (P.K : ℝ) * (P.θ : ℝ) * wR ⟨0, P.hm_pos⟩ ≤ wR ⟨P.m - 1, by omega⟩) →
      (P.w₀ : ℝ) ≤ wR ⟨0, P.hm_pos⟩ →
      (∀ i : Fin P.m,
        sepOriginThresholds pkg (C_star_origin pkg) ν hν P i
          (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let lam := originLamOfParams (Or.inr rfl) pkg P
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let I_V := weightedSimplex (Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ)))
          (Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)) H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (originEvFormal (d_H := d_H) wR hwR_pos H A B lam p q idx))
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
  obtain ⟨A, B, L, c, hc, hg₂, hg₃, hbranch⟩ :=
    short_weierstrass_dichotomy_general E ω P u hu hlog
  have hcu : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
  rcases hbranch with hpkg | ⟨pkg, hx0⟩
  · obtain ⟨pkg⟩ := hpkg
    exact general_conclusion_of_rat_mul_pipeline hc
      (sepOriginContradictionData_of_surj hcu (Or.inr rfl) hg₂ hg₃ pkg
        (C_star_origin pkg) (hC_origin pkg) (horigin hg₂ hg₃ pkg))
  · exact general_conclusion_of_rat_mul_formal_surjectivity hc
      (sepNonTorsionFormalOracle_of_surj hcu (Or.inr rfl) hg₂ hg₃ pkg hx0
        (C_star_nonTors pkg) (hC_nonTors pkg) (hnonTors hg₂ hg₃ pkg hx0))

end UpgradedClosure

end EllipticLog.SeparatedThresholdUpgrade
