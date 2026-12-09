import EllipticLog.FormalGroup
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Analytic Convergence and Uniformization of the Formal Elliptic Logarithm
(Lemma 2.1(a,c) and Section 6.1)

For a short Weierstrass elliptic curve `Y² Z = X³ + A X Z² + B Z³` with `A, B ∈ ℤ`, we prove:
1. Cauchy majorant geometric bound on `wCoeff A B n` (Lemma 2.1(a)):
   `|(wCoeff A B n : ℝ)| ≤ (wMajorant A B) ^ n`.
2. Geometric bounds on `omegaSeries A B` and `ellSeries A B`:
   `|(coeff n (omegaSeries A B) : ℝ)| ≤ (ellMajorant A B) ^ n` and
   `|(coeff n (ellSeries A B) : ℝ)| ≤ (ellMajorant A B) ^ n`.
3. Analytic functions `wFun A B`, `omegaFun A B`, `ellFun A B` on `Metric.ball 0 (rE A B)`
   satisfying `wFun A B z = z^3 + A z (wFun A B z)^2 + B (wFun A B z)^3` and
   `HasDerivAt (ellFun A B) (1 / (1 - 2 A z wFun A B z - 3 B (wFun A B z)^2)) z`.
4. Truncated logarithm remainder bound `‖tauFun A B N z‖ ≤ 2 * C_ℓ * Real.exp (-ν * w_i)`
   for `‖z‖ ≤ ρ₀` (Section 6.1, eq. (6.3)).
5. Complex uniformization bridge `exp_E(ℓ(z)) = R(z)` (Lemma 2.1(c)):
   for `L : PeriodPair` with `L.g₂ = -4 A` and `L.g₃ = -4 B`, on a punctured neighborhood
   `0 < ‖z‖ < r`, `L.weierstrassP (ellFun A B z) = z / wFun A B z` and
   `L.derivWeierstrassP (ellFun A B z) / 2 = -1 / wFun A B z`.
-/

namespace EllipticLog.FormalGroupAnalytic

open scoped Topology
open EllipticLog.FormalGroup PowerSeries Filter

/-! ### Section 1: Elementary Inverse-Square Convolution Bounds and `wCoeff` Majorant -/

private lemma sum_inv_sq_le (m : ℕ) :
    ∑ k : Fin (m + 1), (1 : ℝ) / ((k.val : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp
    norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hstep : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ h1.ne' h2.ne']
      have hnum : 1 * ((m : ℝ) + 1 + 1) - ((m : ℝ) + 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ k : Fin (m + 1), (1 : ℝ) / ((k.val : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := sum_inv_sq_le m
  have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  linarith

private lemma sum_inv_sq_conv_le (m : ℕ) :
    ∑ i : Fin (m + 1),
      (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2) ≤
      16 / ((m : ℝ) + 2) ^ 2 := by
  have hterm : ∀ i : Fin (m + 1),
      (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2) ≤
        (4 / ((m : ℝ) + 2) ^ 2) *
          (1 / ((i.val : ℝ) + 1) ^ 2 + 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) := by
    intro i
    have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    have hsum_eq : ((i.val : ℝ) + 1) + (((m - i.val : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by
      have hsub : ((m - i.val : ℕ) : ℝ) = (m : ℝ) - (i.val : ℝ) := Nat.cast_sub hi
      linarith
    have ha : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (((m - i.val : ℕ) : ℝ) + 1) := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rcases le_total ((i.val : ℝ) + 1) (((m - i.val : ℕ) : ℝ) + 1) with hle | hle
    · have hb2 : (m : ℝ) + 2 ≤ 2 * (((m - i.val : ℕ) : ℝ) + 1) := by linarith
      have hsq : ((m : ℝ) + 2) ^ 2 ≤ 4 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2 ≤ 4 / ((m : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h1 : (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2) =
          (1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) * (1 / ((i.val : ℝ) + 1) ^ 2) := by
        field_simp
      rw [h1]
      calc (1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) * (1 / ((i.val : ℝ) + 1) ^ 2)
          ≤ (4 / ((m : ℝ) + 2) ^ 2) * (1 / ((i.val : ℝ) + 1) ^ 2) := by gcongr
        _ ≤ (4 / ((m : ℝ) + 2) ^ 2) *
            (1 / ((i.val : ℝ) + 1) ^ 2 + 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2 by positivity]
    · have ha2 : (m : ℝ) + 2 ≤ 2 * ((i.val : ℝ) + 1) := by linarith
      have hsq : ((m : ℝ) + 2) ^ 2 ≤ 4 * ((i.val : ℝ) + 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((i.val : ℝ) + 1) ^ 2 ≤ 4 / ((m : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h1 : (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2) =
          (1 / ((i.val : ℝ) + 1) ^ 2) * (1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) := by
        field_simp
      rw [h1]
      calc (1 / ((i.val : ℝ) + 1) ^ 2) * (1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2)
          ≤ (4 / ((m : ℝ) + 2) ^ 2) * (1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) := by gcongr
        _ ≤ (4 / ((m : ℝ) + 2) ^ 2) *
            (1 / ((i.val : ℝ) + 1) ^ 2 + 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / ((i.val : ℝ) + 1) ^ 2 by positivity]
  calc ∑ i : Fin (m + 1),
        (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m - i.val : ℕ) : ℝ) + 1) ^ 2)
      ≤ ∑ i : Fin (m + 1),
        (4 / ((m : ℝ) + 2) ^ 2) *
          (1 / ((i.val : ℝ) + 1) ^ 2 + 1 / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (4 / ((m : ℝ) + 2) ^ 2) *
        ((∑ i : Fin (m + 1), (1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) +
         (∑ i : Fin (m + 1), (1 : ℝ) / (((m - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (4 / ((m : ℝ) + 2) ^ 2) *
        (2 * ∑ i : Fin (m + 1), (1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) := by
        have hrev : (∑ i : Fin (m + 1), (1 : ℝ) / (((m - i.val : ℕ) : ℝ) + 1) ^ 2) =
            ∑ i : Fin (m + 1), (1 : ℝ) / ((i.val : ℝ) + 1) ^ 2 := by
          rw [← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.revPerm_apply, Fin.val_rev]
          rw [show m - (m + 1 - (i.val + 1)) = i.val by omega]
        rw [hrev]; ring
    _ ≤ (4 / ((m : ℝ) + 2) ^ 2) * (2 * 2) := by
        gcongr
        exact sum_inv_sq_le_two m
    _ = 16 / ((m : ℝ) + 2) ^ 2 := by ring

/-- Explicit Cauchy majorant base for `wCoeff A B`. -/
def wMajorant (A B : ℤ) : ℝ :=
  16 * |(A : ℝ)| + 256 * |(B : ℝ)| + 16

lemma sixteen_le_wMajorant (A B : ℤ) : 16 ≤ wMajorant A B := by
  unfold wMajorant
  linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]

lemma one_le_wMajorant (A B : ℤ) : 1 ≤ wMajorant A B := by
  linarith [sixteen_le_wMajorant A B]

lemma wMajorant_pos (A B : ℤ) : 0 < wMajorant A B := by
  linarith [one_le_wMajorant A B]

/-- Sharpened Cauchy majorant bound on `wCoeff A B n` with `1 / (n + 1)^2` decay. -/
theorem abs_wCoeff_le_weighted (A B : ℤ) (n : ℕ) :
    |(wCoeff A B n : ℝ)| ≤ (wMajorant A B) ^ n / ((wMajorant A B) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  set M := wMajorant A B
  have hM16 : 16 ≤ M := sixteen_le_wMajorant A B
  have hM1 : 1 ≤ M := one_le_wMajorant A B
  have hMpos : 0 < M := wMajorant_pos A B
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [wCoeff_zero, Int.cast_zero, abs_zero]
      positivity
    | 1 =>
      simp only [wCoeff_one, Int.cast_zero, abs_zero]
      positivity
    | 2 =>
      simp only [wCoeff_two, Int.cast_zero, abs_zero]
      positivity
    | 3 =>
      simp only [wCoeff_three, Int.cast_one, abs_one, Nat.cast_ofNat]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    | n + 4 =>
      have hw : (wCoeff A B (n + 4) : ℝ) =
          (A : ℝ) * (∑ i : Fin (n + 4), (wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ)) +
          (B : ℝ) * (∑ i : Fin (n + 4),
            ∑ j : Fin (n + 4 - i.val),
              if i.val + j.val = 0 then (0 : ℝ)
              else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                (wCoeff A B (n + 4 - i.val - j.val) : ℝ)) := by
        rw [wCoeff]
        push_cast
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> push_cast <;> rfl
      rw [hw]
      -- Bound the A-term
      have hA_term :
          |(A : ℝ) * (∑ i : Fin (n + 4),
            (wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ))| ≤
            |(A : ℝ)| * (M ^ (n + 3) / M ^ 4) * (16 / (((n + 3 : ℕ) : ℝ) + 2) ^ 2) := by
        rw [abs_mul]
        calc |(A : ℝ)| * |∑ i : Fin (n + 4),
              (wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ)|
            ≤ |(A : ℝ)| * ∑ i : Fin (n + 4),
              |(wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ |(A : ℝ)| * ∑ i : Fin (n + 4),
              (M ^ (n + 3) / M ^ 4) *
                ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 3 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
              gcongr with i _
              rw [abs_mul]
              have h1 := ih i.val (by omega)
              have h2 := ih (n + 3 - i.val) (by omega)
              have hpow : M ^ i.val * M ^ (n + 3 - i.val) = M ^ (n + 3) := by
                rw [← pow_add]; congr 1; omega
              calc |(wCoeff A B i.val : ℝ)| * |(wCoeff A B (n + 3 - i.val) : ℝ)|
                  ≤ (M ^ i.val / (M ^ 2 * ((i.val : ℝ) + 1) ^ 2)) *
                    (M ^ (n + 3 - i.val) / (M ^ 2 * (((n + 3 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                    gcongr
                _ = (M ^ i.val * M ^ (n + 3 - i.val) / M ^ 4) *
                    ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 3 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                    field_simp
                _ = (M ^ (n + 3) / M ^ 4) *
                    ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 3 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                    rw [hpow]
          _ = |(A : ℝ)| * (M ^ (n + 3) / M ^ 4) *
              ∑ i : Fin (n + 4),
                (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 3 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ |(A : ℝ)| * (M ^ (n + 3) / M ^ 4) * (16 / (((n + 3 : ℕ) : ℝ) + 2) ^ 2) := by
              gcongr
              exact sum_inv_sq_conv_le (n + 3)
      -- Bound the B-term
      have hB_term :
          |(B : ℝ) * (∑ i : Fin (n + 4),
            ∑ j : Fin (n + 4 - i.val),
              if i.val + j.val = 0 then (0 : ℝ)
              else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                (wCoeff A B (n + 4 - i.val - j.val) : ℝ))| ≤
            |(B : ℝ)| * (M ^ (n + 4) / M ^ 6) * (256 / (((n + 4 : ℕ) : ℝ) + 1) ^ 2) := by
        rw [abs_mul]
        have hinner : ∀ i : Fin (n + 4),
            ∑ j : Fin (n + 4 - i.val),
              (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 * (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2) ≤
              16 / (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2 := by
          intro i
          set m := n + 4 - i.val
          have hsub :
              ∑ j : Fin m,
                (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 * (((m - j.val : ℕ) : ℝ) + 1) ^ 2) ≤
              ∑ j : Fin (m + 1),
                (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 * (((m - j.val : ℕ) : ℝ) + 1) ^ 2) := by
            rw [Fin.sum_univ_castSucc (n := m)]
            simp only [Fin.val_castSucc]
            linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((((Fin.last m).val : ℝ) + 1) ^ 2 *
              (((m - (Fin.last m).val : ℕ) : ℝ) + 1) ^ 2) by positivity]
          calc ∑ j : Fin m,
                (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 * (((m - j.val : ℕ) : ℝ) + 1) ^ 2)
              ≤ ∑ j : Fin (m + 1),
                (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 * (((m - j.val : ℕ) : ℝ) + 1) ^ 2) := hsub
            _ ≤ 16 / ((m : ℝ) + 2) ^ 2 := sum_inv_sq_conv_le m
            _ ≤ 16 / ((m : ℝ) + 1) ^ 2 := by
                gcongr
                linarith
        have houter :
            ∑ i : Fin (n + 4),
              ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) * (16 / (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) ≤
              256 / (((n + 4 : ℕ) : ℝ) + 1) ^ 2 := by
          have hsub :
              ∑ i : Fin (n + 4),
                (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) ≤
              ∑ i : Fin (n + 4 + 1),
                (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
            rw [Fin.sum_univ_castSucc (n := n + 4)]
            simp only [Fin.val_castSucc]
            linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((((Fin.last (n + 4)).val : ℝ) + 1) ^ 2 *
              (((n + 4 - (Fin.last (n + 4)).val : ℕ) : ℝ) + 1) ^ 2) by positivity]
          calc ∑ i : Fin (n + 4),
                ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) * (16 / (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2)
              = 16 * ∑ i : Fin (n + 4),
                  (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                field_simp
            _ ≤ 16 * ∑ i : Fin (n + 4 + 1),
                  (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
                gcongr
            _ ≤ 16 * (16 / (((n + 4 : ℕ) : ℝ) + 2) ^ 2) := by
                gcongr
                exact sum_inv_sq_conv_le (n + 4)
            _ = 256 / (((n + 4 : ℕ) : ℝ) + 2) ^ 2 := by ring
            _ ≤ 256 / (((n + 4 : ℕ) : ℝ) + 1) ^ 2 := by
                gcongr
                linarith
        calc |(B : ℝ)| * |∑ i : Fin (n + 4),
              ∑ j : Fin (n + 4 - i.val),
                if i.val + j.val = 0 then (0 : ℝ)
                else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                  (wCoeff A B (n + 4 - i.val - j.val) : ℝ)|
            ≤ |(B : ℝ)| * ∑ i : Fin (n + 4),
              ∑ j : Fin (n + 4 - i.val),
                |if i.val + j.val = 0 then (0 : ℝ)
                 else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                   (wCoeff A B (n + 4 - i.val - j.val) : ℝ)| := by
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ |(B : ℝ)| * ∑ i : Fin (n + 4),
              ∑ j : Fin (n + 4 - i.val),
                (M ^ (n + 4) / M ^ 6) *
                  ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) *
                  ((1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 *
                    (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2)) := by
              gcongr with i _ j _
              split_ifs with hij
              · rw [abs_zero]; positivity
              · rw [abs_mul, abs_mul]
                have h1 := ih i.val (by omega)
                have h2 := ih j.val (by omega)
                have h3 := ih (n + 4 - i.val - j.val) (by omega)
                have hpow : M ^ i.val * M ^ j.val * M ^ (n + 4 - i.val - j.val) = M ^ (n + 4) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                calc |(wCoeff A B i.val : ℝ)| * |(wCoeff A B j.val : ℝ)| *
                      |(wCoeff A B (n + 4 - i.val - j.val) : ℝ)|
                    ≤ (M ^ i.val / (M ^ 2 * ((i.val : ℝ) + 1) ^ 2)) *
                      (M ^ j.val / (M ^ 2 * ((j.val : ℝ) + 1) ^ 2)) *
                      (M ^ (n + 4 - i.val - j.val) /
                        (M ^ 2 * (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2)) := by
                      gcongr
                  _ = (M ^ i.val * M ^ j.val * M ^ (n + 4 - i.val - j.val) / M ^ 6) *
                      ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) *
                      ((1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 *
                        (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2)) := by
                      field_simp
                  _ = (M ^ (n + 4) / M ^ 6) *
                      ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) *
                      ((1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 *
                        (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2)) := by rw [hpow]
          _ = |(B : ℝ)| * (M ^ (n + 4) / M ^ 6) *
              ∑ i : Fin (n + 4),
                ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) *
                  ∑ j : Fin (n + 4 - i.val),
                    (1 : ℝ) / (((j.val : ℝ) + 1) ^ 2 *
                      (((n + 4 - i.val - j.val : ℕ) : ℝ) + 1) ^ 2) := by
              rw [mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ ≤ |(B : ℝ)| * (M ^ (n + 4) / M ^ 6) *
              ∑ i : Fin (n + 4),
                ((1 : ℝ) / ((i.val : ℝ) + 1) ^ 2) *
                  (16 / (((n + 4 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
              gcongr with i _
              exact hinner i
          _ ≤ |(B : ℝ)| * (M ^ (n + 4) / M ^ 6) * (256 / (((n + 4 : ℕ) : ℝ) + 1) ^ 2) := by
              gcongr
      -- Combine A-term and B-term
      have hden_eq : (((n + 3 : ℕ) : ℝ) + 2) = (((n + 4 : ℕ) : ℝ) + 1) := by push_cast; ring
      have hAB_sum : 16 * |(A : ℝ)| + 256 * |(B : ℝ)| ≤ M := by
        show 16 * |(A : ℝ)| + 256 * |(B : ℝ)| ≤ 16 * |(A : ℝ)| + 256 * |(B : ℝ)| + 16
        linarith
      have hM_le_M3 : M ≤ M ^ 3 := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
      have hM_le_M4 : M ≤ M ^ 4 := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have hcoeff_le : 16 * |(A : ℝ)| / M ^ 3 + 256 * |(B : ℝ)| / M ^ 4 ≤ 1 := by
        calc 16 * |(A : ℝ)| / M ^ 3 + 256 * |(B : ℝ)| / M ^ 4
            ≤ 16 * |(A : ℝ)| / M + 256 * |(B : ℝ)| / M := by
              gcongr
          _ = (16 * |(A : ℝ)| + 256 * |(B : ℝ)|) / M := by ring
          _ ≤ M / M := by gcongr
          _ = 1 := div_self hMpos.ne'
      have hpow_split : M ^ (n + 4) = M ^ (n + 3) * M := by rw [pow_succ]
      calc |(A : ℝ) * (∑ i : Fin (n + 4),
              (wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ)) +
            (B : ℝ) * (∑ i : Fin (n + 4),
              ∑ j : Fin (n + 4 - i.val),
                if i.val + j.val = 0 then (0 : ℝ)
                else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                  (wCoeff A B (n + 4 - i.val - j.val) : ℝ))|
          ≤ |(A : ℝ) * (∑ i : Fin (n + 4),
              (wCoeff A B i.val : ℝ) * (wCoeff A B (n + 3 - i.val) : ℝ))| +
            |(B : ℝ) * (∑ i : Fin (n + 4),
              ∑ j : Fin (n + 4 - i.val),
                if i.val + j.val = 0 then (0 : ℝ)
                else (wCoeff A B i.val : ℝ) * (wCoeff A B j.val : ℝ) *
                  (wCoeff A B (n + 4 - i.val - j.val) : ℝ))| := abs_add_le _ _
        _ ≤ |(A : ℝ)| * (M ^ (n + 3) / M ^ 4) * (16 / (((n + 3 : ℕ) : ℝ) + 2) ^ 2) +
            |(B : ℝ)| * (M ^ (n + 4) / M ^ 6) * (256 / (((n + 4 : ℕ) : ℝ) + 1) ^ 2) :=
            add_le_add hA_term hB_term
        _ = (16 * |(A : ℝ)| / M ^ 3 + 256 * |(B : ℝ)| / M ^ 4) *
            (M ^ (n + 4) / (M ^ 2 * (((n + 4 : ℕ) : ℝ) + 1) ^ 2)) := by
            rw [hden_eq, hpow_split]
            field_simp [hMpos.ne']
        _ ≤ 1 * (M ^ (n + 4) / (M ^ 2 * (((n + 4 : ℕ) : ℝ) + 1) ^ 2)) := by
            gcongr
        _ = M ^ (n + 4) / (M ^ 2 * (((n + 4 : ℕ) : ℝ) + 1) ^ 2) := one_mul _

/-- Lemma 2.1(a): Geometric Cauchy majorant bound on `wCoeff A B n`. -/
theorem abs_wCoeff_le (A B : ℤ) (n : ℕ) :
    |(wCoeff A B n : ℝ)| ≤ (wMajorant A B) ^ n := by
  have h := abs_wCoeff_le_weighted A B n
  have hM1 : 1 ≤ wMajorant A B := one_le_wMajorant A B
  have hden : 1 ≤ (wMajorant A B) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    have h1 : 1 ≤ (wMajorant A B) ^ 2 := by nlinarith
    have h2 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  exact h.trans (div_le_self (by positivity) hden)

/-- Lemma 2.1(a) (existential form): `∃ M ≥ 1, ∀ n, |(wCoeff A B n : ℝ)| ≤ M ^ n`. -/
theorem wCoeff_geom_bound (A B : ℤ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, |(wCoeff A B n : ℝ)| ≤ M ^ n :=
  ⟨wMajorant A B, one_le_wMajorant A B, abs_wCoeff_le A B⟩

/-! ### Section 2: Geometric Bounds on `omegaSeries A B` and `ellSeries A B` -/

/-- Auxiliary constant bounding `|coeff k (omegaDenom A B)| / (wMajorant A B)^k` for `k ≥ 1`. -/
def omegaDenomConst (A B : ℤ) : ℝ :=
  2 * |(A : ℝ)| + 48 * |(B : ℝ)| + 1

lemma one_le_omegaDenomConst (A B : ℤ) : 1 ≤ omegaDenomConst A B := by
  unfold omegaDenomConst
  linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]

/-- Explicit geometric majorant base for `omegaSeries A B` and `ellSeries A B`. -/
def ellMajorant (A B : ℤ) : ℝ :=
  (omegaDenomConst A B + 1) * wMajorant A B

lemma wMajorant_le_ellMajorant (A B : ℤ) : wMajorant A B ≤ ellMajorant A B := by
  unfold ellMajorant
  have hK := one_le_omegaDenomConst A B
  have hM := wMajorant_pos A B
  nlinarith

lemma one_le_ellMajorant (A B : ℤ) : 1 ≤ ellMajorant A B :=
  (one_le_wMajorant A B).trans (wMajorant_le_ellMajorant A B)

lemma ellMajorant_pos (A B : ℤ) : 0 < ellMajorant A B := by
  linarith [one_le_ellMajorant A B]

private lemma coeff_omegaDenom_bound (A B : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    |((PowerSeries.coeff k (omegaDenom A B) : ℤ) : ℝ)| ≤
      omegaDenomConst A B * (wMajorant A B) ^ k := by
  set M := wMajorant A B
  have hM1 : 1 ≤ M := one_le_wMajorant A B
  have hMpos : 0 < M := wMajorant_pos A B
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hc : PowerSeries.coeff (m + 1) (omegaDenom A B) =
      -2 * A * wCoeff A B m -
        3 * B * ∑ i : Fin (m + 2), wCoeff A B i.val * wCoeff A B (m + 1 - i.val) := by
    unfold omegaDenom
    rw [map_sub, map_sub, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub]
    have h1 : PowerSeries.coeff (m + 1) (2 * C A * X * wSeries A B) =
        2 * A * wCoeff A B m := by
      have : (2 * C A * X * wSeries A B : PowerSeries ℤ) = C (2 * A) * (X * wSeries A B) := by
        simp [map_mul]; ring
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_wSeries]
    have h2 : PowerSeries.coeff (m + 1) (3 * C B * (wSeries A B) ^ 2) =
        3 * B * ∑ i : Fin (m + 2), wCoeff A B i.val * wCoeff A B (m + 1 - i.val) := by
      have : (3 * C B * (wSeries A B) ^ 2 : PowerSeries ℤ) = C (3 * B) * (wSeries A B * wSeries A B) := by
        simp [map_mul, sq, mul_assoc]
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (wSeries A B) * PowerSeries.coeff j (wSeries A B)),
        ← Fin.sum_univ_eq_sum_range]
      simp [coeff_wSeries]
    rw [h1, h2]
    ring
  rw [hc]
  push_cast
  have hterm1 : |-2 * (A : ℝ) * (wCoeff A B m : ℝ)| ≤ 2 * |(A : ℝ)| * M ^ (m + 1) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |(A : ℝ)| * |(wCoeff A B m : ℝ)|
        ≤ 2 * |(A : ℝ)| * M ^ m := by gcongr; exact abs_wCoeff_le A B m
      _ ≤ 2 * |(A : ℝ)| * M ^ (m + 1) := by
          gcongr
          exact Nat.le_succ m
  have hterm2 :
      |3 * (B : ℝ) * ∑ i : Fin (m + 2),
        (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)| ≤
        48 * |(B : ℝ)| * M ^ (m + 1) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsum : |∑ i : Fin (m + 2),
        (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)| ≤
        16 * M ^ (m + 1) := by
      calc |∑ i : Fin (m + 2),
            (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)|
          ≤ ∑ i : Fin (m + 2),
            |(wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 2),
            (M ^ (m + 1) / M ^ 4) *
              ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m + 1 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
            gcongr with i _
            rw [abs_mul]
            have h1 := abs_wCoeff_le_weighted A B i.val
            have h2 := abs_wCoeff_le_weighted A B (m + 1 - i.val)
            have hpow : M ^ i.val * M ^ (m + 1 - i.val) = M ^ (m + 1) := by
              rw [← pow_add]; congr 1; omega
            calc |(wCoeff A B i.val : ℝ)| * |(wCoeff A B (m + 1 - i.val) : ℝ)|
                ≤ (M ^ i.val / (M ^ 2 * ((i.val : ℝ) + 1) ^ 2)) *
                  (M ^ (m + 1 - i.val) / (M ^ 2 * (((m + 1 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                  gcongr
              _ = (M ^ i.val * M ^ (m + 1 - i.val) / M ^ 4) *
                  ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m + 1 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                  field_simp
              _ = (M ^ (m + 1) / M ^ 4) *
                  ((1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m + 1 - i.val : ℕ) : ℝ) + 1) ^ 2)) := by
                  rw [hpow]
        _ = (M ^ (m + 1) / M ^ 4) *
            ∑ i : Fin (m + 2),
              (1 : ℝ) / (((i.val : ℝ) + 1) ^ 2 * (((m + 1 - i.val : ℕ) : ℝ) + 1) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (M ^ (m + 1) / M ^ 4) * (16 / (((m + 1 : ℕ) : ℝ) + 2) ^ 2) := by
            gcongr
            exact sum_inv_sq_conv_le (m + 1)
        _ ≤ M ^ (m + 1) * 16 := by
            have h1 : M ^ (m + 1) / M ^ 4 ≤ M ^ (m + 1) :=
              div_le_self (by positivity) (one_le_pow₀ hM1)
            have h2 : 16 / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ 16 :=
              div_le_self (by norm_num) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 16 * M ^ (m + 1) := by ring
    calc 3 * |(B : ℝ)| * |∑ i : Fin (m + 2),
          (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)|
        ≤ 3 * |(B : ℝ)| * (16 * M ^ (m + 1)) := by gcongr
      _ = 48 * |(B : ℝ)| * M ^ (m + 1) := by ring
  calc |-2 * (A : ℝ) * (wCoeff A B m : ℝ) -
        3 * (B : ℝ) * ∑ i : Fin (m + 2),
          (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)|
      ≤ |-2 * (A : ℝ) * (wCoeff A B m : ℝ)| +
        |3 * (B : ℝ) * ∑ i : Fin (m + 2),
          (wCoeff A B i.val : ℝ) * (wCoeff A B (m + 1 - i.val) : ℝ)| := abs_sub _ _
    _ ≤ 2 * |(A : ℝ)| * M ^ (m + 1) + 48 * |(B : ℝ)| * M ^ (m + 1) := add_le_add hterm1 hterm2
    _ ≤ (2 * |(A : ℝ)| + 48 * |(B : ℝ)| + 1) * M ^ (m + 1) := by
        nlinarith [pow_nonneg hMpos.le (m + 1)]
    _ = omegaDenomConst A B * M ^ (m + 1) := rfl

private lemma geom_sum_shift_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, r ^ k ≤ r / (1 - r) := by
  have h1 : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun k _ => k - 1)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← pow_succ']
      congr 1
      omega
  rw [h1, geom_sum_eq hr1.ne]
  have hnum : (1 - r ^ n) / (1 - r) = (r ^ n - 1) / (r - 1) := by
    field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']
    ring
  rw [← hnum]
  have hle : 1 - r ^ n ≤ 1 := by linarith [pow_nonneg hr0 n]
  calc r * ((1 - r ^ n) / (1 - r))
      ≤ r * (1 / (1 - r)) := by gcongr
    _ = r / (1 - r) := by ring

/-- Geometric bound on the coefficients of `omegaSeries A B`. -/
theorem abs_coeff_omegaSeries_le (A B : ℤ) (n : ℕ) :
    |((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℝ)| ≤ (ellMajorant A B) ^ n := by
  set M := wMajorant A B
  set K := omegaDenomConst A B
  set M' := ellMajorant A B
  have hMpos : 0 < M := wMajorant_pos A B
  have hK1 : 1 ≤ K := one_le_omegaDenomConst A B
  have hM'pos : 0 < M' := ellMajorant_pos A B
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaSeries]
      simp
    | succ m =>
      have hmul := congrArg (PowerSeries.coeff (m + 1)) (omegaDenom_mul_omegaSeries A B)
      rw [PowerSeries.coeff_one] at hmul
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hmul
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (omegaDenom A B) * PowerSeries.coeff j (omegaSeries A B)),
        Finset.sum_range_succ'] at hmul
      have hd0 : PowerSeries.coeff 0 (omegaDenom A B) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaDenom]
      simp only [Nat.sub_zero, hd0, one_mul] at hmul
      have hrec : ((PowerSeries.coeff (m + 1) (omegaSeries A B) : ℤ) : ℝ) =
          - ∑ k ∈ Finset.Icc 1 (m + 1),
              ((PowerSeries.coeff k (omegaDenom A B) : ℤ) : ℝ) *
                ((PowerSeries.coeff (m + 1 - k) (omegaSeries A B) : ℤ) : ℝ) := by
        have hsum_eq :
            ∑ k ∈ Finset.range (m + 1),
              PowerSeries.coeff (k + 1) (omegaDenom A B) *
                PowerSeries.coeff (m + 1 - (k + 1)) (omegaSeries A B) =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              PowerSeries.coeff k (omegaDenom A B) *
                PowerSeries.coeff (m + 1 - k) (omegaSeries A B) := by
          apply Finset.sum_bij (fun k _ => k + 1)
          · intro k hk; simp only [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁ _ k₂ _ h; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; rfl
        have h1 : PowerSeries.coeff (m + 1) (omegaSeries A B) =
            - ∑ k ∈ Finset.Icc 1 (m + 1),
                PowerSeries.coeff k (omegaDenom A B) *
                  PowerSeries.coeff (m + 1 - k) (omegaSeries A B) := by
          rw [← hsum_eq]; linarith
        exact_mod_cast h1
      rw [hrec, abs_neg]
      have hr_eq : M / M' = 1 / (K + 1) := by
        show M / ((K + 1) * M) = 1 / (K + 1)
        field_simp [hMpos.ne', show K + 1 ≠ 0 by linarith]
      have hr0 : 0 ≤ M / M' := by positivity
      have hr1 : M / M' < 1 := by
        rw [hr_eq, div_lt_one (by linarith)]
        linarith
      calc |∑ k ∈ Finset.Icc 1 (m + 1),
              ((PowerSeries.coeff k (omegaDenom A B) : ℤ) : ℝ) *
                ((PowerSeries.coeff (m + 1 - k) (omegaSeries A B) : ℤ) : ℝ)|
          ≤ ∑ k ∈ Finset.Icc 1 (m + 1),
              |((PowerSeries.coeff k (omegaDenom A B) : ℤ) : ℝ) *
                ((PowerSeries.coeff (m + 1 - k) (omegaSeries A B) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (K * M ^ k) * M' ^ (m + 1 - k) := by
            gcongr with k hk
            simp only [Finset.mem_Icc] at hk
            rw [abs_mul]
            exact mul_le_mul (coeff_omegaDenom_bound A B hk.1) (ih (m + 1 - k) (by omega))
              (abs_nonneg _) (by positivity)
        _ = K * M' ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1), (M / M') ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            rw [div_pow]
            have hpow : M' ^ (m + 1) = M' ^ k * M' ^ (m + 1 - k) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            field_simp [hM'pos.ne']
        _ ≤ K * M' ^ (m + 1) * ((M / M') / (1 - M / M')) := by
            gcongr
            exact geom_sum_shift_le hr0 hr1 (m + 1)
        _ = M' ^ (m + 1) := by
            rw [hr_eq]
            field_simp [show K + 1 ≠ 0 by linarith, show K ≠ 0 by linarith]
            ring

/-- Geometric bound on the coefficients of `ellSeries A B`. -/
theorem abs_coeff_ellSeries_le (A B : ℤ) (n : ℕ) :
    |((PowerSeries.coeff n (ellSeries A B) : ℚ) : ℝ)| ≤ (ellMajorant A B) ^ n := by
  cases n with
  | zero =>
    rw [coeff_ellSeries_zero]
    simp
  | succ m =>
    rw [coeff_ellSeries_succ]
    push_cast
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1 : |((PowerSeries.coeff m (omegaSeries A B) : ℤ) : ℝ)| ≤ (ellMajorant A B) ^ m :=
      abs_coeff_omegaSeries_le A B m
    have h2 : (ellMajorant A B) ^ m ≤ (ellMajorant A B) ^ (m + 1) :=
      pow_le_pow_right₀ (one_le_ellMajorant A B) (Nat.le_succ m)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_le_self (abs_nonneg _) h3).trans (h1.trans h2)

/-- Combined existential geometric bound on `omegaSeries A B` and `ellSeries A B`. -/
theorem omegaSeries_ellSeries_geom_bound (A B : ℤ) :
    ∃ M' : ℝ, 1 ≤ M' ∧
      (∀ n : ℕ, |((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℝ)| ≤ M' ^ n) ∧
      (∀ n : ℕ, |((PowerSeries.coeff n (ellSeries A B) : ℚ) : ℝ)| ≤ M' ^ n) :=
  ⟨ellMajorant A B, one_le_ellMajorant A B,
    abs_coeff_omegaSeries_le A B, abs_coeff_ellSeries_le A B⟩

/-! ### Section 3: Analytic Functions `wFun`, `omegaFun`, and `ellFun` -/

/-- Radius of convergence `r_E = 1 / (2 * ellMajorant A B) > 0`. -/
noncomputable def rE (A B : ℤ) : ℝ :=
  1 / (2 * ellMajorant A B)

lemma rE_pos (A B : ℤ) : 0 < rE A B := by
  unfold rE
  have := ellMajorant_pos A B
  positivity

lemma rE_mul_ellMajorant (A B : ℤ) : rE A B * ellMajorant A B = 1 / 2 := by
  unfold rE
  have h := (ellMajorant_pos A B).ne'
  field_simp [h]

/-- Analytic formal-group coordinate `w(z) = ∑_{n ≥ 0} wCoeff_n z^n`. -/
noncomputable def wFun (A B : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (wCoeff A B n : ℂ) * z ^ n

/-- Analytic invariant differential `ω(z) = ∑_{n ≥ 0} (coeff n omegaSeries) z^n`. -/
noncomputable def omegaFun (A B : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℂ) * z ^ n

/-- Analytic formal elliptic logarithm `ℓ(z) = ∑_{n ≥ 0} (coeff n ellSeries) z^n`. -/
noncomputable def ellFun (A B : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n (ellSeries A B) : ℚ) : ℂ) * z ^ n

/-- Helper: absolute summability of a complex power series with geometric coefficient bound. -/
lemma summable_norm_of_geom_bound {c : ℕ → ℂ} {M' : ℝ} (hM' : 0 < M')
    (hc : ∀ n, ‖c n‖ ≤ M' ^ n) {z : ℂ} (hz : ‖z‖ * M' < 1) :
    Summable fun n : ℕ => ‖c n * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hz)
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖c n‖ * ‖z‖ ^ n ≤ M' ^ n * ‖z‖ ^ n := by gcongr; exact hc n
    _ = ‖z‖ ^ n * M' ^ n := mul_comm _ _

/-- Helper: `HasFPowerSeriesOnBall` for a scalar power series with geometric coefficient bound. -/
lemma hasFPowerSeriesOnBall_of_geom_bound {c : ℕ → ℂ} {M' : ℝ} (hM' : 0 < M')
    (hc : ∀ n, ‖c n‖ ≤ M' ^ n) {r : ℝ} (hr0 : 0 < r) (hr : r * M' < 1) :
    HasFPowerSeriesOnBall (fun z => ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, by positivity, ?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_mk]
    calc ‖c n‖ * r ^ n ≤ M' ^ n * r ^ n := by gcongr; exact hc n
      _ = (r * M') ^ n := by rw [mul_pow, mul_comm]
      _ ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) hr.le n
      _ = 1 := one_pow n
  · intro y hy
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
    have hyM : ‖y‖ * M' < 1 := (mul_lt_mul_of_pos_right hy hM').trans hr
    have hsum := (summable_norm_of_geom_bound hM' hc hyM).of_norm.hasSum
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, mul_comm] using hsum

lemma hasFPowerSeriesOnBall_wFun (A B : ℤ) :
    HasFPowerSeriesOnBall (wFun A B)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (wCoeff A B n : ℂ))
      0 (ENNReal.ofReal (rE A B)) := by
  refine hasFPowerSeriesOnBall_of_geom_bound (ellMajorant_pos A B) (fun n => ?_)
    (rE_pos A B) (by rw [rE_mul_ellMajorant]; norm_num)
  rw [Complex.norm_intCast]
  exact (abs_wCoeff_le A B n).trans
    (pow_le_pow_left₀ (wMajorant_pos A B).le (wMajorant_le_ellMajorant A B) n)

lemma hasFPowerSeriesOnBall_omegaFun (A B : ℤ) :
    HasFPowerSeriesOnBall (omegaFun A B)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℂ))
      0 (ENNReal.ofReal (rE A B)) := by
  refine hasFPowerSeriesOnBall_of_geom_bound (ellMajorant_pos A B) (fun n => ?_)
    (rE_pos A B) (by rw [rE_mul_ellMajorant]; norm_num)
  rw [Complex.norm_intCast]
  exact abs_coeff_omegaSeries_le A B n

lemma hasFPowerSeriesOnBall_ellFun (A B : ℤ) :
    HasFPowerSeriesOnBall (ellFun A B)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ((PowerSeries.coeff n (ellSeries A B) : ℚ) : ℂ))
      0 (ENNReal.ofReal (rE A B)) := by
  refine hasFPowerSeriesOnBall_of_geom_bound (ellMajorant_pos A B) (fun n => ?_)
    (rE_pos A B) (by rw [rE_mul_ellMajorant]; norm_num)
  rw [Complex.norm_ratCast]
  exact abs_coeff_ellSeries_le A B n

lemma summable_norm_wFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    Summable fun n : ℕ => ‖(wCoeff A B n : ℂ) * z ^ n‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine summable_norm_of_geom_bound (ellMajorant_pos A B) (fun n => ?_) ?_
  · rw [Complex.norm_intCast]
    exact (abs_wCoeff_le A B n).trans
      (pow_le_pow_left₀ (wMajorant_pos A B).le (wMajorant_le_ellMajorant A B) n)
  · calc ‖z‖ * ellMajorant A B < rE A B * ellMajorant A B :=
          mul_lt_mul_of_pos_right hz (ellMajorant_pos A B)
      _ = 1 / 2 := rE_mul_ellMajorant A B
      _ < 1 := by norm_num

lemma summable_norm_omegaFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    Summable fun n : ℕ => ‖((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℂ) * z ^ n‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine summable_norm_of_geom_bound (ellMajorant_pos A B) (fun n => ?_) ?_
  · rw [Complex.norm_intCast]
    exact abs_coeff_omegaSeries_le A B n
  · calc ‖z‖ * ellMajorant A B < rE A B * ellMajorant A B :=
          mul_lt_mul_of_pos_right hz (ellMajorant_pos A B)
      _ = 1 / 2 := rE_mul_ellMajorant A B
      _ < 1 := by norm_num

lemma summable_norm_ellFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    Summable fun n : ℕ => ‖((PowerSeries.coeff n (ellSeries A B) : ℚ) : ℂ) * z ^ n‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine summable_norm_of_geom_bound (ellMajorant_pos A B) (fun n => ?_) ?_
  · rw [Complex.norm_ratCast]
    exact abs_coeff_ellSeries_le A B n
  · calc ‖z‖ * ellMajorant A B < rE A B * ellMajorant A B :=
          mul_lt_mul_of_pos_right hz (ellMajorant_pos A B)
      _ = 1 / 2 := rE_mul_ellMajorant A B
      _ < 1 := by norm_num

theorem analyticOnNhd_wFun (A B : ℤ) :
    AnalyticOnNhd ℂ (wFun A B) (Metric.ball 0 (rE A B)) := by
  have h := (hasFPowerSeriesOnBall_wFun A B).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

theorem analyticOnNhd_omegaFun (A B : ℤ) :
    AnalyticOnNhd ℂ (omegaFun A B) (Metric.ball 0 (rE A B)) := by
  have h := (hasFPowerSeriesOnBall_omegaFun A B).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

theorem analyticOnNhd_ellFun (A B : ℤ) :
    AnalyticOnNhd ℂ (ellFun A B) (Metric.ball 0 (rE A B)) := by
  have h := (hasFPowerSeriesOnBall_ellFun A B).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

@[simp] lemma wFun_zero (A B : ℤ) : wFun A B 0 = 0 := by
  unfold wFun
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp] lemma omegaFun_zero (A B : ℤ) : omegaFun A B 0 = 1 := by
  unfold omegaFun
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaSeries]
  · intro n hn; simp [zero_pow hn]

@[simp] lemma ellFun_zero (A B : ℤ) : ellFun A B 0 = 0 := by
  unfold ellFun
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Helper: Cauchy product of two absolutely convergent integer power series evaluated at `z`. -/
private lemma eval_mul_powerSeries (f g : PowerSeries ℤ) (z : ℂ)
    (hf : Summable fun n : ℕ => ‖((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n‖)
    (hg : Summable fun n : ℕ => ‖((PowerSeries.coeff n g : ℤ) : ℂ) * z ^ n‖) :
    (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n) *
      (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℂ) * z ^ n) =
      ∑' n : ℕ, ((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * z ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

private lemma summable_norm_mul_powerSeries (f g : PowerSeries ℤ) (z : ℂ)
    (hf : Summable fun n : ℕ => ‖((PowerSeries.coeff n f : ℤ) : ℂ) * z ^ n‖)
    (hg : Summable fun n : ℕ => ‖((PowerSeries.coeff n g : ℤ) : ℂ) * z ^ n‖) :
    Summable fun n : ℕ => ‖((PowerSeries.coeff n (f * g) : ℤ) : ℂ) * z ^ n‖ := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine h.congr fun n => ?_
  congr 1
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

/-- Analytic functional equation `w(z) = z³ + A z w(z)² + B w(z)³` on `Metric.ball 0 (rE A B)`. -/
theorem wFun_eq (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    wFun A B z = z ^ 3 + (A : ℂ) * z * (wFun A B z) ^ 2 + (B : ℂ) * (wFun A B z) ^ 3 := by
  have hw_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n (wSeries A B) : ℤ) : ℂ) * z ^ n‖ := by
    simpa [coeff_wSeries] using summable_norm_wFun A B hz
  have hw2_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n ((wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖ := by
    simpa [sq] using summable_norm_mul_powerSeries (wSeries A B) (wSeries A B) z hw_norm hw_norm
  have hw3_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n ((wSeries A B) ^ 3) : ℤ) : ℂ) * z ^ n‖ := by
    simpa [pow_succ'] using summable_norm_mul_powerSeries (wSeries A B) ((wSeries A B) ^ 2) z hw_norm hw2_norm
  have hw2_eval : (wFun A B z) ^ 2 =
      ∑' n : ℕ, ((PowerSeries.coeff n ((wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
    simpa [wFun, coeff_wSeries, sq] using
      eval_mul_powerSeries (wSeries A B) (wSeries A B) z hw_norm hw_norm
  have hw3_eval : (wFun A B z) ^ 3 =
      ∑' n : ℕ, ((PowerSeries.coeff n ((wSeries A B) ^ 3) : ℤ) : ℂ) * z ^ n := by
    rw [pow_succ', hw2_eval]
    simpa [wFun, coeff_wSeries, pow_succ'] using
      eval_mul_powerSeries (wSeries A B) ((wSeries A B) ^ 2) z hw_norm hw2_norm
  have hX3 : z ^ 3 = ∑' n : ℕ, ((PowerSeries.coeff n (X ^ 3 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n := by
    rw [tsum_eq_single 3]
    · simp [coeff_X_pow]
    · intro n hn; simp [coeff_X_pow, hn]
  have hX3_sum : Summable fun n : ℕ => ((PowerSeries.coeff n (X ^ 3 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n := by
    refine summable_of_ne_finset_zero (s := {3}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [coeff_X_pow, hn]
  have hcoeff_Azw2 : ∀ n : ℕ,
      PowerSeries.coeff (n + 1) (C A * X * (wSeries A B) ^ 2) =
        A * PowerSeries.coeff n ((wSeries A B) ^ 2) := by
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hAzw2_sum : Summable fun n : ℕ =>
      ((PowerSeries.coeff n (C A * X * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
    rw [← summable_nat_add_iff 1]
    refine (hw2_norm.of_norm.mul_left ((A : ℂ) * z)).congr fun n => ?_
    rw [hcoeff_Azw2 n]
    push_cast
    rw [pow_succ]
    ring
  have hAzw2 : (A : ℂ) * z * (wFun A B z) ^ 2 =
      ∑' n : ℕ, ((PowerSeries.coeff n (C A * X * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
    rw [hw2_eval, ← tsum_mul_left, hAzw2_sum.tsum_eq_zero_add]
    have h0 : PowerSeries.coeff 0 (C A * X * (wSeries A B) ^ 2) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    rw [h0]; simp only [Int.cast_zero, zero_mul, zero_add]
    congr 1; ext n
    rw [hcoeff_Azw2 n]
    push_cast
    rw [pow_succ]
    ring
  have hBw3_sum : Summable fun n : ℕ =>
      ((PowerSeries.coeff n (C B * (wSeries A B) ^ 3) : ℤ) : ℂ) * z ^ n := by
    refine (hw3_norm.of_norm.mul_left (B : ℂ)).congr fun n => ?_
    rw [PowerSeries.coeff_C_mul]
    push_cast
    ring
  have hBw3 : (B : ℂ) * (wFun A B z) ^ 3 =
      ∑' n : ℕ, ((PowerSeries.coeff n (C B * (wSeries A B) ^ 3) : ℤ) : ℂ) * z ^ n := by
    rw [hw3_eval, ← tsum_mul_left]
    congr 1; ext n
    rw [PowerSeries.coeff_C_mul]
    push_cast
    ring
  rw [hX3, hAzw2, hBw3, ← hX3_sum.tsum_add hAzw2_sum, ← (hX3_sum.add hAzw2_sum).tsum_add hBw3_sum]
  unfold wFun
  congr 1; ext n
  have hcoeff := congrArg (PowerSeries.coeff n) (wSeries_eq A B)
  rw [coeff_wSeries] at hcoeff
  rw [hcoeff]
  simp only [map_add, Int.cast_add]
  ring

/-- Analytic denominator identity `(1 - 2 A z w(z) - 3 B w(z)²) * ω(z) = 1` on `Metric.ball 0 (rE A B)`. -/
theorem omegaDenom_mul_omegaFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    (1 - 2 * (A : ℂ) * z * wFun A B z - 3 * (B : ℂ) * (wFun A B z) ^ 2) * omegaFun A B z = 1 := by
  have hw_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n (wSeries A B) : ℤ) : ℂ) * z ^ n‖ := by
    simpa [coeff_wSeries] using summable_norm_wFun A B hz
  have hw2_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n ((wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖ := by
    simpa [sq] using summable_norm_mul_powerSeries (wSeries A B) (wSeries A B) z hw_norm hw_norm
  have hom_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℂ) * z ^ n‖ :=
    summable_norm_omegaFun A B hz
  have hdenom_norm : Summable fun n : ℕ => ‖((PowerSeries.coeff n (omegaDenom A B) : ℤ) : ℂ) * z ^ n‖ := by
    have h1 : Summable fun n : ℕ => ‖((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n‖ := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [PowerSeries.coeff_one, hn]
    have h2 : Summable fun n : ℕ => ‖((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n‖ := by
      rw [← summable_nat_add_iff 1]
      refine (hw_norm.mul_left ‖2 * (A : ℂ) * z‖).congr fun n => ?_
      have : (2 * C A * X * wSeries A B : PowerSeries ℤ) = C (2 * A) * (X * wSeries A B) := by
        simp [map_mul]; ring
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      push_cast
      rw [pow_succ, ← norm_mul]
      congr 1; ring
    have h3 : Summable fun n : ℕ => ‖((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖ := by
      refine (hw2_norm.mul_left ‖3 * (B : ℂ)‖).congr fun n => ?_
      have : (3 * C B * (wSeries A B) ^ 2 : PowerSeries ℤ) = C (3 * B) * (wSeries A B) ^ 2 := by
        simp [map_mul, mul_assoc]
      rw [this, PowerSeries.coeff_C_mul]
      push_cast
      rw [← norm_mul]
      congr 1; ring
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((h1.add h2).add h3)
    unfold omegaDenom
    simp only [map_sub, Int.cast_sub, sub_mul]
    calc ‖((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n -
            ((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n -
            ((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖
        ≤ ‖((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n -
            ((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n‖ +
          ‖((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖ := norm_sub_le _ _
      _ ≤ ‖((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n‖ +
          ‖((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n‖ +
          ‖((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n‖ := by
          gcongr; exact norm_sub_le _ _
  have hdenom_eval :
      1 - 2 * (A : ℂ) * z * wFun A B z - 3 * (B : ℂ) * (wFun A B z) ^ 2 =
        ∑' n : ℕ, ((PowerSeries.coeff n (omegaDenom A B) : ℤ) : ℂ) * z ^ n := by
    have hw2_eval : (wFun A B z) ^ 2 =
        ∑' n : ℕ, ((PowerSeries.coeff n ((wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
      simpa [wFun, coeff_wSeries, sq] using
        eval_mul_powerSeries (wSeries A B) (wSeries A B) z hw_norm hw_norm
    have h1 : (1 : ℂ) = ∑' n : ℕ, ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
    have h1_sum : Summable fun n : ℕ => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * z ^ n := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [PowerSeries.coeff_one, hn]
    have h2_sum : Summable fun n : ℕ =>
        ((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n := by
      rw [← summable_nat_add_iff 1]
      refine (hw_norm.of_norm.mul_left (2 * (A : ℂ) * z)).congr fun n => ?_
      have : (2 * C A * X * wSeries A B : PowerSeries ℤ) = C (2 * A) * (X * wSeries A B) := by
        simp [map_mul]; ring
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      push_cast; rw [pow_succ]; ring
    have h2 : 2 * (A : ℂ) * z * wFun A B z =
        ∑' n : ℕ, ((PowerSeries.coeff n (2 * C A * X * wSeries A B) : ℤ) : ℂ) * z ^ n := by
      unfold wFun
      rw [← tsum_mul_left, h2_sum.tsum_eq_zero_add]
      have h0 : PowerSeries.coeff 0 (2 * C A * X * wSeries A B) = 0 := by
        have : (2 * C A * X * wSeries A B : PowerSeries ℤ) = C (2 * A) * (X * wSeries A B) := by
          simp [map_mul]; ring
        rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
      rw [h0]; simp only [Int.cast_zero, zero_mul, zero_add]
      congr 1; ext n
      have : (2 * C A * X * wSeries A B : PowerSeries ℤ) = C (2 * A) * (X * wSeries A B) := by
        simp [map_mul]; ring
      rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_wSeries]
      push_cast; rw [pow_succ]; ring
    have h3_sum : Summable fun n : ℕ =>
        ((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
      refine (hw2_norm.of_norm.mul_left (3 * (B : ℂ))).congr fun n => ?_
      have : (3 * C B * (wSeries A B) ^ 2 : PowerSeries ℤ) = C (3 * B) * (wSeries A B) ^ 2 := by
        simp [map_mul, mul_assoc]
      rw [this, PowerSeries.coeff_C_mul]
      push_cast; ring
    have h3 : 3 * (B : ℂ) * (wFun A B z) ^ 2 =
        ∑' n : ℕ, ((PowerSeries.coeff n (3 * C B * (wSeries A B) ^ 2) : ℤ) : ℂ) * z ^ n := by
      rw [hw2_eval, ← tsum_mul_left]
      congr 1; ext n
      have : (3 * C B * (wSeries A B) ^ 2 : PowerSeries ℤ) = C (3 * B) * (wSeries A B) ^ 2 := by
        simp [map_mul, mul_assoc]
      rw [this, PowerSeries.coeff_C_mul]
      push_cast; ring
    rw [h1, h2, h3, ← h1_sum.tsum_sub h2_sum, ← (h1_sum.sub h2_sum).tsum_sub h3_sum]
    congr 1; ext n
    unfold omegaDenom
    simp only [map_sub, Int.cast_sub]
    ring
  rw [hdenom_eval]
  unfold omegaFun
  rw [eval_mul_powerSeries (omegaDenom A B) (omegaSeries A B) z hdenom_norm hom_norm,
    omegaDenom_mul_omegaSeries]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma omegaDenom_ne_zero (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    1 - 2 * (A : ℂ) * z * wFun A B z - 3 * (B : ℂ) * (wFun A B z) ^ 2 ≠ 0 := by
  intro h0
  have h := omegaDenom_mul_omegaFun A B hz
  rw [h0, zero_mul] at h
  exact zero_ne_one h

lemma omegaFun_eq_inv (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    omegaFun A B z = 1 / (1 - 2 * (A : ℂ) * z * wFun A B z - 3 * (B : ℂ) * (wFun A B z) ^ 2) := by
  have h := omegaDenom_mul_omegaFun A B hz
  exact eq_one_div_of_mul_eq_one_right h

/-- Term-by-term derivative of `ellFun A B` equals `omegaFun A B` on `Metric.ball 0 (rE A B)`. -/
theorem hasDerivAt_ellFun_omegaFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    HasDerivAt (ellFun A B) (omegaFun A B z) z := by
  have hfp := hasFPowerSeriesOnBall_ellFun A B
  have hzf : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (rE A B)) := by
    rwa [Metric.eball_ofReal]
  have hderiv_val : HasDerivAt (ellFun A B) (deriv (ellFun A B) z) z :=
    (hfp.analyticOnNhd z hzf).differentiableAt.hasDerivAt
  have hderiv_fp : HasFPowerSeriesOnBall (deriv (ellFun A B))
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℂ))
      0 (ENNReal.ofReal (rE A B)) := by
    have := hfp.fderiv
    convert! (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall this
    ext n
    simp [coeff_ellSeries_succ]
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hne]
  have hsum := hderiv_fp.hasSum (by simpa [zero_add] using hzf)
  have heq : deriv (ellFun A B) z = omegaFun A B z := by
    unfold omegaFun
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, mul_comm] using hsum.tsum_eq.symm
  rwa [heq] at hderiv_val

/-- Lemma 2.1(b,c) analytic derivative:
    `d/dz ℓ(z) = 1 / (1 - 2 A z w(z) - 3 B w(z)²)` on `Metric.ball 0 (rE A B)`. -/
theorem hasDerivAt_ellFun (A B : ℤ) {z : ℂ} (hz : z ∈ Metric.ball 0 (rE A B)) :
    HasDerivAt (ellFun A B)
      (1 / (1 - 2 * (A : ℂ) * z * wFun A B z - 3 * (B : ℂ) * (wFun A B z) ^ 2)) z := by
  rw [← omegaFun_eq_inv A B hz]
  exact hasDerivAt_ellFun_omegaFun A B hz

/-! ### Section 4: Truncated Logarithm Remainder Bound (Section 6.1, eq. (6.3)) -/

/-- Tail of the formal elliptic logarithm beyond degree `N`:
    `τ_N(z) = - ∑_{n ≥ 0} coeff (n + N + 1) (ellSeries A B) * z^(n + N + 1)`. -/
noncomputable def tauFun (A B : ℤ) (N : ℕ) (z : ℂ) : ℂ :=
  - ∑' n : ℕ, ((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)

/-- Section 6.1, eq. (6.3): Exponential remainder bound on `tauFun A B N z`
    for `‖z‖ ≤ ρ₀ = min (1/2) (min (r_E'/4) ((r_E'/2) * exp (-ν / κ₀)))`. -/
theorem norm_tauFun_le (A B : ℤ) (N : ℕ) {C_ell r_E' ν κ₀ w_i : ℝ}
    (hC : 1 ≤ C_ell) (hr : 0 < r_E')
    (hcoeff : ∀ k : ℕ, |((PowerSeries.coeff k (ellSeries A B) : ℚ) : ℝ)| ≤ C_ell / r_E' ^ k)
    (hν : 0 ≤ ν) (hκ : 0 < κ₀) (hN : κ₀ * w_i < (N : ℝ) + 1)
    {z : ℂ}
    (hz : ‖z‖ ≤ min (1 / 2) (min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / κ₀)))) :
    ‖tauFun A B N z‖ ≤ 2 * C_ell * Real.exp (-ν * w_i) := by
  unfold tauFun
  rw [norm_neg]
  have hz_r4 : ‖z‖ ≤ r_E' / 4 := (hz.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hz_exp : ‖z‖ ≤ (r_E' / 2) * Real.exp (-ν / κ₀) :=
    (hz.trans (min_le_right _ _)).trans (min_le_right _ _)
  set q : ℝ := ‖z‖ / r_E'
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have hq_lt_one : q < 1 := by linarith
  have hq_exp : q ≤ Real.exp (-ν / κ₀) := by
    rw [div_le_iff₀ hr]
    have hexp_pos : 0 < Real.exp (-ν / κ₀) := Real.exp_pos _
    nlinarith
  have hgeom : Summable fun n : ℕ => C_ell * q ^ (N + 1) * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq_lt_one).mul_left (C_ell * q ^ (N + 1))
  have hle_term : ∀ n : ℕ,
      ‖((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖ ≤
        C_ell * q ^ (N + 1) * q ^ n := by
    intro n
    rw [norm_mul, Complex.norm_ratCast, norm_pow]
    have hc := hcoeff (n + N + 1)
    calc |((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℝ)| * ‖z‖ ^ (n + N + 1)
        ≤ (C_ell / r_E' ^ (n + N + 1)) * ‖z‖ ^ (n + N + 1) := by gcongr
      _ = C_ell * (‖z‖ / r_E') ^ (n + N + 1) := by rw [div_pow]; ring
      _ = C_ell * q ^ (N + 1) * q ^ n := by
          have : n + N + 1 = (N + 1) + n := by omega
          rw [this, pow_add]; ring
  have hnorm_sum : Summable fun n : ℕ =>
      ‖((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hgeom
  have htsum_le :
      ‖∑' n : ℕ, ((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖ ≤
        C_ell * q ^ (N + 1) * (1 - q)⁻¹ := by
    calc ‖∑' n : ℕ, ((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖
        ≤ ∑' n : ℕ,
            ‖((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, C_ell * q ^ (N + 1) * q ^ n :=
          hnorm_sum.tsum_le_tsum hle_term hgeom
      _ = C_ell * q ^ (N + 1) * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = C_ell * q ^ (N + 1) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq_lt_one]
  have hinv_le : (1 - q)⁻¹ ≤ 2 := by
    have : (1 / 2 : ℝ) ≤ 1 - q := by linarith
    calc (1 - q)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ = 2 := by norm_num
  have hpow_exp : q ^ (N + 1) ≤ Real.exp (-ν * w_i) := by
    calc q ^ (N + 1) ≤ (Real.exp (-ν / κ₀)) ^ (N + 1) := pow_le_pow_left₀ hq0 hq_exp (N + 1)
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * (-ν / κ₀)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-ν * w_i) := by
          apply Real.exp_le_exp.mpr
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have h1 : κ₀ * w_i ≤ (N : ℝ) + 1 := hN.le
          have h2 : ν * (κ₀ * w_i) ≤ ν * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hν
          rw [show ((N : ℝ) + 1) * (-ν / κ₀) = -(ν * ((N : ℝ) + 1)) / κ₀ by ring]
          rw [div_le_iff₀ hκ]
          linarith
  have hC0 : 0 ≤ C_ell := by linarith
  calc ‖∑' n : ℕ, ((PowerSeries.coeff (n + N + 1) (ellSeries A B) : ℚ) : ℂ) * z ^ (n + N + 1)‖
      ≤ C_ell * q ^ (N + 1) * (1 - q)⁻¹ := htsum_le
    _ ≤ C_ell * Real.exp (-ν * w_i) * 2 := by gcongr
    _ = 2 * C_ell * Real.exp (-ν * w_i) := by ring

/-- Concrete specialization of `norm_tauFun_le` at `r_E' = rE A B` for any `C_ell ≥ 1`. -/
theorem norm_tauFun_le_of_rE (A B : ℤ) (N : ℕ) {C_ell ν κ₀ w_i : ℝ}
    (hC : 1 ≤ C_ell) (hν : 0 ≤ ν) (hκ : 0 < κ₀) (hN : κ₀ * w_i < (N : ℝ) + 1)
    {z : ℂ}
    (hz : ‖z‖ ≤ min (1 / 2) (min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / κ₀)))) :
    ‖tauFun A B N z‖ ≤ 2 * C_ell * Real.exp (-ν * w_i) := by
  refine norm_tauFun_le A B N hC (rE_pos A B) (fun k => ?_) hν hκ hN hz
  have h1 := abs_coeff_ellSeries_le A B k
  have h2 : ellMajorant A B ≤ 1 / rE A B := by
    unfold rE
    have hM := ellMajorant_pos A B
    rw [one_div_one_div]
    linarith
  have hrpos : 0 ≤ rE A B ^ k := pow_nonneg (rE_pos A B).le k
  calc |((PowerSeries.coeff k (ellSeries A B) : ℚ) : ℝ)|
      ≤ (ellMajorant A B) ^ k := h1
    _ ≤ (1 / rE A B) ^ k := pow_le_pow_left₀ (ellMajorant_pos A B).le h2 k
    _ = 1 / (rE A B) ^ k := by rw [one_div_pow]
    _ ≤ C_ell / (rE A B) ^ k := by gcongr

/-! ### Section 5: Complex Uniformization Bridge `exp_E(ℓ(z)) = R(z)` (Lemma 2.1(c)) -/

section Uniformization

variable (L : PeriodPair)

/-- Analytic regular part of `w² ℘(w)` near `w = 0`: `fP(w) = 1 + w² ℘_{L - 0}(w)`. -/
private noncomputable def fP (w : ℂ) : ℂ :=
  1 + w ^ 2 * L.weierstrassPExcept 0 w

/-- Analytic regular part of `-w³ ℘'(w) / 2` near `w = 0`: `fQ(w) = 1 - (w³ / 2) ℘'_{L - 0}(w)`. -/
private noncomputable def fQ (w : ℂ) : ℂ :=
  1 - (w ^ 3 / 2) * L.derivWeierstrassPExcept 0 w

/-- Local formal-group coordinate `z(w) = -2 ℘(w) / ℘'(w) = w fP(w) / fQ(w)` near `w = 0`. -/
private noncomputable def zCoord (w : ℂ) : ℂ :=
  w * fP L w / fQ L w

/-- Local formal-group coordinate `w₀(w) = -2 / ℘'(w) = w³ / fQ(w)` near `w = 0`. -/
private noncomputable def wCoord (w : ℂ) : ℂ :=
  w ^ 3 / fQ L w

private lemma fP_zero : fP L 0 = 1 := by simp [fP]
private lemma fQ_zero : fQ L 0 = 1 := by simp [fQ]
private lemma zCoord_zero : zCoord L 0 = 0 := by simp [zCoord, fQ_zero]
private lemma wCoord_zero : wCoord L 0 = 0 := by simp [wCoord, fQ_zero]

private lemma analyticAt_fP : AnalyticAt ℂ (fP L) 0 := by
  unfold fP
  fun_prop

private lemma analyticAt_fQ : AnalyticAt ℂ (fQ L) 0 := by
  unfold fQ
  fun_prop

private lemma analyticAt_zCoord : AnalyticAt ℂ (zCoord L) 0 := by
  unfold zCoord
  exact (analyticAt_id.mul (analyticAt_fP L)).div (analyticAt_fQ L) (by simp [fQ_zero])

private lemma analyticAt_wCoord : AnalyticAt ℂ (wCoord L) 0 := by
  unfold wCoord
  exact (analyticAt_id.pow 3).div (analyticAt_fQ L) (by simp [fQ_zero])

private lemma weierstrassP_eq_fP_div {w : ℂ} (hw : w ≠ 0) :
    L.weierstrassP w = fP L w / w ^ 2 := by
  have h := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ w
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    sub_zero] at h
  rw [← h, fP]
  field_simp [hw]
  ring

private lemma derivWeierstrassP_eq_fQ_div {w : ℂ} (hw : w ≠ 0) :
    L.derivWeierstrassP w = -2 * fQ L w / w ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub ⟨0, L.lattice.zero_mem⟩ w
  simp only [sub_zero] at h
  rw [← h, fQ]
  field_simp [hw]
  ring

private lemma zCoord_div_wCoord {w : ℂ} (hw : w ≠ 0) (hfQ : fQ L w ≠ 0) :
    zCoord L w / wCoord L w = L.weierstrassP w := by
  rw [weierstrassP_eq_fP_div L hw, zCoord, wCoord]
  field_simp [hw, hfQ]

private lemma neg_one_div_wCoord {w : ℂ} (hw : w ≠ 0) (hfQ : fQ L w ≠ 0) :
    -1 / wCoord L w = L.derivWeierstrassP w / 2 := by
  rw [derivWeierstrassP_eq_fQ_div L hw, wCoord]
  field_simp [hw, hfQ]

private lemma hasDerivAt_zCoord_zero : HasDerivAt (zCoord L) 1 0 := by
  have hdiv : AnalyticAt ℂ (fun w => fP L w / fQ L w) 0 :=
    (analyticAt_fP L).div (analyticAt_fQ L) (by simp [fQ_zero])
  have hmul : HasDerivAt (fun w => w * (fP L w / fQ L w))
      (1 * (fP L 0 / fQ L 0) + 0 * deriv (fun w => fP L w / fQ L w) 0) 0 :=
    (hasDerivAt_id 0).mul hdiv.differentiableAt.hasDerivAt
  simp only [fP_zero, fQ_zero, div_one, mul_one, zero_mul, add_zero] at hmul
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [zCoord, mul_div_assoc])

private lemma hasDerivAt_weierstrassP {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP w) w := by
  have h0_mem : (L.lattice \ {0} : Set ℂ)ᶜ ∈ 𝓝 w :=
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp [hw])
  have hw0 : w ≠ 0 := fun h => hw (h ▸ L.lattice.zero_mem)
  have heq : L.weierstrassP =ᶠ[𝓝 w] fun u => L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
    filter_upwards [eventually_ne_nhds hw0] with u hu
    have h := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      sub_zero] at h
    exact h.symm
  have hd_exc : HasDerivAt (L.weierstrassPExcept 0) (L.derivWeierstrassPExcept 0 w) w := by
    have hd := (L.differentiableOn_weierstrassPExcept 0).differentiableAt h0_mem |>.hasDerivAt
    rwa [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 (by simp [hw])] at hd
  have hd_inv : HasDerivAt (fun u : ℂ => 1 / u ^ 2) (-2 / w ^ 3) w := by
    have h1 : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w ^ (2 - 1)) w := hasDerivAt_pow 2 w
    have h2 := h1.inv (pow_ne_zero 2 hw0)
    have hval : -(2 * w ^ (2 - 1)) / (w ^ 2) ^ 2 = -2 / w ^ 3 := by
      field_simp [hw0]; ring
    rw [hval] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [one_div])
  have hsum := (hd_exc.add hd_inv).congr_of_eventuallyEq heq
  have hsub := L.derivWeierstrassPExcept_sub ⟨0, L.lattice.zero_mem⟩ w
  simp only [sub_zero] at hsub
  rwa [show L.derivWeierstrassPExcept 0 w + -2 / w ^ 3 = L.derivWeierstrassP w by
    rw [← hsub]; ring] at hsum

/-- Lemma 2.1(c): Complex uniformization bridge `exp_E(ℓ(z)) = R(z)` on a punctured ball
    `0 < ‖z‖ < r` for any period lattice `L` with `L.g₂ = -4 A` and `L.g₃ = -4 B`. -/
theorem uniformization_bridge (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rE A B ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
        ellFun A B z ∉ L.lattice ∧
        L.weierstrassP (ellFun A B z) = z / wFun A B z ∧
        L.derivWeierstrassP (ellFun A B z) / 2 = -1 / wFun A B z := by
  -- Step 1: Collect neighborhood conditions at `w = 0`
  have hlat : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → w ∉ L.lattice := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw hne
    intro hmem
    exact hw ⟨hmem, hne⟩
  have hfQ_ne : ∀ᶠ w in 𝓝 (0 : ℂ), fQ L w ≠ 0 :=
    (analyticAt_fQ L).continuousAt.eventually_ne (by simp [fQ_zero])
  have hz_ball : ∀ᶠ w in 𝓝 (0 : ℂ), zCoord L w ∈ Metric.ball 0 (rE A B) := by
    have hcont : ContinuousAt (zCoord L) 0 := (analyticAt_zCoord L).continuousAt
    exact hcont.eventually (Metric.isOpen_ball.mem_nhds (by simp [zCoord_zero, rE_pos]))
  have hz_diff : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (zCoord L) w :=
    (analyticAt_zCoord L).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hw_diff : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (wCoord L) w :=
    (analyticAt_wCoord L).eventually_analyticAt.mono fun _ h => h.differentiableAt
  -- Step 2: Algebraic identity `wCoord w = (zCoord w)^3 + A * zCoord w * (wCoord w)^2 + B * (wCoord w)^3`
  have hwCoord_eq : ∀ᶠ w in 𝓝 (0 : ℂ),
      wCoord L w = (zCoord L w) ^ 3 + (A : ℂ) * zCoord L w * (wCoord L w) ^ 2 +
        (B : ℂ) * (wCoord L w) ^ 3 := by
    filter_upwards [hlat, hfQ_ne] with w hw_lat hfQ
    by_cases hw0 : w = 0
    · subst hw0; simp [wCoord_zero, zCoord_zero]
    · have hsq := L.derivWeierstrassP_sq w (hw_lat hw0)
      rw [hg₂, hg₃] at hsq
      have hshort : (L.derivWeierstrassP w / 2) ^ 2 =
          (L.weierstrassP w) ^ 3 + (A : ℂ) * L.weierstrassP w + (B : ℂ) := by
        linear_combination hsq / 4
      rw [← neg_one_div_wCoord L hw0 hfQ, ← zCoord_div_wCoord L hw0 hfQ] at hshort
      have hwC_ne : wCoord L w ≠ 0 := by
        unfold wCoord
        exact div_ne_zero (pow_ne_zero 3 hw0) hfQ
      have hmul := congrArg (fun t => t * (wCoord L w) ^ 3) hshort
      field_simp [hwC_ne] at hmul
      linear_combination hmul
  -- Step 3: Deduce `wCoord L w = wFun A B (zCoord L w)` near `0` by algebraic subtraction
  have hfactor_ne : ∀ᶠ w in 𝓝 (0 : ℂ),
      1 - (A : ℂ) * zCoord L w * (wCoord L w + wFun A B (zCoord L w)) -
        (B : ℂ) * ((wCoord L w) ^ 2 + wCoord L w * wFun A B (zCoord L w) +
          (wFun A B (zCoord L w)) ^ 2) ≠ 0 := by
    have hcont_wFun : ContinuousAt (fun w => wFun A B (zCoord L w)) 0 := by
      have hw0 : ContinuousAt (wFun A B) (zCoord L 0) := by
        rw [zCoord_zero]
        exact (analyticOnNhd_wFun A B 0 (Metric.mem_ball_self (rE_pos A B))).continuousAt
      exact hw0.comp (analyticAt_zCoord L).continuousAt
    have hcont_fac : ContinuousAt (fun w =>
        1 - (A : ℂ) * zCoord L w * (wCoord L w + wFun A B (zCoord L w)) -
          (B : ℂ) * ((wCoord L w) ^ 2 + wCoord L w * wFun A B (zCoord L w) +
            (wFun A B (zCoord L w)) ^ 2)) 0 := by
      have h1 := (analyticAt_zCoord L).continuousAt
      have h2 := (analyticAt_wCoord L).continuousAt
      fun_prop
    exact hcont_fac.eventually_ne (by simp [zCoord_zero, wCoord_zero, wFun_zero])
  have hwCoord_eq_wFun : ∀ᶠ w in 𝓝 (0 : ℂ), wCoord L w = wFun A B (zCoord L w) := by
    filter_upwards [hwCoord_eq, hz_ball, hfactor_ne] with w hwC hzB hfac
    have hwF := wFun_eq A B hzB
    have hdiff_eq : (wCoord L w - wFun A B (zCoord L w)) *
        (1 - (A : ℂ) * zCoord L w * (wCoord L w + wFun A B (zCoord L w)) -
          (B : ℂ) * ((wCoord L w) ^ 2 + wCoord L w * wFun A B (zCoord L w) +
            (wFun A B (zCoord L w)) ^ 2)) = 0 := by
      linear_combination hwC - hwF
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_right hfac)
  -- Step 4: Choose a ball `Metric.ball 0 δ` where all these hold
  have hall : ∀ᶠ w in 𝓝 (0 : ℂ),
      (w ≠ 0 → w ∉ L.lattice) ∧
      fQ L w ≠ 0 ∧
      zCoord L w ∈ Metric.ball 0 (rE A B) ∧
      DifferentiableAt ℂ (zCoord L) w ∧
      DifferentiableAt ℂ (wCoord L) w ∧
      wCoord L w = wFun A B (zCoord L w) ∧
      wCoord L w = (zCoord L w) ^ 3 + (A : ℂ) * zCoord L w * (wCoord L w) ^ 2 +
        (B : ℂ) * (wCoord L w) ^ 3 :=
    hlat.and (hfQ_ne.and (hz_ball.and (hz_diff.and (hw_diff.and (hwCoord_eq_wFun.and hwCoord_eq)))))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hall
  -- Step 5: Prove `HasDerivAt (fun w => ellFun A B (zCoord L w)) 1 w` on `Metric.ball 0 δ`
  have hderiv_comp : ∀ w ∈ Metric.ball (0 : ℂ) δ,
      HasDerivAt (fun u => ellFun A B (zCoord L u)) 1 w := by
    intro w hw
    obtain ⟨hw_lat, hfQ, hzB, hzD, hwD, hwCF, hwC_eq⟩ := hδ w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hd_ell : HasDerivAt (ellFun A B) 1 (zCoord L 0) := by
        rw [zCoord_zero]
        have h := hasDerivAt_ellFun_omegaFun A B (Metric.mem_ball_self (rE_pos A B))
        rwa [omegaFun_zero] at h
      have hcomp := hd_ell.comp 0 (hasDerivAt_zCoord_zero L)
      rw [mul_one] at hcomp
      exact hcomp
    · -- Compute `deriv (zCoord L) w = 1 - 2 A z w₀ - 3 B w₀²`
      have hwC_ne : wCoord L w ≠ 0 := by
        unfold wCoord
        exact div_ne_zero (pow_ne_zero 3 hw0) hfQ
      -- Differentiate `zCoord / wCoord = weierstrassP` at `w`
      have heq_P : (fun u => zCoord L u / wCoord L u) =ᶠ[𝓝 w] L.weierstrassP := by
        have hball_nhds : Metric.ball (0 : ℂ) δ ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
        filter_upwards [hball_nhds, eventually_ne_nhds hw0] with u hu hu0
        exact zCoord_div_wCoord L hu0 (hδ u hu).2.1
      have hd_quot : HasDerivAt (fun u => zCoord L u / wCoord L u)
          ((deriv (zCoord L) w * wCoord L w - zCoord L w * deriv (wCoord L) w) / (wCoord L w) ^ 2) w :=
        hzD.hasDerivAt.div hwD.hasDerivAt hwC_ne
      have hd_P : HasDerivAt (fun u => zCoord L u / wCoord L u) (L.derivWeierstrassP w) w :=
        (hasDerivAt_weierstrassP L (hw_lat hw0)).congr_of_eventuallyEq heq_P
      have hquot_eq : (deriv (zCoord L) w * wCoord L w - zCoord L w * deriv (wCoord L) w) /
          (wCoord L w) ^ 2 = -2 / wCoord L w := by
        have h1 := hd_quot.unique hd_P
        have h2 := neg_one_div_wCoord L hw0 hfQ
        have h3 : L.derivWeierstrassP w = -2 / wCoord L w := by
          linear_combination -2 * h2
        rw [h3] at h1
        exact h1
      have hrel1 : deriv (zCoord L) w * wCoord L w - zCoord L w * deriv (wCoord L) w =
          -2 * wCoord L w := by
        field_simp [hwC_ne] at hquot_eq
        linear_combination hquot_eq
      -- Differentiate `wCoord = zCoord^3 + A * zCoord * wCoord^2 + B * wCoord^3` at `w`
      have heq_alg : (fun u =>
          (zCoord L u) ^ 3 + (A : ℂ) * zCoord L u * (wCoord L u) ^ 2 +
            (B : ℂ) * (wCoord L u) ^ 3) =ᶠ[𝓝 w] wCoord L := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        exact (hδ u hu).2.2.2.2.2.2.symm
      have hd_rhs : HasDerivAt (fun u =>
          (zCoord L u) ^ 3 + (A : ℂ) * zCoord L u * (wCoord L u) ^ 2 +
            (B : ℂ) * (wCoord L u) ^ 3)
          (3 * (zCoord L w) ^ 2 * deriv (zCoord L) w +
            ((A : ℂ) * deriv (zCoord L) w * (wCoord L w) ^ 2 +
              (A : ℂ) * zCoord L w * (2 * (wCoord L w) ^ 1 * deriv (wCoord L) w)) +
            (B : ℂ) * (3 * (wCoord L w) ^ 2 * deriv (wCoord L) w)) w := by
        have h1 : HasDerivAt (fun u => (zCoord L u) ^ 3)
            (3 * (zCoord L w) ^ 2 * deriv (zCoord L) w) w := by
          simpa using hzD.hasDerivAt.fun_pow 3
        have h2 : HasDerivAt (fun u => (A : ℂ) * zCoord L u * (wCoord L u) ^ 2)
            ((A : ℂ) * deriv (zCoord L) w * (wCoord L w) ^ 2 +
              (A : ℂ) * zCoord L w * (2 * (wCoord L w) ^ 1 * deriv (wCoord L) w)) w := by
          exact (hzD.hasDerivAt.const_mul (A : ℂ)).mul (hwD.hasDerivAt.fun_pow 2)
        have h3 : HasDerivAt (fun u => (B : ℂ) * (wCoord L u) ^ 3)
            ((B : ℂ) * (3 * (wCoord L w) ^ 2 * deriv (wCoord L) w)) w := by
          simpa using (hwD.hasDerivAt.fun_pow 3).const_mul (B : ℂ)
        exact (h1.add h2).add h3
      have hrel2 : deriv (wCoord L) w *
          (1 - 2 * (A : ℂ) * zCoord L w * wCoord L w - 3 * (B : ℂ) * (wCoord L w) ^ 2) =
          deriv (zCoord L) w * (3 * (zCoord L w) ^ 2 + (A : ℂ) * (wCoord L w) ^ 2) := by
        have huniq := (hwD.hasDerivAt.congr_of_eventuallyEq heq_alg).unique hd_rhs
        linear_combination huniq
      set D : ℂ := 1 - 2 * (A : ℂ) * zCoord L w * wCoord L w - 3 * (B : ℂ) * (wCoord L w) ^ 2
      have hD_cancel : (-2 * wCoord L w) * (deriv (zCoord L) w - D) = 0 := by
        linear_combination
          D * hrel1 + zCoord L w * hrel2 - 3 * deriv (zCoord L) w * hwC_eq
      have hne_2w : -2 * wCoord L w ≠ 0 := mul_ne_zero (by norm_num) hwC_ne
      have hdz : deriv (zCoord L) w = D :=
        sub_eq_zero.mp ((mul_eq_zero.mp hD_cancel).resolve_left hne_2w)
      have hd_ell := hasDerivAt_ellFun A B hzB
      have hD_eq : 1 - 2 * (A : ℂ) * zCoord L w * wFun A B (zCoord L w) -
          3 * (B : ℂ) * (wFun A B (zCoord L w)) ^ 2 = D := by
        rw [← hwCF]
      have hD_ne : D ≠ 0 := by
        rw [← hD_eq]
        exact omegaDenom_ne_zero A B hzB
      have hcomp := hd_ell.comp w hzD.hasDerivAt
      rw [hD_eq, hdz] at hcomp
      have h1 : 1 / D * D = 1 := one_div_mul_cancel hD_ne
      rw [h1] at hcomp
      exact hcomp
  -- Step 6: Deduce `ellFun A B (zCoord L w) = w` on `Metric.ball 0 δ`
  have hinv_left : ∀ w ∈ Metric.ball (0 : ℂ) δ, ellFun A B (zCoord L w) = w := by
    have hconst : ∀ w ∈ Metric.ball (0 : ℂ) δ,
        (fun u => ellFun A B (zCoord L u) - u) w = (fun u => ellFun A B (zCoord L u) - u) 0 := by
      intro w hw
      refine (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun u => ellFun A B (zCoord L u) - u) ?_ ?_ hw
        (Metric.mem_ball_self hδpos)
      · intro u hu
        exact ((hderiv_comp u hu).sub (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hd : HasDerivAt (fun v => ellFun A B (zCoord L v) - v) 0 u := by
          simpa [sub_self] using (hderiv_comp u hu).fun_sub (hasDerivAt_id u)
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hu]
        simpa using hd.hasFDerivAt.fderiv
    intro w hw
    have h := hconst w hw
    simp only [zCoord_zero, ellFun_zero, sub_zero] at h
    exact sub_eq_zero.mp h
  -- Step 7: Use `HasStrictDerivAt.map_nhds_eq` on `zCoord L` at `0` to invert onto a ball `Metric.ball 0 r`
  have hstrict : HasStrictDerivAt (zCoord L) 1 0 :=
    (analyticAt_zCoord L).hasStrictDerivAt.congr_deriv
      ((analyticAt_zCoord L).hasStrictDerivAt.hasDerivAt.unique (hasDerivAt_zCoord_zero L))
  have hmap : Filter.map (zCoord L) (𝓝 0) = 𝓝 0 := by
    simpa [zCoord_zero] using hstrict.map_nhds_eq one_ne_zero
  have himage_mem : zCoord L '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]
    exact Filter.image_mem_map (Metric.ball_mem_nhds 0 hδpos)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := Metric.mem_nhds_iff.mp himage_mem
  refine ⟨min r₀ (rE A B), lt_min hr₀pos (rE_pos A B), min_le_right _ _, ?_⟩
  intro z hz0 hzr
  have hz_r0 : z ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hzr (min_le_left _ _)
  obtain ⟨w, hw_ball, hw_eq⟩ := hr₀ hz_r0
  have hw0 : w ≠ 0 := by
    intro h
    subst h
    rw [zCoord_zero] at hw_eq
    rw [← hw_eq, norm_zero] at hz0
    exact lt_irrefl 0 hz0
  obtain ⟨hw_lat, hfQ, _, _, _, hwCF, _⟩ := hδ w hw_ball
  have hell_eq : ellFun A B z = w := by
    rw [← hw_eq]
    exact hinv_left w hw_ball
  have hwFun_eq : wFun A B z = wCoord L w := by
    rw [← hw_eq]
    exact hwCF.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hell_eq]; exact hw_lat hw0
  · rw [hell_eq, hwFun_eq, ← hw_eq]
    exact (zCoord_div_wCoord L hw0 hfQ).symm
  · rw [hell_eq, hwFun_eq]
    exact (neg_one_div_wCoord L hw0 hfQ).symm

end Uniformization

end EllipticLog.FormalGroupAnalytic
