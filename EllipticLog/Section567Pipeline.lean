import EllipticLog.ParameterClosure
import EllipticLog.DirichletLower
import EllipticLog.ReductionToShortWeierstrass
import EllipticLog.MomentAsymptotic
import EllipticLog.ArithmeticLower
import EllipticLog.RowExpansionBridge
import EllipticLog.AnalyticDeterminant
import EllipticLog.TruncatedEvalMap
import Mathlib.Tactic

/-!
# Complete Sections 5 + 6 + 7 Contradiction Pipeline

This module assembles the complete Sections 5, 6, and 7 contradiction pipeline on top of our
verified modules (`ParameterClosure`, `DirichletLower`, `ReductionToShortWeierstrass`,
`MomentAsymptotic`, `ArithmeticLower`, `RowExpansionBridge`, `AnalyticDeterminant`, and
`TruncatedEvalMap`), with zero `sorry`, zero `axiom`, and zero `native_decide`:

1. **`exists_separated_approx_of_infinite`**: From the negation of the Diophantine bound
   `¬ ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|`, recursively extracts `m`
   rational approximations `p_i / q_i` (`q_i ≥ 2`) with `|u - p_i / q_i| ≤ q_i ^ (-ν)` and
   arbitrarily well-separated logarithmic weights `w_i = ⌈log q_i⌉₊`:
   `W_min ≤ w_0`, `w_0 ≤ w_1 ≤ … ≤ w_{m-1}`, and `T_i(w_0, …, w_{i-1}) < w_i` for any
   centre-independent threshold functions `T`.
2. **`NonCircularParams` & `HasSeparatedWeightContradictionData`**: Clean packaging of the
   Section 7 non-circular parameters from `ParameterClosure.parameter_closure` and the
   Sections 5–6 determinant bounds, together with bridge lemmas (`WH_prod_eq` and
   `step_bounds_of_arith_and_analytic`) invoking `ArithmeticLower.arith_lower_bound_unconditional`
   and `AnalyticDeterminant.analytic_upper_bound_assembled` directly.
3. **`diophantine_bound_of_pipeline`**: Combines `exists_separated_approx_of_infinite`,
   `ParameterClosure.parameter_closure`, `MomentAsymptotic.WH_tendsto`, and
   `MomentAsymptotic.MH_div_BA_tendsto` to derive the Diophantine bound
   `∀ ν > e + 1, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|`.
4. **`cm_conclusion_of_pipeline` & `general_conclusion_of_pipeline`** (plus their rational-scaling
   corollaries via `ReductionToShortWeierstrass.diophantine_bound_of_rat_mul`): Deduce the exact
   conclusion types of `Challenge.thm_cm` and `Challenge.thm_general` via
   `DirichletLower.conclude_cm_exponent` and `DirichletLower.conclude_general_exponent`.
-/

namespace EllipticLog.Section567Pipeline

open Finset BigOperators Filter Topology
open EllipticLog.SimplexAsymptotics

/-! ## Section 1: Extracting arbitrarily separated rational approximations -/

/-- From the negation of the Diophantine bound for `(u, ν)`, extract a single rational
approximation `p / q` with `q ≥ 2`, `|u - p / q| ≤ q ^ (-ν)`, and `W < ⌈log q⌉₊`. -/
private lemma exists_single_approx_gt {u ν : ℝ}
    (hinf : ¬ ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
      ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|)
    (W : ℕ) :
    ∃ (p : ℤ) (q : ℕ), 2 ≤ q ∧
      |u - (p : ℝ) / (q : ℝ)| ≤ ((q : ℝ)) ^ (-ν) ∧
      W < Nat.ceil (Real.log (q : ℝ)) := by
  let Q₀ : ℝ := max 2 (Real.exp (W : ℝ) + 1)
  have hQ₀_ge1 : 1 ≤ Q₀ := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)
  have hex : ∃ p q : ℤ, Q₀ ≤ (q : ℝ) ∧ |u - (p : ℝ) / (q : ℝ)| ≤ ((q : ℝ)) ^ (-ν) := by
    by_contra h
    push Not at h
    exact hinf ⟨Q₀, hQ₀_ge1, h⟩
  obtain ⟨p, q_int, hq_ge, happrox⟩ := hex
  have hq_ge2_real : (2 : ℝ) ≤ (q_int : ℝ) := le_trans (le_max_left _ _) hq_ge
  have hq_ge2_int : (2 : ℤ) ≤ q_int := by exact_mod_cast hq_ge2_real
  let q : ℕ := q_int.toNat
  have hq_cast_int : (q : ℤ) = q_int := Int.toNat_of_nonneg (by omega)
  have hq_cast_real : (q : ℝ) = (q_int : ℝ) := by exact_mod_cast hq_cast_int
  have hq2 : 2 ≤ q := by omega
  have hq_gt_exp : Real.exp (W : ℝ) < (q : ℝ) := by
    have h1 : Real.exp (W : ℝ) + 1 ≤ Q₀ := le_max_right _ _
    linarith
  have hW_lt_log : (W : ℝ) < Real.log (q : ℝ) := by
    rw [← Real.log_exp (W : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hq_gt_exp
  have hW_lt_ceil : W < Nat.ceil (Real.log (q : ℝ)) := by
    have h1 : (W : ℝ) < (Nat.ceil (Real.log (q : ℝ)) : ℝ) :=
      lt_of_lt_of_le hW_lt_log (Nat.le_ceil _)
    exact_mod_cast h1
  refine ⟨p, q, hq2, ?_, hW_lt_ceil⟩
  simpa only [hq_cast_real] using happrox

/-- **Theorem 1 (`exists_separated_approx_of_infinite`):**
If `|u - p / q| ≤ q ^ (-ν)` has arbitrarily large integer denominators `q` (i.e.,
`¬ ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|`), then for any `m : ℕ`, any threshold
`W_min : ℝ`, and any centre-independent threshold functions `T : ∀ i : Fin m, (Fin i.val → ℕ) → ℕ`,
there exist `p : Fin m → ℤ` and `q : Fin m → ℕ` (`q i ≥ 2`) with
`|u - p i / q i| ≤ (q i : ℝ) ^ (-ν)` such that `w i := ⌈log (q i)⌉₊` satisfies `W_min ≤ w 0`,
`w 0 ≤ w 1 ≤ … ≤ w (m - 1)`, and `T i (fun j => w ⟨j.val, _⟩) < w i` for all `i : Fin m`. -/
theorem exists_separated_approx_of_infinite {u ν : ℝ}
    (hinf : ¬ ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
      ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|)
    (m : ℕ) (W_min : ℝ)
    (T : ∀ i : Fin m, (Fin i.val → ℕ) → ℕ) :
    ∃ (p : Fin m → ℤ) (q : Fin m → ℕ),
      (∀ i : Fin m, 2 ≤ q i) ∧
      (∀ i : Fin m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) ∧
      (∀ hm : 0 < m, W_min ≤ (Nat.ceil (Real.log (q ⟨0, hm⟩ : ℝ)) : ℝ)) ∧
      (∀ i j : Fin m, i ≤ j →
        Nat.ceil (Real.log (q i : ℝ)) ≤ Nat.ceil (Real.log (q j : ℝ))) ∧
      (∀ i : Fin m,
        T i (fun j => Nat.ceil (Real.log (q ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) <
          Nat.ceil (Real.log (q i : ℝ))) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun hm => absurd hm (Nat.not_lt_zero _), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let T' : ∀ i : Fin k, (Fin i.val → ℕ) → ℕ := fun i => T i.castSucc
    obtain ⟨p', q', hq2', happrox', hw_min', hw_mono', hw_sep'⟩ := ih T'
    let w' : Fin k → ℕ := fun i => Nat.ceil (Real.log (q' i : ℝ))
    let W_target : ℕ := max (Nat.ceil W_min) (max (T (Fin.last k) w') (Finset.univ.sup w'))
    obtain ⟨pm, qm, hqm2, happrox_m, hwm_gt⟩ := exists_single_approx_gt hinf W_target
    let p : Fin (k + 1) → ℤ := Fin.snoc p' pm
    let q : Fin (k + 1) → ℕ := Fin.snoc q' qm
    have hq_last : q (Fin.last k) = qm := by simp [q]
    refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [q] using hqm2
      · intro j; simpa [q] using hq2' j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [p, q] using happrox_m
      · intro j; simpa [p, q] using happrox' j
    · intro _
      cases k with
      | zero =>
        have h0_eq : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
        rw [h0_eq, hq_last]
        have h1 : W_min ≤ (Nat.ceil W_min : ℝ) := Nat.le_ceil W_min
        have h2 : Nat.ceil W_min ≤ W_target := le_max_left _ _
        have h3 : (W_target : ℝ) < (Nat.ceil (Real.log (qm : ℝ)) : ℝ) := by exact_mod_cast hwm_gt
        have h2' : (Nat.ceil W_min : ℝ) ≤ (W_target : ℝ) := by exact_mod_cast h2
        linarith
      | succ k' =>
        have h0_eq : (⟨0, Nat.zero_lt_succ (k' + 1)⟩ : Fin (k' + 2)) =
            (⟨0, Nat.zero_lt_succ k'⟩ : Fin (k' + 1)).castSucc := rfl
        rw [h0_eq]
        simpa [q] using hw_min' (Nat.zero_lt_succ k')
    · intro i j
      refine Fin.lastCases ?_ ?_ j
      · refine Fin.lastCases ?_ ?_ i
        · intro _; exact le_rfl
        · intro i' _
          simp only [q, Fin.snoc_castSucc, Fin.snoc_last]
          have hle_sup : w' i' ≤ Finset.univ.sup w' :=
            Finset.le_sup (f := w') (Finset.mem_univ i')
          have hsup_le : Finset.univ.sup w' ≤ W_target :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          exact le_of_lt (lt_of_le_of_lt (le_trans hle_sup hsup_le) hwm_gt)
      · intro j'
        refine Fin.lastCases ?_ ?_ i
        · intro hij
          exfalso
          have hlt : j'.val < k := j'.isLt
          have hle : k ≤ j'.val := hij
          omega
        · intro i' hij
          simp only [q, Fin.snoc_castSucc]
          exact hw_mono' i' j' hij
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have harg : (fun j : Fin (Fin.last k).val =>
            Nat.ceil (Real.log ((q ⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩ : ℕ) : ℝ))) =
            w' := by
          ext j
          have hidx : (⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩ : Fin (k + 1)) = j.castSucc := rfl
          rw [hidx]
          simp [q, w']
        rw [harg, hq_last]
        have hT_le : T (Fin.last k) w' ≤ W_target :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact lt_of_le_of_lt hT_le hwm_gt
      · intro i'
        have harg : (fun j : Fin i'.castSucc.val =>
            Nat.ceil (Real.log ((q ⟨j.val, lt_trans j.isLt i'.castSucc.isLt⟩ : ℕ) : ℝ))) =
            (fun j : Fin i'.val =>
              Nat.ceil (Real.log ((q' ⟨j.val, lt_trans j.isLt i'.isLt⟩ : ℕ) : ℝ))) := by
          ext j
          have hq_eq : q ⟨j.val, lt_trans j.isLt i'.castSucc.isLt⟩ =
              q' ⟨j.val, lt_trans j.isLt i'.isLt⟩ := by
            simpa [q] using Fin.snoc_castSucc (α := fun _ => ℕ) qm q' ⟨j.val, lt_trans j.isLt i'.isLt⟩
          rw [hq_eq]
        rw [harg]
        simpa [q] using hw_sep' i'

/-! ## Section 2: Non-circular parameter packaging and Sections 5–6 bridge lemmas -/

/-- The unconditional Mathlib Chebyshev constant `Real.log 4 + 4` used in
`ArithmeticLower.arith_lower_bound_unconditional`. -/
noncomputable def C_cheb_uncond : ℝ := Real.log 4 + 4

lemma C_cheb_uncond_pos : 0 < C_cheb_uncond := by
  unfold C_cheb_uncond
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

/-- Bundled non-circular parameter tuple produced by `ParameterClosure.parameter_closure`
for `e ∈ {1, 2}` and `ν > e + 1`. -/
structure NonCircularParams (e : ℕ) (ν C_cheb C_tot r_E' : ℝ) (C_ε R_2 : ℕ → ℝ) where
  θ : ℚ
  A : ℚ
  η : ℝ
  κ₀ : ℚ
  ρ₀ : ℝ
  v₀ : ℕ
  C_w : ℕ
  m : ℕ
  L : ℕ
  K : ℕ
  w₀ : ℕ
  W_min : ℝ
  δ_W : ℝ
  hθ0 : 0 < (θ : ℝ)
  hθ1 : (θ : ℝ) < 1
  hθA : (θ : ℝ) < (A : ℝ)
  hA1 : (A : ℝ) < 1
  hη0 : 0 < η
  hη1 : η < 1
  hκ₀ : 0 < (κ₀ : ℝ)
  hρ₀_pos : 0 < ρ₀
  hρ₀_le_half : ρ₀ ≤ 1 / 2
  hρ₀_le_rE : ρ₀ ≤ r_E'
  hρ₀_tau : ρ₀ ≤ min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ)))
  hv₀_ge1 : 1 ≤ v₀
  hv₀_κ₀ : 1 / (θ : ℝ) < (v₀ : ℝ) * (κ₀ : ℝ)
  hCw_ge1 : 1 ≤ C_w
  hm_ge1 : 1 ≤ m
  hK_ge4 : 4 ≤ K
  hL_eq : L = gridL e v₀ C_w θ m
  hK_eq : K = gridK e v₀ C_w θ m
  hw₀_eq : w₀ = C_w * K ^ e
  hvol : (K : ℝ) * ((w₀ : ℝ) / (v₀ : ℝ)) * (θ : ℝ) ^ m ≤ 1 / 2
  hW_min_ge1 : 1 ≤ W_min
  hδ_W_pos : 0 < δ_W
  hstep6 : ∀ w₁ W_H : ℝ, W_min ≤ w₁ →
    |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| < δ_W →
    let E_err : ℝ := C_tot / (C_w : ℝ) + 2 * Real.log (1 / ρ₀) / (v₀ : ℝ) +
        Real.log (4 * C_ε K * R_2 K) / w₁
    E_err + max (-ν * ((1 - η) * (A : ℝ) - W_H))
      (-η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
        ((θ : ℝ) / (A : ℝ)) ^ m)
      < -(1 - W_H) - (κ₀ : ℝ) * C_cheb - (1 + C_cheb) / w₁

lemma NonCircularParams.hm_pos {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : 0 < P.m :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one P.hm_ge1

lemma NonCircularParams.hA_pos {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : 0 < (P.A : ℝ) :=
  lt_trans P.hθ0 P.hθA

lemma NonCircularParams.hv₀_pos {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : (0 : ℝ) < (P.v₀ : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hv₀_ge1

lemma NonCircularParams.hK_ge1 {e : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) : 1 ≤ P.K :=
  le_trans (by norm_num : 1 ≤ 4) P.hK_ge4

/-- Constructor packaging `ParameterClosure.parameter_closure` into `NonCircularParams`. -/
lemma exists_nonCircularParams (e : ℕ) (he : e = 1 ∨ e = 2) {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    {C_cheb C_tot r_E' : ℝ}
    (hC_cheb : 0 < C_cheb) (hC_tot : 0 < C_tot) (hr_E' : 0 < r_E')
    (C_ε R_2 : ℕ → ℝ) (hC_ε : ∀ k, 0 < C_ε k) (hR_2 : ∀ k, 1 ≤ R_2 k) :
    Nonempty (NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2) := by
  obtain ⟨θ, A, η, κ₀, ρ₀, v₀, C_w, m, L, K, w₀, W_min, δ_W,
    ⟨hθ0, hθ1⟩, ⟨hθA, hA1⟩, ⟨hη0, hη1⟩, hκ₀, ⟨hρ₀_pos, hρ₀_le_half, hρ₀_le_rE, hρ₀_tau⟩,
    ⟨hv₀_ge1, hv₀_κ₀⟩, hCw_ge1, ⟨hm_ge1, hK_ge4, hL_eq, hK_eq, hw₀_eq⟩,
    hvol, ⟨hW_min_ge1, hδ_W_pos⟩, hstep6⟩ :=
    parameter_closure e he hν hC_cheb hC_tot hr_E' C_ε R_2 hC_ε hR_2
  exact ⟨{
    θ := θ, A := A, η := η, κ₀ := κ₀, ρ₀ := ρ₀, v₀ := v₀, C_w := C_w, m := m, L := L,
    K := K, w₀ := w₀, W_min := W_min, δ_W := δ_W,
    hθ0 := hθ0, hθ1 := hθ1, hθA := hθA, hA1 := hA1, hη0 := hη0, hη1 := hη1,
    hκ₀ := hκ₀, hρ₀_pos := hρ₀_pos, hρ₀_le_half := hρ₀_le_half, hρ₀_le_rE := hρ₀_le_rE, hρ₀_tau := hρ₀_tau,
    hv₀_ge1 := hv₀_ge1, hv₀_κ₀ := hv₀_κ₀, hCw_ge1 := hCw_ge1, hm_ge1 := hm_ge1,
    hK_ge4 := hK_ge4, hL_eq := hL_eq, hK_eq := hK_eq, hw₀_eq := hw₀_eq, hvol := hvol,
    hW_min_ge1 := hW_min_ge1, hδ_W_pos := hδ_W_pos, hstep6 := hstep6
  }⟩

/-- Exact identity identifying the `Row = Fin K × I_V` average weight `W_H` of
`ArithmeticLower.arith_lower_bound_unconditional` with the simplex average weight `W_H`
of `MomentAsymptotic.WH_tendsto`. -/
lemma WH_prod_eq {m K : ℕ} (hK : 0 < K) (I_V : Finset (Fin (m + 1) → ℕ))
    (w : Fin m → ℝ) (H : ℝ) :
    (∑ r : Fin K × {p // p ∈ I_V}, ∑ i : Fin m, w i * (r.2.1 i.succ : ℝ)) /
        (((K * I_V.card : ℕ) : ℝ) * H) =
      (∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ)) / ((I_V.card : ℝ) * H) := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hsum :
      (∑ r : Fin K × {p // p ∈ I_V}, ∑ i : Fin m, w i * (r.2.1 i.succ : ℝ)) =
        (K : ℝ) * (∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    exact Finset.sum_coe_sort I_V (fun p => ∑ i : Fin m, w i * (p i.succ : ℝ))
  rw [hsum, Nat.cast_mul]
  rw [mul_assoc, mul_div_mul_left _ _ hK_ne]

/-- Direct bridge combining `ArithmeticLower.arith_lower_bound_unconditional` and
`AnalyticDeterminant.analytic_upper_bound_assembled` into the exact two-sided inequality on
`Real.log ‖Δ_H‖ / ((M_H : ℝ) * H)` consumed by the Section 7 contradiction pipeline. -/
theorem step_bounds_of_arith_and_analytic
    {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    {H A θ η ν κ₀ v₀ E_err ε C_Φ C_ξ C₁ M_max : ℝ}
    (hH : 0 < H) (hA : 0 < A) (hθ : 0 < θ) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hκ₀ : 0 ≤ κ₀) (hv₀ : 0 < v₀)
    (hC_Φ : 0 < C_Φ) (hC_ξ : 0 < C_ξ) (hC₁ : 0 < C₁) (hM_max : 0 < M_max)
    (w q : Fin m → ℝ)
    (hw1 : 1 ≤ w ⟨0, hm⟩)
    (hw_le : ∀ i : Fin m, w ⟨0, hm⟩ ≤ w i)
    (hq_pos : ∀ i : Fin m, 0 < q i)
    (hq_lower : ∀ i : Fin m, w i - 1 < Real.log (q i))
    (hq_upper : ∀ i : Fin m, Real.log (q i) ≤ w i)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, N i = ⌈κ₀ * w i⌉₊)
    (hw_pos : ∀ i : Fin m, 0 < w i)
    -- Simplex index sets
    (I_V := weightedSimplex (Fin.cons v₀ (fun i => w i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hw_pos i) hθ)) H)
    (B_A := weightedSimplex (fun i => w i / A) (fun i => div_pos (hw_pos i) hA) H)
    (hI_V_ne : I_V.Nonempty) (hB_A_ne : B_A.Nonempty)
    -- Arithmetic lower bound inputs
    {Col : Type*} [Fintype Col]
    (hCol : Fintype.card Col = K * I_V.card)
    (a : Col → Fin m → ℕ)
    (hα_bound : ∀ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ) ≤ H)
    (ha_bound : ∀ c : Col, ∑ i : Fin m, w i * (a c i : ℝ) ≤ H)
    (Δ_H : ℂ) (hΔ_ne : Δ_H ≠ 0)
    (hdet : 1 ≤ ‖Δ_H‖ *
      (∏ c : Col, ∏ i : Fin m, (q i * (Nat.lcmUpto (N i) : ℝ)) ^ (a c i)) /
      (∏ r : Fin K × {p // p ∈ I_V}, ∏ i : Fin m, (q i) ^ (r.2.1 i.succ)))
    -- Analytic upper bound inputs
    {ι : Type*} [DecidableEq ι]
    (Φ_mult : ℂ) (B_H : Matrix (Fin (K * I_V.card)) (Fin (K * I_V.card)) ℂ)
    (hΔ_eq : Δ_H = B_H.det * Φ_mult)
    (hΦ_bound : ‖Φ_mult‖ ≤ C_Φ)
    (S : Fin (K * I_V.card) → Finset ι)
    (ξ : (r : Fin (K * I_V.card)) → ι → ℂ)
    (v_mat : (r : Fin (K * I_V.card)) → ι → (Fin (K * I_V.card) → ℂ))
    (hB_rows : ∀ r j : Fin (K * I_V.card), B_H r j = ∑ s ∈ S r, ξ r s * v_mat r s j)
    (w_alpha : Fin (K * I_V.card) → ℝ)
    (halpha_nn : ∀ r : Fin (K * I_V.card), 0 ≤ w_alpha r)
    (hW_H_sum : ∑ r : Fin (K * I_V.card), w_alpha r =
      ((∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ)) / ((I_V.card : ℝ) * H)) *
        ((K * I_V.card : ℕ) : ℝ) * H)
    (w_tau : (Fin (K * I_V.card) → ι) → Fin (K * I_V.card) → ℝ)
    (htau_nn : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin (K * I_V.card), 0 ≤ w_tau f r)
    (hξ_bound : ∀ f ∈ Fintype.piFinset S,
      ‖∏ r : Fin (K * I_V.card), ξ r (f r)‖ ≤ C_ξ * Real.exp (-ν * ∑ r : Fin (K * I_V.card), w_tau f r))
    (β : (Fin (K * I_V.card) → ι) → Fin (K * I_V.card) → (Fin m → ℕ))
    (hβ_mem : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin (K * I_V.card),
      w_alpha r + w_tau f r ≤ A * H → β f r ∈ B_A)
    (γ : (Fin (K * I_V.card) → ι) → Fin (K * I_V.card) → ℕ → ℂ)
    (g : (Fin (K * I_V.card) → ι) → Fin (K * I_V.card) → ℕ → Fin (K * I_V.card) → ℂ)
    (hD_tsum : ∀ f ∈ Fintype.piFinset S, ∀ r j : Fin (K * I_V.card),
      v_mat r (f r) j = ∑' k : ℕ, γ f r k * g f r k j)
    (hD_bound : ∀ f ∈ Fintype.piFinset S, ∀ r : Fin (K * I_V.card), ∀ k : ℕ, ∀ j : Fin (K * I_V.card),
      ‖γ f r k‖ * ‖g f r k j‖ ≤ (C₁ * M_max) * (1 / 4 : ℝ) ^ k)
    (hD_eq_rows : ∀ f ∈ Fintype.piFinset S, ∀ k : Fin (K * I_V.card) → ℕ,
      ∀ r₁ r₂ : Fin (K * I_V.card),
        w_alpha r₁ + w_tau f r₁ ≤ A * H →
        w_alpha r₂ + w_tau f r₂ ≤ A * H →
        β f r₁ = β f r₂ → k r₁ = k r₂ →
        ∀ j : Fin (K * I_V.card), g f r₁ (k r₁) j = g f r₂ (k r₂) j)
    (hpref : Real.log (C_Φ * ((Fintype.piFinset S).card : ℝ) * C_ξ *
        (Nat.factorial (K * I_V.card) : ℝ) * (2 * C₁ * M_max) ^ (K * I_V.card)) /
        (((K * I_V.card : ℕ) : ℝ) * H) ≤ E_err + ε) :
    let M_H := K * I_V.card
    let W_H := (∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ)) / ((I_V.card : ℝ) * H)
    (-(1 - W_H) - κ₀ * C_cheb_uncond - (1 + C_cheb_uncond) / w ⟨0, hm⟩ ≤
      Real.log ‖Δ_H‖ / ((M_H : ℝ) * H)) ∧
    (Real.log ‖Δ_H‖ / ((M_H : ℝ) * H) ≤
      (E_err + ε) +
      max (-ν * ((1 - η) * A - W_H))
          (-Real.log 2 * (η ^ 2 * (M_H : ℝ) / (2 * (B_A.card : ℝ) * H) - 1 / (2 * H)))) := by
  intro M_H W_H
  have hI_V_pos : 0 < I_V.card := Finset.card_pos.mpr hI_V_ne
  have hMH_pos : 0 < M_H := Nat.mul_pos hK hI_V_pos
  have hMH_ge1 : 1 ≤ M_H := hMH_pos
  constructor
  · have hRow : Fintype.card (Fin K × {p // p ∈ I_V}) = M_H := by
      simp [M_H]
    have hnorm_ne : (‖Δ_H‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hΔ_ne).ne'
    have hdet' : 1 ≤ |‖Δ_H‖| *
        (∏ c : Col, ∏ i : Fin m, (q i * (Nat.lcmUpto (N i) : ℝ)) ^ (a c i)) /
        (∏ r : Fin K × {p // p ∈ I_V}, ∏ i : Fin m, (q i) ^ (r.2.1 i.succ)) := by
      simpa [abs_norm] using hdet
    have harith := ArithmeticLower.arith_lower_bound_unconditional hm hMH_ge1 hRow hCol w q
      hw1 hw_le hq_pos hq_lower hq_upper κ₀ H hκ₀ hH N hN
      (fun r i => r.2.1 i.succ) a (fun r => hα_bound r.2.1 r.2.2) ha_bound
      ‖Δ_H‖ hnorm_ne hdet'
    dsimp only at harith
    rw [abs_norm, WH_prod_eq hK I_V w H] at harith
    exact harith
  · have hana := AnalyticDeterminant.analytic_upper_bound_assembled hMH_pos hH hA.le hη hν
      hC_Φ hC_ξ hC₁ hM_max Δ_H Φ_mult B_H hΔ_ne hΔ_eq hΦ_bound S ξ v_mat hB_rows
      w_alpha halpha_nn hW_H_sum w_tau htau_nn hξ_bound B_A hB_A_ne β hβ_mem
      γ g hD_tsum hD_bound hD_eq_rows
    linarith

/-! ## Section 3: Complete Sections 5 + 6 + 7 Contradiction Pipeline -/

/-- **Separated-weight contradiction data (`HasSeparatedWeightContradictionData u e`):**
Encapsulates the Sections 2–6 outputs for a real number `u` and grid exponent `e ∈ {1, 2}`:
fixed curve/point constants `(C_tot, r_E', C_ε, R_2)` independent of `(ν, m, w)`, together
with centre-independent separation thresholds `T` and admissible `H → ∞` determinants `Δ_H ≠ 0`
satisfying the unconditional arithmetic lower bound (`ArithmeticLower.arith_lower_bound_unconditional`)
and the assembled analytic upper bound (`AnalyticDeterminant.analytic_upper_bound_assembled`). -/
structure HasSeparatedWeightContradictionData (u : ℝ) (e : ℕ) where
  C_tot : ℝ
  hC_tot : 0 < C_tot
  r_E' : ℝ
  hr_E' : 0 < r_E'
  C_ε : ℕ → ℝ
  hC_ε : ∀ k, 0 < C_ε k
  R_2 : ℕ → ℝ
  hR_2 : ∀ k, 1 ≤ R_2 k
  thresholds : ∀ (ν : ℝ), (e : ℝ) + 1 < ν →
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2) →
    (∀ i : Fin P.m, (Fin i.val → ℕ) → ℕ)
  contradiction_step : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2)
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
    (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
    (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
    (∀ i : Fin P.m,
      thresholds ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
    ∀ (ε H₀ : ℝ), 0 < ε →
      ∃ (H : ℝ) (Δ_H : ℂ),
        max 1 H₀ ≤ H ∧ Δ_H ≠ 0 ∧
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        have hwR_pos : ∀ i : Fin P.m, 0 < wR i := fun i => by
          have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
          have hlog : 0 < Real.log (q i : ℝ) := Real.log_pos (by linarith)
          exact lt_of_lt_of_le hlog (Nat.le_ceil _)
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
        let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
        let I_V := weightedSimplex v hv H
        let B_A := weightedSimplex wA hwA H
        let M_H : ℕ := P.K * I_V.card
        let W_H : ℝ := (∑ idx ∈ I_V, ∑ i : Fin P.m, wR i * (idx i.succ : ℝ)) /
          ((I_V.card : ℝ) * H)
        let E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
          Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
        (-(1 - W_H) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / wR ⟨0, P.hm_pos⟩ ≤
          Real.log ‖Δ_H‖ / ((M_H : ℝ) * H)) ∧
        (Real.log ‖Δ_H‖ / ((M_H : ℝ) * H) ≤
          (E_err + ε) +
          max (-ν * ((1 - P.η) * (P.A : ℝ) - W_H))
              (-Real.log 2 * (P.η ^ 2 * (M_H : ℝ) / (2 * (B_A.card : ℝ) * H) - 1 / (2 * H))))

/-- **Theorem 2 (`diophantine_bound_of_pipeline`):**
Combines `exists_separated_approx_of_infinite`, `ParameterClosure.parameter_closure`,
`MomentAsymptotic.WH_tendsto`, `MomentAsymptotic.MH_div_BA_tendsto`, and the arithmetic-vs-analytic
comparison to prove the full Diophantine bound
`∀ ν > e + 1, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|`. -/
theorem diophantine_bound_of_pipeline {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hdata : HasSeparatedWeightContradictionData u e) :
    ∀ ν : ℝ, (e : ℝ) + 1 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  by_contra hinf
  have hν_pos : 0 < ν := by
    have : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  -- Step 1: Non-circular parameter closure (Section 7, Steps 1–6)
  obtain ⟨P⟩ := exists_nonCircularParams e he hν C_cheb_uncond_pos hdata.hC_tot hdata.hr_E'
    hdata.C_ε hdata.R_2 hdata.hC_ε hdata.hR_2
  -- Step 2: Extract m arbitrarily separated rational approximations
  let T := hdata.thresholds ν hν P
  obtain ⟨p, q, hq2, happrox, hw_min_all, hw_mono, hw_sep⟩ :=
    exists_separated_approx_of_infinite hinf P.m P.W_min T
  let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
  have hw_min : P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) := hw_min_all P.hm_pos
  let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
  have hwR_pos : ∀ i : Fin P.m, 0 < wR i := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
    have hlog : 0 < Real.log (q i : ℝ) := Real.log_pos (by linarith)
    exact lt_of_lt_of_le hlog (Nat.le_ceil _)
  let w₁ : ℝ := wR ⟨0, P.hm_pos⟩
  let W_lim : ℝ := (P.m : ℝ) / ((P.m : ℝ) + 2) * (P.θ : ℝ)
  let E_err : ℝ := hdata.C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
    Real.log (4 * hdata.C_ε P.K * hdata.R_2 P.K) / w₁
  let case2_lim : ℝ := P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) *
    ((P.K : ℝ) / (P.v₀ : ℝ)) * ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m
  let L_lim : ℝ := E_err + max (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)
  let R_lim : ℝ := -(1 - W_lim) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / w₁
  -- Step 3: Strict positive gap at the limiting average weight W_lim
  have hstrict : L_lim < R_lim := by
    have h6 := P.hstep6 w₁ W_lim hw_min (by simpa [W_lim] using P.hδ_W_pos)
    dsimp only at h6
    have hneg : -P.η ^ 2 * Real.log 2 / (4 * ((P.m : ℝ) + 1)) *
        ((P.K : ℝ) / (P.v₀ : ℝ)) * ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m = -case2_lim := by
      dsimp only [case2_lim]; ring
    rw [hneg] at h6
    exact h6
  set gap : ℝ := R_lim - L_lim with hgap_def
  have hgap_pos : 0 < gap := sub_pos.mpr hstrict
  -- Step 4: Asymptotic limits for W_H and M_H / (|B_A(H)| * H) via MomentAsymptotic
  let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
  let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
  let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
  let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
  let WH_fn : ℝ → ℝ := fun H =>
    (∑ idx ∈ weightedSimplex v hv H, ∑ i : Fin P.m, wR i * (idx i.succ : ℝ)) /
      (((weightedSimplex v hv H).card : ℝ) * H)
  let ratio_fn : ℝ → ℝ := fun H =>
    ((P.K : ℝ) * ((weightedSimplex v hv H).card : ℝ)) /
      (((weightedSimplex wA hwA H).card : ℝ) * H)
  have hWH_lim : Tendsto WH_fn atTop (nhds W_lim) := by
    have h := MomentAsymptotic.WH_tendsto P.m wR hwR_pos P.hv₀_pos P.hθ0
    have hlim_eq : ((P.m : ℝ) / ((P.m + 2 : ℕ) : ℝ)) * (P.θ : ℝ) = W_lim := by
      dsimp only [W_lim]; push_cast; rfl
    rw [hlim_eq] at h
    exact h
  let R_ratio : ℝ := ((P.K : ℝ) / (((P.m + 1 : ℕ) : ℝ) * (P.v₀ : ℝ))) *
    ((P.θ : ℝ) / (P.A : ℝ)) ^ P.m
  have hR_ratio_pos : 0 < R_ratio := by
    dsimp only [R_ratio]
    have hK_pos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
    have hv₀_pos : (0 : ℝ) < (P.v₀ : ℝ) := P.hv₀_pos
    have hθ_pos : 0 < (P.θ : ℝ) := P.hθ0
    have hA_pos : 0 < (P.A : ℝ) := P.hA_pos
    positivity
  have hratio_lim : Tendsto ratio_fn atTop (nhds R_ratio) :=
    MomentAsymptotic.MH_div_BA_tendsto P.m wR hwR_pos P.hK_ge1 P.hA_pos P.hθ0 P.hv₀_pos
  -- Event 1: |WH_fn H - W_lim| < gap / (4 * (ν + 1))
  have hδ_pos : 0 < gap / (4 * (ν + 1)) := by positivity
  have hev1 : ∀ᶠ H in atTop, |WH_fn H - W_lim| < gap / (4 * (ν + 1)) := by
    have hnhds : Metric.ball W_lim (gap / (4 * (ν + 1))) ∈ nhds W_lim :=
      Metric.ball_mem_nhds W_lim hδ_pos
    filter_upwards [hWH_lim.eventually hnhds] with H hH
    simpa [Metric.mem_ball, Real.dist_eq] using hH
  -- Event 2: P.η ^ 2 * R_ratio / 4 < P.η ^ 2 * ratio_fn H / 2 - 1 / (2 * H)
  let f2 : ℝ → ℝ := fun H => P.η ^ 2 * ratio_fn H / 2 - 1 / (2 * H)
  have hf2_lim : Tendsto f2 atTop (nhds (P.η ^ 2 * R_ratio / 2)) := by
    have h1 : Tendsto (fun H : ℝ => P.η ^ 2 * ratio_fn H / 2) atTop
        (nhds (P.η ^ 2 * R_ratio / 2)) :=
      (tendsto_const_nhds.mul hratio_lim).div_const 2
    have h2 : Tendsto (fun H : ℝ => 1 / (2 * H)) atTop (nhds 0) := by
      have hinv : Tendsto (fun H : ℝ => (1 / 2 : ℝ) * H⁻¹) atTop (nhds ((1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      rw [mul_zero] at hinv
      refine hinv.congr fun H => ?_
      ring
    simpa only [sub_zero] using h1.sub h2
  have hlt_f2 : P.η ^ 2 * R_ratio / 4 < P.η ^ 2 * R_ratio / 2 := by
    have hpos : 0 < P.η ^ 2 * R_ratio := mul_pos (pow_pos P.hη0 2) hR_ratio_pos
    linarith
  have hev2 : ∀ᶠ H in atTop, P.η ^ 2 * R_ratio / 4 < f2 H :=
    hf2_lim.eventually (Ioi_mem_nhds hlt_f2)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (hev1.and hev2)
  -- Step 5: Invoke the Sections 5–6 contradiction step at ε = gap / 4 and H ≥ max 1 H₀
  obtain ⟨H, Δ_H, hH_ge, _hΔ_ne, harith, hana⟩ :=
    hdata.contradiction_step ν hν P p q hq2 happrox hw_min hw_mono hw_sep
      (gap / 4) H₀ (by linarith)
  have hH_ge_H₀ : H₀ ≤ H := le_trans (le_max_right _ _) hH_ge
  obtain ⟨hWH_close, hf2_gt⟩ := hH₀ H hH_ge_H₀
  -- Step 6: Derive strict contradiction between harith and hana
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf2_eq :
      P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
          (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H) = f2 H := by
    dsimp only [f2, ratio_fn]
    push_cast
    ring
  have hcase2_le :
      -Real.log 2 *
          (P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
            (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H)) ≤
        -case2_lim := by
    rw [hf2_eq]
    have hmul : Real.log 2 * (P.η ^ 2 * R_ratio / 4) ≤ Real.log 2 * f2 H :=
      mul_le_mul_of_nonneg_left hf2_gt.le hlog2_pos.le
    have hcase2_eq : Real.log 2 * (P.η ^ 2 * R_ratio / 4) = case2_lim := by
      dsimp only [R_ratio, case2_lim]
      have hm1 : ((P.m : ℝ) + 1) ≠ 0 := by positivity
      have hv0 : (P.v₀ : ℝ) ≠ 0 := P.hv₀_pos.ne'
      push_cast
      field_simp [hm1, hv0]
    linarith
  have hWH_abs_le : |WH_fn H - W_lim| < gap / 4 := by
    have h1 : gap / (4 * (ν + 1)) < gap / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hν_WH_abs : ν * |WH_fn H - W_lim| < gap / 4 := by
    have h1 : ν * (gap / (4 * (ν + 1))) < gap / 4 := by
      have hν1 : 0 < 4 * (ν + 1) := by positivity
      have heq : ν * (gap / (4 * (ν + 1))) = (ν * gap) / (4 * (ν + 1)) := by ring
      rw [heq, div_lt_div_iff₀ hν1 (by norm_num)]
      nlinarith
    have h2 : ν * |WH_fn H - W_lim| < ν * (gap / (4 * (ν + 1))) :=
      mul_lt_mul_of_pos_left hWH_close hν_pos
    linarith
  have hR_gt : R_lim - gap / 4 <
      -(1 - WH_fn H) - (P.κ₀ : ℝ) * C_cheb_uncond - (1 + C_cheb_uncond) / w₁ := by
    have hlo : -(gap / 4) < WH_fn H - W_lim := (abs_lt.mp hWH_abs_le).1
    dsimp only [R_lim]
    linarith
  have hcase1_lt :
      -ν * ((1 - P.η) * (P.A : ℝ) - WH_fn H) <
        -ν * ((1 - P.η) * (P.A : ℝ) - W_lim) + gap / 4 := by
    have hmul : ν * (WH_fn H - W_lim) < gap / 4 := by
      have hle : ν * (WH_fn H - W_lim) ≤ ν * |WH_fn H - W_lim| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hν_pos.le
      linarith
    linarith
  have hmax_lt :
      max (-ν * ((1 - P.η) * (P.A : ℝ) - WH_fn H))
          (-Real.log 2 *
            (P.η ^ 2 * ((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) /
              (2 * ((weightedSimplex wA hwA H).card : ℝ) * H) - 1 / (2 * H))) <
        max (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim) + gap / 4 := by
    rw [max_lt_iff]
    constructor
    · linarith [le_max_left (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)]
    · linarith [le_max_right (-ν * ((1 - P.η) * (P.A : ℝ) - W_lim)) (-case2_lim)]
  have hana_lt :
      Real.log ‖Δ_H‖ / (((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) * H) <
        L_lim + gap / 2 := by
    dsimp only [L_lim, E_err, w₁] at hmax_lt ⊢
    dsimp only [WH_fn] at hmax_lt
    linarith
  have harith_gt :
      R_lim - gap / 4 <
        Real.log ‖Δ_H‖ / (((P.K * (weightedSimplex v hv H).card : ℕ) : ℝ) * H) := by
    dsimp only [WH_fn, w₁] at hR_gt
    linarith
  linarith

/-! ## Section 4: Exact conclusions of `Challenge.thm_cm` and `Challenge.thm_general` -/

/-- **Theorem 3a (`cm_conclusion_of_pipeline`):**
From `HasSeparatedWeightContradictionData u 1`, deduces the exact conclusion type of
`Challenge.thm_cm`:
`(∀ ν > 2, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|) ∧ Irrational u ∧ μ(u) = 2`. -/
theorem cm_conclusion_of_pipeline {u : ℝ}
    (hdata : HasSeparatedWeightContradictionData u 1) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 := by
  have hbound : ∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
    intro ν hν
    exact diophantine_bound_of_pipeline (Or.inl rfl) hdata ν (by norm_num; linarith)
  exact ⟨hbound, DirichletLower.conclude_cm_exponent hbound⟩

/-- **Theorem 3b (`general_conclusion_of_pipeline`):**
From `HasSeparatedWeightContradictionData u 2`, deduces the exact conclusion type of
`Challenge.thm_general`:
`(∀ ν > 3, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|) ∧ Irrational u ∧ 2 ≤ μ(u) ∧ μ(u) ≤ 3`. -/
theorem general_conclusion_of_pipeline {u : ℝ}
    (hdata : HasSeparatedWeightContradictionData u 2) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 := by
  have hbound : ∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
    intro ν hν
    exact diophantine_bound_of_pipeline (Or.inr rfl) hdata ν (by norm_num; linarith)
  exact ⟨hbound, DirichletLower.conclude_general_exponent hbound⟩

/-- Rational-scaling corollary for `thm_cm` via `ReductionToShortWeierstrass.diophantine_bound_of_rat_mul`:
if `(c : ℝ) * u` (`c : ℚ`, `c ≠ 0`) has `HasSeparatedWeightContradictionData ((c : ℝ) * u) 1`,
then `u` satisfies the exact conclusion of `Challenge.thm_cm`. -/
theorem cm_conclusion_of_rat_mul_pipeline {u : ℝ} {c : ℚ} (hc : c ≠ 0)
    (hdata : HasSeparatedWeightContradictionData ((c : ℝ) * u) 1) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 := by
  have hscaled := (cm_conclusion_of_pipeline hdata).1
  have hbound := ReductionToShortWeierstrass.diophantine_bound_of_rat_mul hc hscaled
  exact ⟨hbound, DirichletLower.conclude_cm_exponent hbound⟩

/-- Rational-scaling corollary for `thm_general` via `ReductionToShortWeierstrass.diophantine_bound_of_rat_mul`:
if `(c : ℝ) * u` (`c : ℚ`, `c ≠ 0`) has `HasSeparatedWeightContradictionData ((c : ℝ) * u) 2`,
then `u` satisfies the exact conclusion of `Challenge.thm_general`. -/
theorem general_conclusion_of_rat_mul_pipeline {u : ℝ} {c : ℚ} (hc : c ≠ 0)
    (hdata : HasSeparatedWeightContradictionData ((c : ℝ) * u) 2) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 := by
  have hscaled := (general_conclusion_of_pipeline hdata).1
  have hbound := ReductionToShortWeierstrass.diophantine_bound_of_rat_mul hc hscaled
  exact ⟨hbound, DirichletLower.conclude_general_exponent hbound⟩

end EllipticLog.Section567Pipeline
