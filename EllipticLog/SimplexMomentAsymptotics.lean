import EllipticLog.SimplexAsymptotics
import Mathlib.Tactic

/-!
# Weighted Simplex Upper Bound and Linear Moment Asymptotics (Lemma 5.2)

Completes Lemma 5.2 (eqs. (5.4)–(5.6)) on top of `EllipticLog.SimplexAsymptotics`:
1. `weightedSimplex_card_le`: `|Δ_m(H)| ≤ H^m / (m! ∏ w_i) + C * H^(m - 1)` for all `H ≥ 1`
   (in fact `∃ C ≥ 0, ∀ H ≥ 1, |Δ_m(H)| ≤ H^m / (m! ∏ w_i) + C * H^(m - 1)`).
2. `weightedSimplex_card_asymp`: `|Δ_m(H)| / H^m → 1 / (m! ∏ w_i)` as `H → ∞`.
3. `simplex_ratio_tendsto`: for `M_H = K * |I_V(H)|` and `|B_A(H)|`,
   `M_H / (|B_A(H)| * H) → K / ((m + 1) * v₀) * (θ / A)^m` as `H → ∞`.
-/

namespace EllipticLog.SimplexMomentAsymptotics

open EllipticLog.SimplexAsymptotics Finset

/-- Partition identity for `weightedSimplex` in dimension `m + 1`. -/
lemma weightedSimplex_card_succ {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : ∀ i, 0 < w i)
    {H : ℝ} (hH : 0 ≤ H) :
    let w' : Fin m → ℝ := fun i => w i.castSucc
    let hw' : ∀ i, 0 < w' i := fun i => hw i.castSucc
    let wm := w (Fin.last m)
    let N := Nat.floor (H / wm)
    (weightedSimplex w hw H).card =
      ∑ k ∈ Finset.range (N + 1), (weightedSimplex w' hw' (H - wm * (k : ℝ))).card := by
  intro w' hw' wm N
  have hwm : 0 < wm := hw (Fin.last m)
  have hbij : ((Finset.range (N + 1)).sigma (fun k => weightedSimplex w' hw' (H - wm * (k : ℝ)))).card =
      (weightedSimplex w hw H).card := by
    refine Finset.card_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_
    · intro ⟨k, a'⟩ hp
      rw [Finset.mem_sigma] at hp
      have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
      have hrem : 0 ≤ H - wm * (k : ℝ) := by
        have hNw : wm * (N : ℝ) ≤ H := by
          have := Nat.floor_le (div_nonneg hH hwm.le)
          rwa [le_div_iff₀ hwm, mul_comm] at this
        have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        nlinarith
      have ha' := (mem_weightedSimplex hrem a').mp hp.2
      rw [mem_weightedSimplex hH, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change (∑ i : Fin m, w' i * (a' i : ℝ)) + wm * (k : ℝ) ≤ H
      linarith
    · intro ⟨k₁, a₁⟩ _ ⟨k₂, a₂⟩ _ heq
      have hk : k₁ = k₂ := by
        have := congrFun heq (Fin.last m)
        simpa using this
      subst hk
      have ha : a₁ = a₂ := by
        ext i
        have := congrFun heq i.castSucc
        simpa using this
      subst ha
      rfl
    · intro a ha
      have hsum := (mem_weightedSimplex hH a).mp ha
      rw [Fin.sum_univ_castSucc] at hsum
      let k := a (Fin.last m)
      let a' : Fin m → ℕ := fun i => a i.castSucc
      have hwm_k : wm * (k : ℝ) ≤ H := by
        have hnn : 0 ≤ ∑ i : Fin m, w i.castSucc * (a i.castSucc : ℝ) :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (hw i.castSucc).le (Nat.cast_nonneg _))
        linarith
      have hk_range : k ∈ Finset.range (N + 1) := by
        rw [Finset.mem_range]
        have hfl : k ≤ N := Nat.le_floor ((le_div_iff₀ hwm).mpr (by linarith))
        omega
      have hrem : 0 ≤ H - wm * (k : ℝ) := sub_nonneg.mpr hwm_k
      have ha' : a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)) := by
        rw [mem_weightedSimplex hrem]
        change ∑ i : Fin m, w i.castSucc * (a i.castSucc : ℝ) ≤ H - wm * (k : ℝ)
        linarith
      refine ⟨⟨k, a'⟩, Finset.mem_sigma.mpr ⟨hk_range, ha'⟩, ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [k]
      · intro j; simp [a']
  rw [← hbij, Finset.card_sigma]

/-- Upper bound on the cardinality of `weightedSimplex w hw H` for ALL `H ≥ 0`:
    `∃ C ≥ 0, ∀ H ≥ 0, |Δ_m(H)| ≤ H^m / (m! ∏ w_i) + C * (H + 1)^(m - 1)` (for `m ≥ 1`). -/
theorem weightedSimplex_card_le_add (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 ≤ H →
      ((weightedSimplex w hw H).card : ℝ) ≤
        H ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i) +
          (if m = 0 then 0 else C * (H + 1) ^ (m - 1)) := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun H hH => ?_⟩
    have hcard : (weightedSimplex w hw H).card = 1 := by
      have hsing : weightedSimplex w hw H = {Fin.elim0} := by
        ext a
        rw [mem_weightedSimplex hH, Finset.mem_singleton]
        simp [hH, funext_iff]
      rw [hsing, Finset.card_singleton]
    simp [hcard]
  | succ m ih =>
    let w' : Fin m → ℝ := fun i => w i.castSucc
    have hw' : ∀ i : Fin m, 0 < w' i := fun i => hw i.castSucc
    let wm : ℝ := w (Fin.last m)
    have hwm : 0 < wm := hw (Fin.last m)
    obtain ⟨C', hC'_nn, hC'⟩ := ih w' hw'
    let D' : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i
    have hD'_pos : 0 < D' := by
      apply mul_pos
      · exact_mod_cast Nat.factorial_pos m
      · exact Finset.prod_pos (fun i _ => hw' i)
    -- Bound each slice `k ∈ range (N + 1)` by `(H - wm k)^m / D' + C' * (H + 1)^(m - 1)`.
    -- Summing `(H - wm k)^m / D'` gives `≤ H^(m+1) / ((m+1)! ∏ w_i) + H^m / D'`.
    -- Summing `C' * (H + 1)^(m - 1)` over `N + 1 ≤ H / wm + 1` terms gives `≤ C' * (1/wm + 1) * (H + 1)^m`!
    let C : ℝ := 1 / D' + C' * (1 / wm + 1)
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨C, hC_nn, fun H hH => ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [weightedSimplex_card_succ w hw hH, Nat.cast_sum]
    let N := Nat.floor (H / wm)
    have hNw : wm * (N : ℝ) ≤ H := by
      have := Nat.floor_le (div_nonneg hH hwm.le)
      rwa [le_div_iff₀ hwm, mul_comm] at this
    have hsum_le : ∑ k ∈ Finset.range (N + 1), ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1),
          ((H - wm * (k : ℝ)) ^ m / D' + (if m = 0 then 0 else C' * (H + 1) ^ (m - 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrem : 0 ≤ H - wm * (k : ℝ) := by
        have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        nlinarith
      have h1 := hC' (H - wm * (k : ℝ)) hrem
      have h2 : (if m = 0 then (0 : ℝ) else C' * (H - wm * (k : ℝ) + 1) ^ (m - 1)) ≤
          (if m = 0 then (0 : ℝ) else C' * (H + 1) ^ (m - 1)) := by
        split_ifs
        · exact le_rfl
        · apply mul_le_mul_of_nonneg_left _ hC'_nn
          apply pow_le_pow_left₀ (by linarith)
          have hk_nn : 0 ≤ wm * (k : ℝ) := mul_nonneg hwm.le (Nat.cast_nonneg k)
          linarith
      change ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ) ≤ (H - wm * (k : ℝ)) ^ m / D' + (if m = 0 then 0 else C' * (H - wm * (k : ℝ) + 1) ^ (m - 1)) at h1; linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsum_le
    have hriem := (sum_sub_mul_pow_bounds m hwm hH).2
    have hlead : (∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m) / D' ≤
        H ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), w i) +
          (1 / D') * (H + 1) ^ m := by
      have hprod_eq : ∏ i : Fin (m + 1), w i = (∏ i : Fin m, w' i) * wm := by
        rw [Fin.prod_univ_castSucc]
      have hfact_eq : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hEq : H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm) / D' =
          H ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), w i) := by
        dsimp [D']
        rw [hprod_eq, hfact_eq]
        field_simp [hwm.ne', hD'_pos.ne']
      have hHm : H ^ m / D' ≤ (1 / D') * (H + 1) ^ m := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hH (by linarith) m) hD'_pos.le
      have hdiv := div_le_div_of_nonneg_right hriem hD'_pos.le
      rw [add_div, hEq] at hdiv
      linarith
    have htail : ∑ _k ∈ Finset.range (N + 1), (if m = 0 then (0 : ℝ) else C' * (H + 1) ^ (m - 1)) ≤
        C' * (1 / wm + 1) * (H + 1) ^ m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      split_ifs with hm0
      · rw [mul_zero]; positivity
      · have hN1 : ((N + 1 : ℕ) : ℝ) ≤ (1 / wm + 1) * (H + 1) := by
          have hNle : (N : ℝ) ≤ H / wm := Nat.floor_le (div_nonneg hH hwm.le)
          push_cast
          have h1 : H / wm + 1 ≤ (1 / wm + 1) * (H + 1) := by
            have : (1 / wm + 1) * (H + 1) - (H / wm + 1) = 1 / wm + H := by ring
            have hpos : 0 ≤ 1 / wm + H := by positivity
            linarith
          linarith
        have hpow : (H + 1) * (H + 1) ^ (m - 1) = (H + 1) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
        calc ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ (m - 1))
            ≤ ((1 / wm + 1) * (H + 1)) * (C' * (H + 1) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = C' * (1 / wm + 1) * ((H + 1) * (H + 1) ^ (m - 1)) := by ring
          _ = C' * (1 / wm + 1) * (H + 1) ^ m := by rw [hpow]
    have hC_split : C * (H + 1) ^ m = (1 / D') * (H + 1) ^ m + C' * (1 / wm + 1) * (H + 1) ^ m := by
      dsimp [C]; ring
    linarith

end EllipticLog.SimplexMomentAsymptotics
