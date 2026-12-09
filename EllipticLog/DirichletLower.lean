import Mathlib.NumberTheory.DiophantineApproximation.Basic
import ChallengeDefs
import Mathlib.Tactic

/-!
# Dirichlet's Lower Bound and Irrationality Exponent Bridge (Section 1 & Section 7)

Directly on top of Mathlib's `DiophantineApproximation.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`, we prove:
1. `two_le_irrationalityExponent_of_irrational`: for every irrational `ξ : ℝ`, `2 ≤ μ(ξ)`.
2. `irrational_of_eventually_gt`: if for some `ν > 0` there exists `Q ≥ 1` with
   `|ξ - p / q| > q ^ (-ν)` for all `p, q ∈ ℤ` with `q ≥ Q`, then `Irrational ξ`.
3. `irrationalityExponent_le_of_eventually_gt`: if for every `ν > μ₀` there exists `Q ≥ 1`
   with `|ξ - p / q| > q ^ (-ν)` for all `q ≥ Q`, then `μ(ξ) ≤ ENNReal.ofReal μ₀`.
4. `conclude_cm_exponent` and `conclude_general_exponent`: the exact final deductions of
   `Irrational u ∧ μ(u) = 2` (Theorem 1.1) and `Irrational u ∧ 2 ≤ μ(u) ≤ 3` (Theorem 1.2)
   from the main Diophantine inequality.
-/

namespace EllipticLog.DirichletLower

/-- Dirichlet's approximation theorem: `2 ∈ approxExponents ξ` for every irrational `ξ : ℝ`. -/
lemma two_mem_approxExponents_of_irrational {ξ : ℝ} (hξ : Irrational ξ) :
    (2 : ℝ) ∈ approxExponents ξ := by
  refine ⟨by norm_num, ?_⟩
  have hinf := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational ξ).mpr hξ
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have h1 : r₁.num = r₂.num := congrArg Prod.fst h
    have h2 : r₁.den = r₂.den := congrArg Prod.snd h
    exact Rat.ext h1 h2
  refine (hinf.image hf_inj.injOn).mono ?_
  rintro pq ⟨r, hr, rfl⟩
  simp only [Set.mem_setOf_eq, f] at hr ⊢
  refine ⟨r.pos, ?_, ?_⟩
  · have hne : ξ ≠ (r : ℝ) := fun h => hξ ⟨r, h.symm⟩
    have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      rw [Rat.cast_def]
    rw [hcast]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  · have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      rw [Rat.cast_def]
    rw [hcast]
    have hpow : ((r.den : ℝ)) ^ (-(2 : ℝ)) = 1 / (r.den : ℝ) ^ 2 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hpow]
    exact hr

/-- Dirichlet's lower bound: `2 ≤ irrationalityExponent ξ` for every irrational `ξ : ℝ`. -/
theorem two_le_irrationalityExponent_of_irrational {ξ : ℝ} (hξ : Irrational ξ) :
    (2 : ENNReal) ≤ irrationalityExponent ξ := by
  have hmem : ENNReal.ofReal 2 ∈ ENNReal.ofReal '' approxExponents ξ :=
    ⟨2, two_mem_approxExponents_of_irrational hξ, rfl⟩
  have hle := le_sSup hmem
  simpa [irrationalityExponent] using hle

/-- If `|ξ - p / q| > q ^ (-ν)` for all integers `p, q` with `q ≥ Q`, then `ξ` is irrational. -/
theorem irrational_of_eventually_gt {ξ ν Q : ℝ} (hQ : 1 ≤ Q)
    (h : ∀ p q : ℤ, Q ≤ (q : ℝ) → ((q : ℝ)) ^ (-ν) < |ξ - (p : ℝ) / (q : ℝ)|) :
    Irrational ξ := by
  rintro ⟨r, rfl⟩
  let k : ℕ := max 1 (Nat.ceil Q)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := le_max_left 1 _
    exact_mod_cast (by omega : 0 < k)
  let q : ℤ := (k : ℤ) * (r.den : ℤ)
  let p : ℤ := (k : ℤ) * r.num
  have hq_ge : Q ≤ (q : ℝ) := by
    have hkQ : Q ≤ (k : ℝ) := (Nat.le_ceil Q).trans (by exact_mod_cast le_max_right 1 (Nat.ceil Q))
    have hden : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    have hq_cast : (q : ℝ) = (k : ℝ) * (r.den : ℝ) := by push_cast [q]; ring
    rw [hq_cast]
    nlinarith
  have hlt := h p q hq_ge
  have hfrac : (p : ℝ) / (q : ℝ) = (r : ℝ) := by
    rw [Rat.cast_def]
    push_cast [p, q]
    have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    field_simp [hk_pos.ne', hden_ne]
  rw [hfrac, sub_self, abs_zero] at hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) hq_ge
  have hrpow_pos : 0 < ((q : ℝ)) ^ (-ν) := Real.rpow_pos_of_pos hq_pos (-ν)
  linarith

/-- If for every `ν > μ₀` there exists `Q ≥ 1` with `|ξ - p / q| > q ^ (-ν)` for all `q ≥ Q`,
    then `irrationalityExponent ξ ≤ ENNReal.ofReal μ₀`. -/
theorem irrationalityExponent_le_of_eventually_gt {ξ μ₀ : ℝ} (_hμ : 0 ≤ μ₀)
    (h : ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |ξ - (p : ℝ) / (q : ℝ)|) :
    irrationalityExponent ξ ≤ ENNReal.ofReal μ₀ := by
  unfold irrationalityExponent
  refine sSup_le ?_
  rintro x ⟨ν, hν, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hgt
  push Not at hgt
  obtain ⟨Q, hQ, hbound⟩ := h ν hgt
  have hinf := hν.2
  -- Every `(p, q)` in the set has `q < Q`, and `|ξ - p / q| < 1` so `p` is bounded too!
  let Mq : ℕ := Nat.ceil Q
  let Mp : ℕ := Nat.ceil (|ξ| + 1) * Mq + 1
  have hsub : {pq : ℤ × ℕ | 1 ≤ pq.2 ∧ 0 < |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| < ((pq.2 : ℝ)) ^ (-ν)} ⊆
      (((Finset.Icc (-(Mp : ℤ)) (Mp : ℤ)) ×ˢ Finset.range (Mq + 1) : Finset (ℤ × ℕ)) : Set (ℤ × ℕ)) := by
    rintro ⟨p, q⟩ ⟨hq1, _, hlt⟩
    have hq_lt_Q : (q : ℝ) < Q := by
      by_contra hge
      push Not at hge
      have hbad := hbound p (q : ℤ) (by exact_mod_cast hge)
      have hcast : ((q : ℤ) : ℝ) = (q : ℝ) := by simp
      rw [hcast] at hbad
      linarith
    have hq_le_Mq : q ≤ Mq := by
      have h1 : (q : ℝ) ≤ (Mq : ℝ) := hq_lt_Q.le.trans (Nat.le_ceil Q)
      exact_mod_cast h1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hrpow_le1 : ((q : ℝ)) ^ (-ν) ≤ 1 := by
      rw [Real.rpow_neg hq_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq_ge1 hν.1.le)
    have habs_lt1 : |ξ - (p : ℝ) / (q : ℝ)| < 1 := lt_of_lt_of_le hlt hrpow_le1
    have hp_div : |(p : ℝ) / (q : ℝ)| < |ξ| + 1 := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) ξ
      rw [abs_sub_comm] at this
      linarith
    have hp_abs : |(p : ℝ)| < (|ξ| + 1) * (q : ℝ) := by
      rw [abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos] at hp_div
      exact hp_div
    have hp_le_Mp : |(p : ℝ)| ≤ (Mp : ℝ) := by
      have h1 : (|ξ| + 1) * (q : ℝ) ≤ (Nat.ceil (|ξ| + 1) : ℝ) * (Mq : ℝ) :=
        mul_le_mul (Nat.le_ceil _) (by exact_mod_cast hq_le_Mq) hq_pos.le (Nat.cast_nonneg _)
      have h2 : ((Mp : ℕ) : ℝ) = (Nat.ceil (|ξ| + 1) : ℝ) * (Mq : ℝ) + 1 := by
        dsimp [Mp]; push_cast; ring
      linarith
    have hp_Icc : p ∈ Finset.Icc (-(Mp : ℤ)) (Mp : ℤ) := by
      rw [Finset.mem_Icc]
      have h3 := abs_le.mp hp_le_Mp
      exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    have hq_range : q ∈ Finset.range (Mq + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp_Icc, hq_range⟩)
  exact hinf ((Finset.finite_toSet _).subset hsub)

/-- Final deduction for Theorem 1.1 (`thm_cm`): from the Diophantine bound for all `ν > 2`,
    deduce `Irrational u ∧ irrationalityExponent u = 2`. -/
theorem conclude_cm_exponent {u : ℝ}
    (h : ∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) :
    Irrational u ∧ irrationalityExponent u = 2 := by
  obtain ⟨Q, hQ, h3⟩ := h 3 (by norm_num)
  have hirr : Irrational u := irrational_of_eventually_gt hQ h3
  have hge : (2 : ENNReal) ≤ irrationalityExponent u :=
    two_le_irrationalityExponent_of_irrational hirr
  have hle : irrationalityExponent u ≤ 2 := by
    simpa using irrationalityExponent_le_of_eventually_gt (by norm_num : (0 : ℝ) ≤ 2) h
  exact ⟨hirr, le_antisymm hle hge⟩

/-- Final deduction for Theorem 1.2 (`thm_general`): from the Diophantine bound for all `ν > 3`,
    deduce `Irrational u ∧ 2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3`. -/
theorem conclude_general_exponent {u : ℝ}
    (h : ∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) :
    Irrational u ∧ 2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 := by
  obtain ⟨Q, hQ, h4⟩ := h 4 (by norm_num)
  have hirr : Irrational u := irrational_of_eventually_gt hQ h4
  have hge : (2 : ENNReal) ≤ irrationalityExponent u :=
    two_le_irrationalityExponent_of_irrational hirr
  have hle : irrationalityExponent u ≤ 3 := by
    simpa using irrationalityExponent_le_of_eventually_gt (by norm_num : (0 : ℝ) ≤ 3) h
  exact ⟨hirr, hge, hle⟩

end EllipticLog.DirichletLower
