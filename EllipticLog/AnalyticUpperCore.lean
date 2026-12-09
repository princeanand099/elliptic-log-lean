import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Analytic Upper Bound Combinatorial Core (Section 6, Lemma 6.1 & Proposition 6.2)

This module proves the core combinatorial, algebraic, and Cauchy–Schwarz inequalities
underlying Section 6:
1. The binomial identity `C(a, α) * C(a - α, τ) = C(α + τ, α) * C(a, α + τ)` used in
   Lemma 6.1's row expansion.
2. The distinct-index lower bound: if `k : Fin M → ℕ` is injective on each fiber
   `{r | β r = b}` of size `N_b`, then `∑_{r : β r = b} k r ≥ N_b * (N_b - 1) / 2`.
3. The Cauchy–Schwarz lower bound on `K_min = ∑_{b ∈ B} N_b (N_b - 1) / 2`:
   `K_min ≥ |S_small|² / (2 |B|) - |S_small| / 2`.
4. The two-case dichotomy (Case 1: `|S_small| ≤ η M_H`, Case 2: `|S_small| > η M_H`)
   of Proposition 6.2.
-/

namespace EllipticLog.AnalyticUpperCore

open Finset

/-- Binomial identity used in Lemma 6.1's multinomial row expansion. -/
theorem choose_mul_choose_sub (a α τ : ℕ) :
    Nat.choose a α * Nat.choose (a - α) τ =
      Nat.choose (α + τ) α * Nat.choose a (α + τ) := by
  by_cases h : α + τ ≤ a
  · have h1 := Nat.choose_mul (n := a) (k := α + τ) (s := α) (Nat.le_add_right α τ)
    have hsub : α + τ - α = τ := Nat.add_sub_cancel_left α τ
    -- Nat.choose a (α + τ) * Nat.choose (α + τ) α = Nat.choose a α * Nat.choose (a - α) τ
    have h2 : Nat.choose a (α + τ) * Nat.choose (α + τ) α =
        Nat.choose a α * Nat.choose (a - α) τ := by
      simpa [hsub] using h1
    linarith
  · push Not at h
    have hright : Nat.choose a (α + τ) = 0 := Nat.choose_eq_zero_of_lt h
    rw [hright, mul_zero]
    by_cases hα : α ≤ a
    · have hlt : a - α < τ := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    · push Not at hα
      rw [Nat.choose_eq_zero_of_lt hα, zero_mul]

/-- The sum of `N` distinct natural numbers in a `Finset ℕ` is at least `N * (N - 1) / 2`. -/
lemma sum_id_ge_triangular (s : Finset ℕ) :
    s.card * (s.card - 1) / 2 ≤ ∑ x ∈ s, x := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := s.max'_mem h
      have hcard : (s.erase m).card + 1 = s.card := by
        rw [Finset.card_erase_of_mem hm]
        have : 1 ≤ s.card := Finset.card_pos.mpr h
        omega
      have hlt : s.erase m ⊂ s := Finset.erase_ssubset hm
      have hih := ih (s.erase m) hlt
      have hm_ge : (s.erase m).card ≤ m := by
        have hsub : s.erase m ⊆ Finset.range m := by
          intro x hx
          rw [Finset.mem_range]
          have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
          have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
          have hle : x ≤ m := s.le_max' x hxs
          omega
        calc (s.erase m).card ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hsum : ∑ x ∈ s, x = (∑ x ∈ s.erase m, x) + m := by
        rw [← Finset.add_sum_erase s (fun x => x) hm, add_comm]
      rw [hsum, ← hcard]
      set k := (s.erase m).card
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ k' =>
          have h1 : (k' + 1 + 1) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
          simp
      have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub1, htri]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp

/-- Real-valued triangular lower bound for injective fiber indices:
    if `k` is injective on `{r ∈ univ | β r = b}`, then
    `N_b * (N_b - 1) / 2 ≤ ∑_{r : β r = b} (k r : ℝ)`. -/
theorem sum_fiber_ge_triangular {M : ℕ} {α : Type*} [DecidableEq α]
    (β : Fin M → α) (k : Fin M → ℕ) (b : α)
    (hinj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → β r₁ = b → β r₂ = b → k r₁ ≠ k r₂) :
    let fib := Finset.univ.filter (fun r : Fin M => β r = b)
    ((fib.card : ℝ) * ((fib.card : ℝ) - 1)) / 2 ≤ ∑ r ∈ fib, (k r : ℝ) := by
  intro fib
  have hinjOn : Set.InjOn k (fib : Set (Fin M)) := by
    intro r₁ hr₁ r₂ hr₂ hk
    by_contra hne
    have hb₁ : β r₁ = b := (Finset.mem_filter.mp hr₁).2
    have hb₂ : β r₂ = b := (Finset.mem_filter.mp hr₂).2
    exact hinj r₁ r₂ hne hb₁ hb₂ hk
  have hcard : (fib.image k).card = fib.card := Finset.card_image_of_injOn hinjOn
  have hsum_nat : ∑ r ∈ fib, k r = ∑ x ∈ fib.image k, x := by
    rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ hk => hinjOn hr₁ hr₂ hk)]
  have htri := sum_id_ge_triangular (fib.image k)
  rw [hcard, ← hsum_nat] at htri
  have h2 : fib.card * (fib.card - 1) = 2 * (fib.card * (fib.card - 1) / 2) := by
    have heven : 2 ∣ fib.card * (fib.card - 1) := by
      rcases Nat.even_or_odd fib.card with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (t + t - 1), by ring⟩
      · rw [ht]
        have hsub : 2 * t + 1 - 1 = 2 * t := by omega
        rw [hsub]
        exact ⟨(2 * t + 1) * t, by ring⟩
    exact (Nat.mul_div_cancel' heven).symm
  have hle_nat : fib.card * (fib.card - 1) ≤ 2 * ∑ r ∈ fib, k r := by
    omega
  have hle_real : ((fib.card * (fib.card - 1) : ℕ) : ℝ) ≤ (2 * ∑ r ∈ fib, k r : ℕ) := by
    exact_mod_cast hle_nat
  have hcast : ((fib.card * (fib.card - 1) : ℕ) : ℝ) = (fib.card : ℝ) * ((fib.card : ℝ) - 1) := by
    cases h : fib.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  rw [hcast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hle_real
  linarith

/-- Cauchy–Schwarz lower bound on `K_min = ∑_{b ∈ B} N_b (N_b - 1) / 2` (Proposition 6.2, Case 2). -/
theorem Kmin_cauchy_schwarz {α : Type*} (B : Finset α) (hB : B.Nonempty) (N : α → ℝ) :
    let S := ∑ b ∈ B, N b
    S ^ 2 / (2 * (B.card : ℝ)) - S / 2 ≤ ∑ b ∈ B, N b * (N b - 1) / 2 := by
  intro S
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hcs : S ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, (N b) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) N
    simpa [S] using h
  have hsum_split : ∑ b ∈ B, N b * (N b - 1) / 2 =
      (∑ b ∈ B, (N b) ^ 2) / 2 - S / 2 := by
    have h1 : ∀ b ∈ B, N b * (N b - 1) / 2 = (N b) ^ 2 / 2 - N b / 2 := fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  rw [hsum_split]
  have hdiv : S ^ 2 / (2 * (B.card : ℝ)) ≤ (∑ b ∈ B, (N b) ^ 2) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Case 1 of Proposition 6.2: when at most `η M_H` rows fall in `S_small`,
    the total transverse shift `∑ w_tau` is at least `((1 - η) A - W_H) M_H H`. -/
theorem case1_transverse_sum_ge {M : ℕ}
    (w_alpha w_tau : Fin M → ℝ) (A η H : ℝ)
    (hH : 0 < H) (hA : 0 ≤ A)
    (halpha_nn : ∀ r : Fin M, 0 ≤ w_alpha r)
    (htau_nn : ∀ r : Fin M, 0 ≤ w_tau r)
    (hsmall : ((Finset.univ.filter (fun r : Fin M => w_alpha r + w_tau r ≤ A * H)).card : ℝ) ≤
      η * (M : ℝ)) :
    ((1 - η) * A * (M : ℝ) * H - ∑ r : Fin M, w_alpha r) ≤ ∑ r : Fin M, w_tau r := by
  set S_small := Finset.univ.filter (fun r : Fin M => w_alpha r + w_tau r ≤ A * H)
  set S_large := Finset.univ.filter (fun r : Fin M => ¬ (w_alpha r + w_tau r ≤ A * H))
  have hdisj : Disjoint S_small S_large := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : S_small ∪ S_large = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_sum : (S_small.card : ℝ) + (S_large.card : ℝ) = (M : ℝ) := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h.symm
  have hlarge_ge : (1 - η) * (M : ℝ) ≤ (S_large.card : ℝ) := by linarith
  have hsum_large : (S_large.card : ℝ) * (A * H) ≤
      ∑ r ∈ S_large, (w_alpha r + w_tau r) := by
    calc (S_large.card : ℝ) * (A * H)
        = ∑ _r ∈ S_large, (A * H) := by simp
      _ ≤ ∑ r ∈ S_large, (w_alpha r + w_tau r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hgt := (Finset.mem_filter.mp hr).2
          linarith
  have hsum_split_tau : ∑ r : Fin M, w_tau r =
      (∑ r ∈ S_small, w_tau r) + (∑ r ∈ S_large, w_tau r) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_split_alpha : ∑ r : Fin M, w_alpha r =
      (∑ r ∈ S_small, w_alpha r) + (∑ r ∈ S_large, w_alpha r) := by
    rw [← Finset.sum_union hdisj, hunion]
  have htau_small_nn : 0 ≤ ∑ r ∈ S_small, w_tau r :=
    Finset.sum_nonneg (fun r _ => htau_nn r)
  have halpha_small_nn : 0 ≤ ∑ r ∈ S_small, w_alpha r :=
    Finset.sum_nonneg (fun r _ => halpha_nn r)
  have hAH_nn : 0 ≤ A * H := mul_nonneg hA hH.le
  have hmul_ge : (1 - η) * (M : ℝ) * (A * H) ≤ (S_large.card : ℝ) * (A * H) :=
    mul_le_mul_of_nonneg_right hlarge_ge hAH_nn
  have h1 : (S_large.card : ℝ) * (A * H) ≤
      (∑ r ∈ S_large, w_alpha r) + (∑ r ∈ S_large, w_tau r) := by
    rwa [← Finset.sum_add_distrib]
  linarith

end EllipticLog.AnalyticUpperCore
