import EllipticLog.ReductionToShortWeierstrass
import EllipticLog.DirichletLower
import ChallengeDefs
import Mathlib.Tactic

/-!
# Rational Linear Combinations of Elliptic Logarithms (Corollary 1.4)

Proves the exact denominator-clearing reduction for Corollary 1.4:
Given any `r : ℕ`, rational coefficients `c : Fin r → ℚ`, and real numbers `u : Fin r → ℝ`
with `u_comb := ∑ j, (c j : ℝ) * u j ≠ 0`, setting `D := ∏ j, (c j).den ≥ 1` produces
integers `n : Fin r → ℤ` such that `(D : ℝ) * u_comb = ∑ j, (n j : ℝ) * u j`, and any
Diophantine bound `∀ ν > μ₀, ∃ Q ≥ 1, ...` for `(D : ℝ) * u_comb` transfers immediately
to `u_comb` (yielding `Irrational u_comb` and `μ(u_comb) = 2` or `2 ≤ μ(u_comb) ≤ 3`).
-/

namespace EllipticLog.CorollariesCore

/-- Clearing denominators of a `ℚ`-linear combination `∑ c_j u_j`:
    there exists a positive integer `D ≥ 1` and integers `n : Fin r → ℤ` such that
    `(D : ℝ) * (∑ j, (c j : ℝ) * u j) = ∑ j, (n j : ℝ) * u j`. -/
theorem exists_int_comb_of_rat_comb {r : ℕ} (c : Fin r → ℚ) (u : Fin r → ℝ) :
    ∃ (D : ℕ) (n : Fin r → ℤ), 1 ≤ D ∧
      ((D : ℚ) : ℝ) * (∑ j : Fin r, (c j : ℝ) * u j) = ∑ j : Fin r, (n j : ℝ) * u j := by
  let D : ℕ := ∏ j : Fin r, (c j).den
  have hD_pos : 1 ≤ D := by
    have : 0 < D := Finset.prod_pos fun j _ => (c j).pos
    omega
  -- For each `j`, `D * c j` is an integer because `(c j).den ∣ D`!
  let n : Fin r → ℤ := fun j => (c j).num * ((∏ k ∈ Finset.univ.erase j, (c k).den : ℕ) : ℤ)
  refine ⟨D, n, hD_pos, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD_split : (D : ℝ) = ((c j).den : ℝ) * ((∏ k ∈ Finset.univ.erase j, (c k).den : ℕ) : ℝ) := by
    have h1 : D = (c j).den * ∏ k ∈ Finset.univ.erase j, (c k).den :=
      (Finset.mul_prod_erase Finset.univ (fun k => (c k).den) (Finset.mem_univ j)).symm
    exact_mod_cast h1
  have hc_eq : ((c j).num : ℝ) = (c j : ℝ) * ((c j).den : ℝ) := by
    exact_mod_cast (Rat.mul_den_eq_num (c j)).symm
  have hn_eq : (n j : ℝ) = (D : ℝ) * (c j : ℝ) := by
    dsimp [n]
    push_cast
    rw [hc_eq, hD_split, Nat.cast_prod]
    ring
  rw [hn_eq]
  simp only [Rat.cast_natCast]
  ring

/-- Corollary 1.4 transfer: if the integer-cleared combination `D * (∑ c_j u_j)` satisfies
    the Diophantine bound for all `ν > μ₀` (`μ₀ = 2` or `3`), then `u_comb = ∑ c_j u_j`
    satisfies the exact same Diophantine bound, is irrational, and has `2 ≤ μ(u_comb) ≤ μ₀`. -/
theorem lincomb_diophantine_transfer {r : ℕ} (c : Fin r → ℚ) (u : Fin r → ℝ) {μ₀ : ℝ}
    (hμ : 2 ≤ μ₀)
    (hcleared : ∀ (D : ℕ), 1 ≤ D →
      (∃ n : Fin r → ℤ, ((D : ℚ) : ℝ) * (∑ j : Fin r, (c j : ℝ) * u j) =
        ∑ j : Fin r, (n j : ℝ) * u j) →
      ∀ ν : ℝ, μ₀ < ν →
        ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
          ((q : ℝ)) ^ (-ν) < |((D : ℚ) : ℝ) * (∑ j : Fin r, (c j : ℝ) * u j) - (p : ℝ) / (q : ℝ)|) :
    let u_comb := ∑ j : Fin r, (c j : ℝ) * u j
    (∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u_comb - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u_comb ∧
    2 ≤ irrationalityExponent u_comb ∧
    irrationalityExponent u_comb ≤ ENNReal.ofReal μ₀ := by
  intro u_comb
  obtain ⟨D, n, hD, heq⟩ := exists_int_comb_of_rat_comb c u
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hbound_D := hcleared D hD ⟨n, heq⟩
  have hbound := ReductionToShortWeierstrass.diophantine_bound_of_rat_mul hD_ne hbound_D
  obtain ⟨Q, hQ, h1⟩ := hbound (μ₀ + 1) (by linarith)
  have hirr : Irrational u_comb := DirichletLower.irrational_of_eventually_gt hQ h1
  have hge : (2 : ENNReal) ≤ irrationalityExponent u_comb :=
    DirichletLower.two_le_irrationalityExponent_of_irrational hirr
  have hle : irrationalityExponent u_comb ≤ ENNReal.ofReal μ₀ :=
    DirichletLower.irrationalityExponent_le_of_eventually_gt (by linarith) hbound
  exact ⟨hbound, hirr, hge, hle⟩

end EllipticLog.CorollariesCore
