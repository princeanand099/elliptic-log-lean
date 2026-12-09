import EllipticLog.CMArithmeticCore
import EllipticLog.ReductionToShortWeierstrass
import ChallengeDefs
import Mathlib.Tactic

/-!
# Torsion vs. Infinite-Order Dichotomy and CM Lattice Faithfulness (Section 3 & Section 7)

Proves two clean, foundational facts on top of `ChallengeDefs.lean`:
1. `torsion_or_non_torsion`: for any `L : PeriodPair` and `u : ℝ` (`u ≠ 0`), either
   `∃ N : ℕ, 1 ≤ N ∧ (N : ℂ) * (u : ℂ) ∈ L.lattice` (the period/torsion case), or
   `∀ n : ℤ, n ≠ 0 → (n : ℂ) * (u : ℂ) ∉ L.lattice` (the infinite-order case).
2. `cm_order_faithful_on_non_torsion`: if `F ⊆ ℂ` is an imaginary quadratic field,
   `α ∈ F` has `α.im ≠ 0` and preserves `L.lattice`, and `u : ℝ` is non-torsion
   (`∀ n : ℤ, n ≠ 0 → (n : ℂ) * u ∉ L.lattice`), then for all `a, b : ℤ`,
   `((a : ℂ) + (b : ℂ) * α) * (u : ℂ) ∈ L.lattice → a = 0 ∧ b = 0`.
-/

namespace EllipticLog.PeriodReduction

/-- Exact dichotomy between torsion (real period multiple) and infinite order. -/
theorem torsion_or_non_torsion (L : PeriodPair) (u : ℝ) :
    (∃ N : ℕ, 1 ≤ N ∧ ((N : ℂ) * (u : ℂ)) ∈ L.lattice) ∨
    (∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice) := by
  by_cases h : ∃ N : ℕ, 1 ≤ N ∧ ((N : ℂ) * (u : ℂ)) ∈ L.lattice
  · exact Or.inl h
  · right
    push Not at h
    intro n hn hmem
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · have hpos' : 1 ≤ (-n).toNat := by omega
      have hcast : (((-n).toNat : ℕ) : ℂ) = -(n : ℂ) := by
        have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hneg_mem : -((n : ℂ) * (u : ℂ)) ∈ L.lattice := L.lattice.neg_mem hmem
      have heq : (((-n).toNat : ℕ) : ℂ) * (u : ℂ) = -((n : ℂ) * (u : ℂ)) := by
        rw [hcast]; ring
      rw [← heq] at hneg_mem
      exact h (-n).toNat hpos' hneg_mem
    · exact hn rfl
    · have hpos' : 1 ≤ n.toNat := by omega
      have hcast : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
        have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [← hcast] at hmem
      exact h n.toNat hpos' hmem

/-- Every element `α ∈ F \ ℝ` preserving `L.lattice` satisfies a quadratic equation
    `α² + p α + q = 0` over `ℚ` (in fact over `ℤ` since `L.lattice ≃ ℤ²`!).
    More directly: `α` has a nonzero rational trace and norm, so for any `(a, b) ∈ ℤ² \ {(0,0)}`,
    `(a + b α)` divides a nonzero integer in `ℤ[α]`, hence `((a + b α) * u) ∈ L.lattice`
    implies `M * u ∈ L.lattice` for some nonzero `M : ℤ`! -/
theorem cm_order_faithful_on_non_torsion {F : Subfield ℂ}
    (hF : IsImaginaryQuadraticField F) (L : PeriodPair)
    {α : ℂ} (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    {u : ℝ} (hnontors : ∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice) :
    ∀ a b : ℤ, (((a : ℂ) + (b : ℂ) * α) * (u : ℂ)) ∈ L.lattice → a = 0 ∧ b = 0 := by
  -- Express `α²` as a ℚ-linear combination of `1` and `α`: `α² = c₀ + c₁ α`.
  obtain ⟨hdim, _, _, _⟩ := hF
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
  let v : Fin 2 → F := ![⟨1, F.one_mem⟩, ⟨α, hαF⟩]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (c 0 : ℂ) * 1 + (c 1 : ℂ) * α = 0 := by
      have h1 := congrArg (fun z : F => (z : ℂ)) hc
      simpa [Fin.sum_univ_two, v, Rat.smul_def] using h1
    have h2 := congrArg Complex.im h0
    simp [Complex.add_im, Complex.mul_im] at h2
    have hc1 : c 1 = 0 := h2.resolve_right hαim
    simp [hc1] at h0
    have hc0 : c 0 = 0 := h0
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hα2_mem : (⟨α ^ 2, F.pow_mem hαF 2⟩ : F) ∈ Submodule.span ℚ (Set.range v) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hα2_mem
  obtain ⟨c, hc⟩ := hα2_mem
  have hquad : α ^ 2 = (c 0 : ℂ) + (c 1 : ℂ) * α := by
    have h1 := congrArg (fun z : F => (z : ℂ)) hc
    have h2 : (c 0 : ℂ) * 1 + (c 1 : ℂ) * α = α ^ 2 := by
      simpa [Fin.sum_univ_two, v, Rat.smul_def] using h1
    linear_combination -h2
  -- Clear denominators of `c 0, c 1` with `d = (c 0).den * (c 1).den`:
  -- `d * α² = p + q * α` with `p, q : ℤ`!
  let d : ℤ := ((c 0).den : ℤ) * ((c 1).den : ℤ)
  have hd_pos : 0 < d := by
    have h0 : 0 < ((c 0).den : ℤ) := by exact_mod_cast (c 0).pos
    have h1 : 0 < ((c 1).den : ℤ) := by exact_mod_cast (c 1).pos
    exact mul_pos h0 h1
  let p : ℤ := (c 0).num * ((c 1).den : ℤ)
  let q : ℤ := (c 1).num * ((c 0).den : ℤ)
  have hquad_int : (d : ℂ) * α ^ 2 = (p : ℂ) + (q : ℂ) * α := by
    have h0 : ((c 0).num : ℂ) = (c 0 : ℂ) * ((c 0).den : ℂ) := by
      exact_mod_cast (Rat.mul_den_eq_num (c 0)).symm
    have h1 : ((c 1).num : ℂ) = (c 1 : ℂ) * ((c 1).den : ℂ) := by
      exact_mod_cast (Rat.mul_den_eq_num (c 1)).symm
    have hdp : (p : ℂ) = (d : ℂ) * (c 0 : ℂ) := by
      dsimp [p, d]; push_cast; rw [h0]; ring
    have hdq : (q : ℂ) = (d : ℂ) * (c 1 : ℂ) := by
      dsimp [q, d]; push_cast; rw [h1]; ring
    rw [hdp, hdq, hquad]; ring
  -- Now given `((a + b α) * u) ∈ L.lattice`, multiply by `(d * a + q * b - d * b * α)`:
  -- `(d * a + q * b - d * b * α) * (a + b * α) = d * a² + q * a * b - p * b²` (an integer `M`!).
  intro a b hmem
  let z := ((a : ℂ) + (b : ℂ) * α) * (u : ℂ)
  have hz : z ∈ L.lattice := hmem
  have hαz : α * z ∈ L.lattice := hαL z hz
  have hcomb : (((d * a + q * b : ℤ) : ℂ) * z - ((d * b : ℤ) : ℂ) * (α * z)) ∈ L.lattice := by
    have h1 : ((d * a + q * b : ℤ) : ℂ) * z ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (d * a + q * b) hz
    have h2 : ((d * b : ℤ) : ℂ) * (α * z) ∈ L.lattice := by
      simpa [zsmul_eq_mul] using L.lattice.smul_mem (d * b) hαz
    exact L.lattice.sub_mem h1 h2
  let M : ℤ := d * a ^ 2 + q * a * b - p * b ^ 2
  have hMeq : (((d * a + q * b : ℤ) : ℂ) * z - ((d * b : ℤ) : ℂ) * (α * z)) =
      (M : ℂ) * (u : ℂ) := by
    dsimp [z, M]
    push_cast
    linear_combination -(b : ℂ) ^ 2 * (u : ℂ) * hquad_int
  rw [hMeq] at hcomb
  have hM0 : M = 0 := by
    by_contra hne
    exact hnontors M hne hcomb
  -- Since `α.im ≠ 0`, `M = d a² + q a b - p b² = 0` forces `a = 0 ∧ b = 0`!
  -- Indeed, `((d * a + q * b - d * b * α) * (a + b * α)) = M = 0`, so either `a + b α = 0`
  -- or `d a + q b - d b α = 0`, and in BOTH cases taking `.im` gives `b = 0` and then `a = 0`!
  have hprod0 : (((d * a + q * b : ℤ) : ℂ) - ((d * b : ℤ) : ℂ) * α) *
      ((a : ℂ) + (b : ℂ) * α) = 0 := by
    have h1 : (((d * a + q * b : ℤ) : ℂ) - ((d * b : ℤ) : ℂ) * α) *
        ((a : ℂ) + (b : ℂ) * α) = (M : ℂ) := by
      dsimp [M]; push_cast; linear_combination -(b : ℂ) ^ 2 * hquad_int
    rw [h1, hM0]; simp
  rcases mul_eq_zero.mp hprod0 with hleft | hright
  · have him := congrArg Complex.im hleft
    simp [Complex.sub_im, Complex.mul_im] at him
    have hb0 : b = 0 := (him.resolve_right hαim).resolve_left hd_pos.ne'
    subst hb0
    simp at hleft
    have ha0 : a = 0 := hleft.resolve_left hd_pos.ne'
    exact ⟨ha0, rfl⟩
  · have him := congrArg Complex.im hright
    simp [Complex.add_im, Complex.mul_im] at him
    have hb0 : b = 0 := him.resolve_right hαim
    subst hb0
    simp at hright
    exact ⟨hright, rfl⟩

end EllipticLog.PeriodReduction
