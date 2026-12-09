import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Complex.Basic
import ChallengeDefs
import Mathlib.Tactic

/-!
# Imaginary Quadratic Field & Single-Place Archimedean Norm Lower Bound (Section 3, e = 1)

For any imaginary quadratic subfield `F ⊆ ℂ` (`IsImaginaryQuadraticField F`):
1. `eq_rat_of_mem_imagQuad_of_im_eq_zero`: `F ∩ ℝ = ℚ` — every real element of an imaginary
   quadratic field is rational.
2. `one_le_norm_of_isIntegral_imagQuad`: every nonzero algebraic integer `β ∈ F` satisfies
   `1 ≤ ‖β‖` (the single-archimedean-place property used in Lemma 3.1(c) and Proposition 5.3).
-/

namespace EllipticLog.CMArithmeticCore

/-- In an imaginary quadratic field `F ⊆ ℂ`, every real element `x ∈ F` (`x.im = 0`) is rational. -/
theorem mem_range_ratCast_of_mem_imagQuad_of_im_eq_zero {F : Subfield ℂ}
    (hF : IsImaginaryQuadraticField F) {x : ℂ} (hxF : x ∈ F) (hxim : x.im = 0) :
    ∃ q : ℚ, (q : ℂ) = x := by
  obtain ⟨hdim, α, hαF, hαim⟩ := hF
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
  -- `1` and `α` are ℚ-linearly independent in `F` because `α.im ≠ 0`.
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
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  -- Since `finrank ℚ F = 2`, `{1, α}` spans `F`.
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hx_mem : (⟨x, hxF⟩ : F) ∈ Submodule.span ℚ (Set.range v) := by
    rw [hspan]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
  obtain ⟨c, hc⟩ := hx_mem
  have h0 : (c 0 : ℂ) * 1 + (c 1 : ℂ) * α = x := by
    have h1 := congrArg (fun z : F => (z : ℂ)) hc
    simpa [Fin.sum_univ_two, v, Rat.smul_def] using h1
  have h2 := congrArg Complex.im h0
  simp [Complex.add_im, Complex.mul_im, hxim] at h2
  have hc1 : c 1 = 0 := h2.resolve_right hαim
  refine ⟨c 0, ?_⟩
  simp [hc1] at h0
  exact h0

/-- For any `β ∈ ℂ` that is integral over `ℤ` and satisfies `β = (q : ℂ)` for `q : ℚ`, `q` is an integer. -/
lemma exists_int_of_rat_isIntegral {q : ℚ} (hint : IsIntegral ℤ (q : ℂ)) :
    ∃ n : ℤ, (n : ℚ) = q := by
  have hint_q : IsIntegral ℤ q := by
    obtain ⟨p, hpmonic, hpeval⟩ := hint
    refine ⟨p, hpmonic, ?_⟩
    have hcast : ((Polynomial.aeval q p : ℚ) : ℂ) = 0 := by
      have hmap : Polynomial.aeval (q : ℂ) p = ((Polynomial.aeval q p : ℚ) : ℂ) := by
        simpa using (Polynomial.aeval_algebraMap_apply ℂ q p)
      rw [← hmap]
      exact hpeval
    exact_mod_cast hcast
  exact IsIntegrallyClosed.isIntegral_iff.mp hint_q

/-- Single-archimedean-place lower bound (Section 3 & Proposition 5.3):
    Every nonzero algebraic integer `β` in an imaginary quadratic field `F ⊆ ℂ`
    satisfies `1 ≤ ‖β‖`. -/
theorem one_le_norm_of_isIntegral_imagQuad {F : Subfield ℂ}
    (hF : IsImaginaryQuadraticField F) {β : ℂ} (hβF : β ∈ F)
    (hint : IsIntegral ℤ β) (hne : β ≠ 0) :
    1 ≤ ‖β‖ := by
  by_cases him : β.im = 0
  · obtain ⟨q, hq⟩ := mem_range_ratCast_of_mem_imagQuad_of_im_eq_zero hF hβF him
    rw [← hq] at hint hne ⊢
    obtain ⟨n, hn⟩ := exists_int_of_rat_isIntegral hint
    rw [← hn] at hne ⊢
    have hn_ne : n ≠ 0 := by
      intro h0; subst h0; simp at hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
      exact_mod_cast this
    simpa [Complex.norm_intCast] using h1
  · -- `β ∉ ℝ`: `1, β` form a ℚ-basis of `F`, so `β²` is a ℚ-linear combination of `1` and `β`.
    -- Actually, we directly show `minpoly ℚ β` has degree 2 and integer coefficients,
    -- with constant term `b = ‖β‖² ∈ ℤ \ {0}`, so `‖β‖² ≥ 1`!
    obtain ⟨hdim, _, _, _⟩ := hF
    have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by omega)
    let v : Fin 2 → F := ![⟨1, F.one_mem⟩, ⟨β, hβF⟩]
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : (c 0 : ℂ) * 1 + (c 1 : ℂ) * β = 0 := by
        have h1 := congrArg (fun z : F => (z : ℂ)) hc
        simpa [Fin.sum_univ_two, v, Rat.smul_def] using h1
      have h2 := congrArg Complex.im h0
      simp [Complex.add_im, Complex.mul_im] at h2
      have hc1 : c 1 = 0 := h2.resolve_right him
      simp [hc1] at h0
      have hc0 : c 0 = 0 := h0
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    have hβ2_mem : (⟨β ^ 2, F.pow_mem hβF 2⟩ : F) ∈ Submodule.span ℚ (Set.range v) := by
      rw [hspan]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hβ2_mem
    obtain ⟨c, hc⟩ := hβ2_mem
    have hquad : β ^ 2 - (c 1 : ℂ) * β - (c 0 : ℂ) = 0 := by
      have h1 := congrArg (fun z : F => (z : ℂ)) hc
      have h2 : (c 0 : ℂ) * 1 + (c 1 : ℂ) * β = β ^ 2 := by
        simpa [Fin.sum_univ_two, v, Rat.smul_def] using h1
      linear_combination -h2
    -- Since `β.im ≠ 0`, `β` is not rational, so `X² - c 1 X - c 0` IS `minpoly ℚ β`!
    let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (c 1) * Polynomial.X - Polynomial.C (c 0)
    have hP_monic : P.Monic := by
      dsimp [P]
      monicity!
    have hP_eval : Polynomial.aeval β P = 0 := by
      dsimp [P]
      simpa [map_sub, map_mul, map_pow] using hquad
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]
      compute_degree!
    have hmin_dvd : minpoly ℚ β ∣ P := minpoly.dvd ℚ β hP_eval
    have hmin_deg_ge : 2 ≤ (minpoly ℚ β).natDegree := by
      by_contra hlt
      push Not at hlt
      have hintQ : IsIntegral ℚ β := hint.tower_top
      have hpos : 0 < (minpoly ℚ β).natDegree := minpoly.natDegree_pos hintQ
      have hdeg1 : (minpoly ℚ β).natDegree = 1 := by omega
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hmon : (minpoly ℚ β).Monic := minpoly.monic hintQ
      have hlc : (minpoly ℚ β).coeff 1 = 1 := by
        rw [← hdeg1]; exact hmon.leadingCoeff
      have hroot : Polynomial.aeval β (minpoly ℚ β) = 0 := minpoly.aeval ℚ β
      rw [hlin, hlc] at hroot
      simp only [map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one, one_mul, eq_ratCast] at hroot
      have hβ_rat : β = -((minpoly ℚ β).coeff 0 : ℂ) := by linear_combination hroot
      have : β.im = 0 := by rw [hβ_rat]; simp
      exact him this
    have hP_eq : P = minpoly ℚ β := by
      have hdeg_le : (minpoly ℚ β).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_le_of_dvd hmin_dvd hP_monic.ne_zero
      have hdeg_eq : (minpoly ℚ β).natDegree = P.natDegree := by omega
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic hint.tower_top) hP_monic hmin_dvd hdeg_eq.ge
    -- By Gauss's lemma (`minpoly.isIntegrallyClosed_eq_field_fractions`), `minpoly ℚ β` is the
    -- cast of `minpoly ℤ β`, so `c 0 = -(P.coeff 0)` is an integer!
    have hmin_int : (minpoly ℤ β).map (algebraMap ℤ ℚ) = minpoly ℚ β :=
      (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hint).symm
    have hc0_int : ∃ n : ℤ, (n : ℚ) = -c 0 := by
      refine ⟨(minpoly ℤ β).coeff 0, ?_⟩
      have h0 := congrArg (fun f : Polynomial ℚ => f.coeff 0) (hmin_int.trans hP_eq.symm)
      simp [P, Polynomial.coeff_map] at h0
      exact h0
    obtain ⟨n, hn⟩ := hc0_int
    -- Now compute `‖β‖² = -c 0 = n`: take imaginary part of `β² - c 1 β - c 0 = 0` → `2 β.re = c 1`!
    have hre : 2 * β.re = (c 1 : ℝ) := by
      have h2 := congrArg Complex.im hquad
      simp [sq, Complex.mul_im, Complex.sub_im] at h2
      have hfac : β.im * (2 * β.re - (c 1 : ℝ)) = 0 := by linarith
      have := (mul_eq_zero.mp hfac).resolve_left him
      linarith
    have hnorm_sq : ‖β‖ ^ 2 = (n : ℝ) := by
      have h2 := congrArg Complex.re hquad
      simp [sq, Complex.mul_re, Complex.sub_re] at h2
      have hn_real : (n : ℝ) = -(c 0 : ℝ) := by exact_mod_cast hn
      rw [Complex.sq_norm, Complex.normSq_apply]
      rw [← hre] at h2
      linarith
    have hn_pos : 0 < n := by
      have hpos : (0 : ℝ) < (n : ℝ) := by
        rw [← hnorm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      exact_mod_cast hpos
    have hnorm_sq_ge1 : (1 : ℝ) ≤ ‖β‖ ^ 2 := by
      rw [hnorm_sq]
      exact_mod_cast hn_pos
    nlinarith [norm_nonneg β]

end EllipticLog.CMArithmeticCore
