import EllipticLog.CMArithmeticCore
import EllipticLog.WeierstrassSigma
import EllipticLog.WeierstrassAddition
import EllipticLog.HeightQuadCore
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

/-!
# CM Endomorphism Rationality & Integral Projective Coordinate Bounds (Section 3, Lemma 3.1(b))

Proves for both `e = 1` (CM by an imaginary quadratic field `F ⊆ ℂ`) and `e = 2` (rational case `ℚ`):
1. `even_elliptic_eq_rat_weierstrassP`: For any `L : PeriodPair` and nonzero `α : ℂ` preserving
   `L.lattice`, `z ↦ L.weierstrassP (α * z)` is a rational function of `L.weierstrassP z`.
2. `cm_endomorphism_mem_subfield`: If `L.g₂, L.g₃ ∈ F` and `α ∈ F \ {0}` preserves `L.lattice`,
   the rational function `P / Q` has coprime polynomials `P, Q ∈ F[X]`, and consequently
   `L.weierstrassP u ∈ F ∧ L.derivWeierstrassP u / 2 ∈ F` implies
   `L.weierstrassP (α * u) ∈ F ∧ L.derivWeierstrassP (α * u) / 2 ∈ F` (for `α * u ∉ L.lattice`).
3. `exists_integral_proj_rep_of_naiveHeight`: For any short Weierstrass curve `y² = x³ + A x + B`
   (`A, B ∈ ℤ`) and any `F`-rational affine point `(x, y)` (for `F = ℚ` or any imaginary quadratic
   field `F ⊆ ℂ`), there exists an integral projective representative `(X, Y, Z) ∈ F³` with
   `Z ≠ 0`, `X / Z = x`, `Y / Z = y`, and
   `max ‖X‖ (max ‖Y‖ ‖Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight)`.
-/

namespace EllipticLog.CMRationality

open Complex Filter Topology Set Polynomial
open scoped BigOperators Classical

/-! ### Section 1: Fundamental Parallelogram, Removable Singularities, and Helpers -/

/-- Every `z : ℂ` is within `‖L.ω₁‖ + ‖L.ω₂‖` of a lattice point `ω ∈ L.lattice`. -/
private lemma exists_lattice_sub_norm_le (L : PeriodPair) (z : ℂ) :
    ∃ ω : L.lattice, ‖z - ω‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ := by
  let c := L.basis.repr z
  let n₁ : ℤ := ⌊c 0⌋
  let n₂ : ℤ := ⌊c 1⌋
  let ω_val : ℂ := n₁ • L.ω₁ + n₂ • L.ω₂
  have hω_mem : ω_val ∈ L.lattice :=
    add_mem (Submodule.smul_mem _ n₁ L.ω₁_mem_lattice) (Submodule.smul_mem _ n₂ L.ω₂_mem_lattice)
  refine ⟨⟨ω_val, hω_mem⟩, ?_⟩
  have hz : z = c 0 • L.ω₁ + c 1 • L.ω₂ := by
    have h := L.basis.sum_repr z
    rw [Fin.sum_univ_two, L.basis_zero, L.basis_one] at h
    exact h.symm
  have hdiff : z - ω_val = (c 0 - (n₁ : ℝ)) • L.ω₁ + (c 1 - (n₂ : ℝ)) • L.ω₂ := by
    rw [hz]
    simp only [ω_val, zsmul_eq_mul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_intCast]
    ring
  rw [hdiff]
  have h1 : 0 ≤ c 0 - (n₁ : ℝ) := sub_nonneg.mpr (Int.floor_le (c 0))
  have h1' : c 0 - (n₁ : ℝ) ≤ 1 := le_of_lt (by linarith [Int.lt_floor_add_one (c 0)])
  have h2 : 0 ≤ c 1 - (n₂ : ℝ) := sub_nonneg.mpr (Int.floor_le (c 1))
  have h2' : c 1 - (n₂ : ℝ) ≤ 1 := le_of_lt (by linarith [Int.lt_floor_add_one (c 1)])
  calc ‖(c 0 - (n₁ : ℝ)) • L.ω₁ + (c 1 - (n₂ : ℝ)) • L.ω₂‖
      ≤ ‖(c 0 - (n₁ : ℝ)) • L.ω₁‖ + ‖(c 1 - (n₂ : ℝ)) • L.ω₂‖ := norm_add_le _ _
    _ = |c 0 - (n₁ : ℝ)| * ‖L.ω₁‖ + |c 1 - (n₂ : ℝ)| * ‖L.ω₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (c 0 - (n₁ : ℝ)) * ‖L.ω₁‖ + (c 1 - (n₂ : ℝ)) * ‖L.ω₂‖ := by
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ 1 * ‖L.ω₁‖ + 1 * ‖L.ω₂‖ := by
        gcongr
    _ = ‖L.ω₁‖ + ‖L.ω₂‖ := by ring

/-- If `f` is analytic on a punctured neighborhood of `z₀` and tends to a finite limit `c` along
    `𝓝[≠] z₀`, then `Function.update f z₀ c` is analytic (hence differentiable) at `z₀`. -/
private lemma analyticAt_update_of_tendsto {f : ℂ → ℂ} {z₀ c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z)
    (htend : Tendsto f (𝓝[≠] z₀) (𝓝 c)) :
    AnalyticAt ℂ (Function.update f z₀ c) z₀ := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hf, self_mem_nhdsWithin] with z hzd hzne
    have heq : Function.update f z₀ c =ᶠ[𝓝 z] f := by
      filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds hzne] with w hw
      exact Function.update_of_ne hw c f
    exact hzd.congr_of_eventuallyEq heq
  · rw [continuousAt_iff_punctured_nhds]
    simp only [Function.update_self]
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Function.update_of_ne hz c f).symm

/-- `L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2` for all `z`. -/
private lemma weierstrassP_eq_except_zero_add (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at h
  exact h.symm

/-- `z ^ 2 * L.weierstrassP z = 1 + z ^ 2 * L.weierstrassPExcept 0 z` for `z ≠ 0`. -/
private lemma sq_mul_weierstrassP_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    z ^ 2 * L.weierstrassP z = 1 + z ^ 2 * L.weierstrassPExcept 0 z := by
  rw [weierstrassP_eq_except_zero_add]
  field_simp [hz]
  ring

/-- `L.weierstrassPExcept 0` is even. -/
private lemma weierstrassPExcept_zero_neg (L : PeriodPair) (z : ℂ) :
    L.weierstrassPExcept 0 (-z) = L.weierstrassPExcept 0 z := by
  have h := L.weierstrassPExcept_neg 0 z
  simpa using h

/-- The derivative of an even analytic function at `0` is `0`. -/
private lemma deriv_eq_zero_of_even_nhds {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0)
    (heven : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g (-z) = g z) :
    deriv g 0 = 0 := by
  have hneg : HasDerivAt (fun z : ℂ => g (-z)) (-deriv g 0) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have h2 : HasDerivAt g (deriv g (-0)) (-0) := by simpa using hg.hasDerivAt
    simpa [Function.comp_def] using h2.comp (0 : ℂ) h1
  have heq : (fun z : ℂ => g (-z)) =ᶠ[𝓝 (0 : ℂ)] g := by
    rw [eventually_nhdsWithin_iff] at heven
    filter_upwards [heven] with z hz
    by_cases h0 : z = 0
    · subst h0; simp
    · exact hz h0
  have huniq := (hneg.congr_of_eventuallyEq heq.symm).unique hg.hasDerivAt
  have h2 : (2 : ℂ) * deriv g 0 = 0 := by linear_combination -huniq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Section 2: Even Elliptic Functions as Rational Functions of `℘` (Theorem 1) -/

/-- Any even doubly periodic function holomorphic on `L.latticeᶜ` with a pole of order at most
    `2 * k` at `0` is a polynomial of degree at most `k` in `L.weierstrassP`. -/
private theorem even_doubly_periodic_eq_poly_weierstrassP (L : PeriodPair) :
    ∀ k : ℕ, ∀ H : ℂ → ℂ,
      DifferentiableOn ℂ H L.latticeᶜ →
      (∀ ω : L.lattice, ∀ z ∉ L.lattice, H (z + ω) = H z) →
      (∀ z ∉ L.lattice, H (-z) = H z) →
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ (2 * k) * H z = g z) →
      ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ z ∉ L.lattice, H z = P.eval (L.weierstrassP z) := by
  intro k
  induction k with
  | zero =>
    intro H hdiff hper _ ⟨g, hg_an, hge⟩
    let Htilde : ℂ → ℂ := fun z => if z ∈ L.lattice then g 0 else H z
    have hper_tilde : ∀ ω : L.lattice, ∀ z : ℂ, Htilde (z + ω) = Htilde z := by
      intro ω z
      dsimp only [Htilde]
      have hiff : z + (ω : ℂ) ∈ L.lattice ↔ z ∈ L.lattice :=
        ⟨fun h => by simpa using sub_mem h ω.property, fun h => add_mem h ω.property⟩
      by_cases hz : z ∈ L.lattice
      · simp [hz, hiff.mpr hz]
      · have hz' : z + (ω : ℂ) ∉ L.lattice := mt hiff.mp hz
        simp [hz, hz', hper ω z hz]
    have hdiff_zero : DifferentiableAt ℂ Htilde 0 := by
      have heq : Htilde =ᶠ[𝓝 (0 : ℂ)] g := by
        rw [eventually_nhdsWithin_iff] at hge
        filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0, hge] with z hz1 hz2
        by_cases hz0 : z = 0
        · subst hz0; simp [Htilde]
        · have hzL : z ∉ L.lattice := by
            simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
              not_not] at hz1
            intro hm; exact hz0 (hz1 hm)
          have hgz := hz2 hz0
          simp only [mul_zero, pow_zero, one_mul] at hgz
          simp [Htilde, hzL, hgz]
      exact hg_an.differentiableAt.congr_of_eventuallyEq heq
    have hdiff_all : Differentiable ℂ Htilde := by
      intro z
      by_cases hz : z ∈ L.lattice
      · let ω : L.lattice := ⟨z, hz⟩
        have hshift : Htilde = fun w => Htilde (w - ω) := by
          ext w
          have := hper_tilde (-ω) w
          simpa [sub_eq_add_neg] using this.symm
        rw [hshift]
        have hd1 : HasDerivAt (fun w : ℂ => w - (ω : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
        have hd2 : DifferentiableAt ℂ Htilde (z - (ω : ℂ)) := by
          simpa [ω] using hdiff_zero
        exact hd2.comp (f := fun w : ℂ => w - (ω : ℂ)) z hd1.differentiableAt
      · have heq : Htilde =ᶠ[𝓝 z] H := by
          filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
          have hw' : w ∉ L.lattice := hw
          simp [Htilde, hw']
        exact ((hdiff z hz).differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).congr_of_eventuallyEq heq
    have hconst := WeierstrassAddition.eq_const_of_doubly_periodic_differentiable L Htilde hdiff_all hper_tilde
    refine ⟨Polynomial.C (g 0), by simp, fun z hz => ?_⟩
    have h1 := hconst z
    simp [Htilde, hz] at h1
    simpa using h1
  | succ k ih =>
    intro H hdiff hper heven ⟨g, hg_an, hge⟩
    let c : ℂ := g 0
    let H₁ : ℂ → ℂ := fun z => H z - c * L.weierstrassP z ^ (k + 1)
    have hdiff₁ : DifferentiableOn ℂ H₁ L.latticeᶜ := by
      intro z hz
      exact (hdiff z hz).sub ((L.differentiableOn_weierstrassP z hz).pow (k + 1) |>.const_mul c)
    have hper₁ : ∀ ω : L.lattice, ∀ z ∉ L.lattice, H₁ (z + ω) = H₁ z := by
      intro ω z hz
      simp only [H₁, hper ω z hz, L.weierstrassP_add_coe z ω]
    have heven₁ : ∀ z ∉ L.lattice, H₁ (-z) = H₁ z := by
      intro z hz
      simp only [H₁, heven z hz, L.weierstrassP_neg z]
    -- Show `h(z) := g z - c * (1 + z^2 * P₀ z)^(k+1)` has a zero of order ≥ 2 at 0.
    let h : ℂ → ℂ := fun z => g z - c * (1 + z ^ 2 * L.weierstrassPExcept 0 z) ^ (k + 1)
    have hh_an : AnalyticAt ℂ h 0 := by
      have hP₀ : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
      dsimp only [h]
      fun_prop
    have hh0 : h 0 = 0 := by
      simp [h, c]
    have hg_even : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g (-z) = g z := by
      have hneg_nhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (-z) ^ (2 * (k + 1)) * H (-z) = g (-z) := by
        have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp),
            by filter_upwards [self_mem_nhdsWithin] with z hz; exact neg_ne_zero.mpr hz⟩
        exact ht.eventually hge
      filter_upwards [hge, hneg_nhds,
        mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with z h1 h2 hlat hzne
      have hzL : z ∉ L.lattice := by
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
          not_not] at hlat
        intro hm; exact hzne (hlat hm)
      rw [← h2, ← h1, heven z hzL]
      have hev_pow : (-z) ^ (2 * (k + 1)) = z ^ (2 * (k + 1)) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [hev_pow]
    have hh_even : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h (-z) = h z := by
      filter_upwards [hg_even] with z hz
      simp only [h, hz, neg_sq, weierstrassPExcept_zero_neg]
    have hh_deriv0 : deriv h 0 = 0 :=
      deriv_eq_zero_of_even_nhds hh_an.differentiableAt hh_even
    -- Divide `h` twice by `z` using `dslope`:
    let h1 : ℂ → ℂ := dslope h 0
    have hh1_an : AnalyticAt ℂ h1 0 := by
      have hdiff_dslope : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ h z :=
        hh_an.eventually_analyticAt.mono fun z hz => hz.differentiableAt
      obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.mem_iff.mp hdiff_dslope
      have hdiffOn : DifferentiableOn ℂ h (Metric.ball 0 r) :=
        fun z hz => (hr hz).differentiableWithinAt
      have hd1 := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).mpr hdiffOn
      exact hd1.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
    have hh1_0 : h1 0 = 0 := by
      simp [h1, dslope_same, hh_deriv0]
    let g₁ : ℂ → ℂ := dslope h1 0
    have hg₁_an : AnalyticAt ℂ g₁ 0 := by
      have hdiff_dslope : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ h1 z :=
        hh1_an.eventually_analyticAt.mono fun z hz => hz.differentiableAt
      obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.mem_iff.mp hdiff_dslope
      have hdiffOn : DifferentiableOn ℂ h1 (Metric.ball 0 r) :=
        fun z hz => (hr hz).differentiableWithinAt
      have hd2 := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).mpr hdiffOn
      exact hd2.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
    have hg₁_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ (2 * k) * H₁ z = g₁ z := by
      filter_upwards [hge, self_mem_nhdsWithin] with z hgz hzne
      have hzh1 : z * h1 z = h z := by
        simpa [h1, hh0, sub_zero] using sub_smul_dslope h 0 z
      have hzg1 : z * g₁ z = h1 z := by
        simpa [g₁, hh1_0, sub_zero] using sub_smul_dslope h1 0 z
      have hz2g1 : z ^ 2 * g₁ z = h z := by
        calc z ^ 2 * g₁ z = z * (z * g₁ z) := by ring
          _ = z * h1 z := by rw [hzg1]
          _ = h z := hzh1
      have hpow : z ^ (2 * (k + 1)) * H₁ z = h z := by
        simp only [H₁, h, mul_sub]
        rw [hgz]
        congr 1
        have h1 : z ^ (2 * (k + 1)) * L.weierstrassP z ^ (k + 1) =
            (z ^ 2 * L.weierstrassP z) ^ (k + 1) := by
          rw [pow_mul, ← mul_pow]
        calc z ^ (2 * (k + 1)) * (c * L.weierstrassP z ^ (k + 1))
            = c * (z ^ (2 * (k + 1)) * L.weierstrassP z ^ (k + 1)) := by ring
          _ = c * (z ^ 2 * L.weierstrassP z) ^ (k + 1) := by rw [h1]
          _ = c * (1 + z ^ 2 * L.weierstrassPExcept 0 z) ^ (k + 1) := by
              rw [sq_mul_weierstrassP_eq L hzne]
      have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hzne
      apply mul_left_cancel₀ hz2_ne
      calc z ^ 2 * (z ^ (2 * k) * H₁ z)
          = z ^ (2 * (k + 1)) * H₁ z := by ring
        _ = h z := hpow
        _ = z ^ 2 * g₁ z := hz2g1.symm
    obtain ⟨P₁, hP₁_deg, hP₁_eq⟩ := ih H₁ hdiff₁ hper₁ heven₁ ⟨g₁, hg₁_an, hg₁_eq⟩
    refine ⟨P₁ + Polynomial.C c * Polynomial.X ^ (k + 1), ?_, fun z hz => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (hP₁_deg.trans (Nat.le_succ k)) ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le c (k + 1))
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have h1 := hP₁_eq z hz
      simp only [H₁] at h1
      linear_combination h1

/-- **Theorem 1 (Even doubly periodic meromorphic function = rational function of `℘`):**
    For any `L : PeriodPair` and nonzero `α : ℂ` preserving `L.lattice`, `z ↦ L.weierstrassP (α * z)`
    is a rational function of `L.weierstrassP z`. -/
theorem even_elliptic_eq_rat_weierstrassP (L : PeriodPair) (α : ℂ) (hα : α ≠ 0)
    (hlat : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ z : ℂ, z ∉ L.lattice → α * z ∉ L.lattice → Q.eval (L.weierstrassP z) ≠ 0 →
        L.weierstrassP (α * z) = P.eval (L.weierstrassP z) / Q.eval (L.weierstrassP z) := by
  -- Construct a finite set `R` of representatives for `(α⁻¹ • L.lattice) \ L.lattice` modulo `L.lattice`.
  let M : ℝ := ‖L.ω₁‖ + ‖L.ω₂‖
  let S₀ := WeierstrassSigma.smallLatticeFinset L (‖α‖ * M)
  let R : Finset ℂ := (S₀.filter fun l => α⁻¹ * (l.val : ℂ) ∉ L.lattice).image fun l => α⁻¹ * (l.val : ℂ)
  -- Define `Q(X) = ∏_{w ∈ R} (X - ℘(w))^2`.
  let Q : Polynomial ℂ := ∏ w ∈ R, (Polynomial.X - Polynomial.C (L.weierstrassP w)) ^ 2
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic R _ fun w _ => (Polynomial.monic_X_sub_C _).pow 2
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  -- Raw product function `f(z) = Q(℘(z)) * ℘(α z)` and its continuous extension `F` on `L.latticeᶜ`.
  let f : ℂ → ℂ := fun z => Q.eval (L.weierstrassP z) * L.weierstrassP (α * z)
  let F : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) f
  -- For every `z₀ ∉ L.lattice`, `f` has a finite limit along `𝓝[≠] z₀` and `F` is differentiable at `z₀`.
  have hf_diff_at : ∀ z : ℂ, z ∉ L.lattice → α * z ∉ L.lattice → DifferentiableAt ℂ f z := by
    intro z hz hαz
    have hd1 : DifferentiableAt ℂ L.weierstrassP z :=
      (L.differentiableOn_weierstrassP z hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hd2 : DifferentiableAt ℂ (fun w => L.weierstrassP (α * w)) z := by
      have hm : DifferentiableAt ℂ (fun w : ℂ => α * w) z := differentiableAt_id.const_mul α
      have hp : DifferentiableAt ℂ L.weierstrassP (α * z) :=
        (L.differentiableOn_weierstrassP (α * z) hαz).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hαz)
      exact hp.comp z hm
    have hdQ : DifferentiableAt ℂ (fun w => Q.eval (L.weierstrassP w)) z :=
      (Q.differentiable.differentiableAt).comp z hd1
    exact hdQ.mul hd2
  -- Key property: if `z₀ ∉ L.lattice` and `α * z₀ ∈ L.lattice`, there is `w₀ ∈ R` with `℘(w₀) = ℘(z₀)`.
  have hexists_w₀ : ∀ z₀ : ℂ, z₀ ∉ L.lattice → α * z₀ ∈ L.lattice →
      ∃ w₀ ∈ R, L.weierstrassP w₀ = L.weierstrassP z₀ := by
    intro z₀ hz₀ hαz₀
    obtain ⟨ω, hω_norm⟩ := exists_lattice_sub_norm_le L z₀
    let w₀ : ℂ := z₀ - ω
    have hw₀_not_lat : w₀ ∉ L.lattice := by
      intro hm
      exact hz₀ (by simpa [w₀] using add_mem hm ω.property)
    have hαw₀_lat : α * w₀ ∈ L.lattice := by
      have h : α * w₀ = α * z₀ - α * ω := by simp [w₀, mul_sub]
      rw [h]
      exact sub_mem hαz₀ (hlat ω ω.property)
    have hαw₀_ne : α * w₀ ≠ 0 :=
      mul_ne_zero hα (fun h0 => hw₀_not_lat (h0 ▸ L.lattice.zero_mem))
    let l₀ : {x : L.lattice // (x : ℂ) ≠ 0} := ⟨⟨α * w₀, hαw₀_lat⟩, hαw₀_ne⟩
    have hl₀_mem : l₀ ∈ S₀ := by
      rw [WeierstrassSigma.mem_smallLatticeFinset]
      change ‖α * w₀‖ ≤ ‖α‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hω_norm (norm_nonneg α)
    have hw₀_eq : α⁻¹ * (l₀.val : ℂ) = w₀ := by
      change α⁻¹ * (α * w₀) = w₀
      rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    have hw₀_R : w₀ ∈ R := by
      refine Finset.mem_image.mpr ⟨l₀, Finset.mem_filter.mpr ⟨hl₀_mem, ?_⟩, hw₀_eq⟩
      rwa [hw₀_eq]
    refine ⟨w₀, hw₀_R, ?_⟩
    exact L.weierstrassP_sub_coe z₀ ω
  -- For every `z₀ ∉ L.lattice`, `f` tends to a finite limit along `𝓝[≠] z₀`.
  have hf_tendsto : ∀ z₀ ∉ L.lattice, ∃ c : ℂ, Tendsto f (𝓝[≠] z₀) (𝓝 c) := by
    intro z₀ hz₀
    by_cases hαz₀ : α * z₀ ∈ L.lattice
    · obtain ⟨w₀, hw₀_R, hw₀_eq⟩ := hexists_w₀ z₀ hz₀ hαz₀
      -- Factor `Q = (X - C (℘ w₀))^2 * Q₁`.
      let Q₁ : Polynomial ℂ :=
        ∏ w ∈ R.erase w₀, (Polynomial.X - Polynomial.C (L.weierstrassP w)) ^ 2
      have hQ_fac : Q = (Polynomial.X - Polynomial.C (L.weierstrassP w₀)) ^ 2 * Q₁ := by
        dsimp only [Q, Q₁]
        exact (Finset.mul_prod_erase R _ hw₀_R).symm
      -- Near `z₀`, `((℘ z - ℘ z₀) / (z - z₀)) → ℘'(z₀)` and `(z - z₀)^2 * ℘(α z) → 1 / α^2`.
      have hslope : Tendsto (fun z => (L.weierstrassP z - L.weierstrassP z₀) / (z - z₀))
          (𝓝[≠] z₀) (𝓝 (L.derivWeierstrassP z₀)) := by
        have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP z₀) z₀ := by
          have h := ((L.differentiableOn_weierstrassP z₀ hz₀).differentiableAt
            (L.isClosed_lattice.isOpen_compl.mem_nhds hz₀)).hasDerivAt
          simpa [L.deriv_weierstrassP] using h
        rw [hasDerivAt_iff_tendsto_slope] at hd
        refine hd.congr fun z => by simp [slope_def_field]
      have hQ₁_t : Tendsto (fun z => Q₁.eval (L.weierstrassP z))
          (𝓝[≠] z₀) (𝓝 (Q₁.eval (L.weierstrassP z₀))) := by
        have hc : ContinuousAt (fun z => Q₁.eval (L.weierstrassP z)) z₀ :=
          Q₁.continuous.continuousAt.comp
            ((L.differentiableOn_weierstrassP z₀ hz₀).differentiableAt
              (L.isClosed_lattice.isOpen_compl.mem_nhds hz₀)).continuousAt
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hPα_t : Tendsto (fun z => (z - z₀) ^ 2 * L.weierstrassP (α * z))
          (𝓝[≠] z₀) (𝓝 (1 / α ^ 2)) := by
        let l₀ : L.lattice := ⟨α * z₀, hαz₀⟩
        have hP₀_cont : ContinuousAt (fun z => L.weierstrassPExcept 0 (α * (z - z₀))) z₀ := by
          have h1 : ContinuousAt (L.weierstrassPExcept 0) 0 :=
            (L.analyticAt_weierstrassPExcept 0).continuousAt
          have h2 : ContinuousAt (fun z : ℂ => α * (z - z₀)) z₀ := by fun_prop
          have h20 : α * (z₀ - z₀) = 0 := by simp
          exact (by simpa [h20] using h1 : ContinuousAt (L.weierstrassPExcept 0) (α * (z₀ - z₀))).comp (f := fun z : ℂ => α * (z - z₀)) h2
        have hlim : Tendsto (fun z => 1 / α ^ 2 + (z - z₀) ^ 2 * L.weierstrassPExcept 0 (α * (z - z₀)))
            (𝓝[≠] z₀) (𝓝 (1 / α ^ 2 + (z₀ - z₀) ^ 2 * L.weierstrassPExcept 0 (α * (z₀ - z₀)))) := by
          have hc : ContinuousAt (fun z => 1 / α ^ 2 + (z - z₀) ^ 2 * L.weierstrassPExcept 0 (α * (z - z₀))) z₀ :=
            continuousAt_const.add (((continuousAt_id.sub continuousAt_const).pow 2).mul hP₀_cont)
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hzne
        have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
        have hper_α : L.weierstrassP (α * z) = L.weierstrassP (α * (z - z₀)) := by
          have h : α * z = α * (z - z₀) + (l₀ : ℂ) := by dsimp only [l₀]; ring
          rw [h, L.weierstrassP_add_coe]
        rw [hper_α, weierstrassP_eq_except_zero_add]
        field_simp [hα, hsub_ne]
        ring
      refine ⟨L.derivWeierstrassP z₀ ^ 2 * Q₁.eval (L.weierstrassP z₀) * (1 / α ^ 2), ?_⟩
      have hprod := ((hslope.pow 2).mul hQ₁_t).mul hPα_t
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzne
      have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
      simp only [f, hQ_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hw₀_eq]
      field_simp [hsub_ne]
    · refine ⟨f z₀, (hf_diff_at z₀ hz₀ hαz₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  -- `F` agrees with `f` wherever `α * z ∉ L.lattice`.
  have hF_eq_f : ∀ z : ℂ, z ∉ L.lattice → α * z ∉ L.lattice → F z = f z := by
    intro z hz hαz
    exact ((hf_diff_at z hz hαz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  -- `F` is differentiable on `L.latticeᶜ`.
  have hF_diff : DifferentiableOn ℂ F L.latticeᶜ := by
    intro z₀ hz₀
    obtain ⟨c, hc⟩ := hf_tendsto z₀ hz₀
    have hFc : F z₀ = c := hc.limUnder_eq
    have hlat_nhds : ∀ᶠ z in 𝓝 z₀, z ∉ L.lattice :=
      L.isClosed_lattice.isOpen_compl.mem_nhds hz₀
    have hαlat_punct : ∀ᶠ z in 𝓝[≠] z₀, α * z ∉ L.lattice := by
      have h1 : ∀ᶠ w in 𝓝 (α * z₀), w ∈ ((L.lattice : Set ℂ) \ {α * z₀})ᶜ :=
        L.compl_lattice_sdiff_singleton_mem_nhds (α * z₀)
      have h2 : ContinuousAt (fun z : ℂ => α * z) z₀ := continuousAt_const.mul continuousAt_id
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.eventually h1), self_mem_nhdsWithin] with z hz hzne
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz
      intro hm
      exact hzne (mul_left_cancel₀ hα (hz hm))
    have hf_diff_punct : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hlat_nhds, hαlat_punct] with z hz1 hz2
      exact hf_diff_at z hz1 hz2
    have hupd_an : AnalyticAt ℂ (Function.update f z₀ c) z₀ :=
      analyticAt_update_of_tendsto hf_diff_punct hc
    have hF_ev : F =ᶠ[𝓝 z₀] Function.update f z₀ c := by
      rw [eventually_nhdsWithin_iff] at hαlat_punct
      filter_upwards [hlat_nhds, hαlat_punct] with z hz1 hz2
      by_cases hzz : z = z₀
      · subst hzz; simp [hFc]
      · simp [Function.update_of_ne hzz, hF_eq_f z hz1 (hz2 hzz)]
    exact (hupd_an.differentiableAt.congr_of_eventuallyEq hF_ev).differentiableWithinAt
  -- `F` is doubly periodic on `L.latticeᶜ`.
  have hF_per : ∀ ω : L.lattice, ∀ z ∉ L.lattice, F (z + ω) = F z := by
    intro ω z hz
    obtain ⟨c, hc⟩ := hf_tendsto z hz
    have htr : Tendsto (fun w : ℂ => w - (ω : ℂ)) (𝓝[≠] (z + (ω : ℂ))) (𝓝[≠] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun w : ℂ => w - (ω : ℂ)) (z + (ω : ℂ)) :=
          continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ z + (ω : ℂ) := hw
        intro h0
        have h0' : w - (ω : ℂ) = z := h0
        exact hne (by linear_combination h0')
    have hcomp : Tendsto f (𝓝[≠] (z + (ω : ℂ))) (𝓝 c) := by
      refine (hc.comp htr).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w _
      simp only [Function.comp_def, f, L.weierstrassP_sub_coe]
      have hαω : α * (w - ω) = α * w - α * ω := by ring
      rw [hαω]
      congr 1
      exact L.weierstrassP_sub_coe (α * w) ⟨α * ω, hlat ω ω.property⟩
    rw [show F (z + ω) = c from hcomp.limUnder_eq, show F z = c from hc.limUnder_eq]
  -- `F` is even on `L.latticeᶜ`.
  have hF_even : ∀ z ∉ L.lattice, F (-z) = F z := by
    intro z hz
    obtain ⟨c, hc⟩ := hf_tendsto z hz
    have hneg : Tendsto (fun w : ℂ => -w) (𝓝[≠] (-z)) (𝓝[≠] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun w : ℂ => -w) (-z) := continuousAt_id.neg
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ -z := hw
        intro h0
        have h0' : -w = z := h0
        exact hne (by linear_combination -h0')
    have hcomp : Tendsto f (𝓝[≠] (-z)) (𝓝 c) := by
      refine (hc.comp hneg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w _
      simp only [Function.comp_def, f, L.weierstrassP_neg, mul_neg]
    rw [show F (-z) = c from hcomp.limUnder_eq, show F z = c from hc.limUnder_eq]
  -- `F` has a pole of order at most `2 * (Q.natDegree + 1)` at `0`.
  let k : ℕ := Q.natDegree + 1
  let u : ℂ → ℂ := fun z => 1 + z ^ 2 * L.weierstrassPExcept 0 z
  let v : ℂ → ℂ := fun z => 1 / α ^ 2 + z ^ 2 * L.weierstrassPExcept 0 (α * z)
  let g : ℂ → ℂ := fun z =>
    (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z ^ (2 * (Q.natDegree - i)) * u z ^ i) * v z
  have hg_an : AnalyticAt ℂ g 0 := by
    have hu : AnalyticAt ℂ u 0 := by
      have hP₀ := L.analyticAt_weierstrassPExcept 0
      dsimp only [u]; fun_prop
    have hv : AnalyticAt ℂ v 0 := by
      have hP₀ : AnalyticAt ℂ (fun z => L.weierstrassPExcept 0 (α * z)) 0 :=
        (by simpa using L.analyticAt_weierstrassPExcept 0 : AnalyticAt ℂ (L.weierstrassPExcept 0) (α * 0)).fun_comp
          (f := fun z => α * z) (analyticAt_const.fun_mul analyticAt_id)
      dsimp only [v]; fun_prop
    dsimp only [g]
    have hsum : AnalyticAt ℂ
        (fun z => ∑ i ∈ Finset.range (Q.natDegree + 1),
          Q.coeff i * z ^ (2 * (Q.natDegree - i)) * u z ^ i) 0 := by
      fun_prop
    exact hsum.mul hv
  have hg_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ (2 * k) * F z = g z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      L.compl_lattice_sdiff_singleton_mem_nhds 0
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), α * z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
      have hc : ContinuousAt (fun z : ℂ => α * z) 0 := continuousAt_const.mul continuousAt_id
      have h0 : α * (0 : ℂ) = 0 := mul_zero α
      exact hc.eventually (by dsimp only; rw [h0]; exact L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      self_mem_nhdsWithin] with z hz1 hz2 hzne
    have hzL : z ∉ L.lattice := by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz1
      intro hm; exact hzne (hz1 hm)
    have hαzL : α * z ∉ L.lattice := by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz2
      intro hm; exact mul_ne_zero hα hzne (hz2 hm)
    rw [hF_eq_f z hzL hαzL]
    dsimp only [f, g, k]
    have hv_eq : z ^ 2 * L.weierstrassP (α * z) = v z := by
      rw [weierstrassP_eq_except_zero_add]
      dsimp only [v]
      have hne : z ≠ 0 := hzne
      field_simp [hα, hne]
      ring
    have hQ_eq : z ^ (2 * Q.natDegree) * Q.eval (L.weierstrassP z) =
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z ^ (2 * (Q.natDegree - i)) * u z ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ Q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsplit : z ^ (2 * Q.natDegree) = z ^ (2 * (Q.natDegree - i)) * (z ^ 2) ^ i := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      rw [hsplit]
      calc z ^ (2 * (Q.natDegree - i)) * (z ^ 2) ^ i * (Q.coeff i * L.weierstrassP z ^ i)
          = Q.coeff i * z ^ (2 * (Q.natDegree - i)) * (z ^ 2 * L.weierstrassP z) ^ i := by
              rw [mul_pow]; ring
        _ = Q.coeff i * z ^ (2 * (Q.natDegree - i)) * u z ^ i := by
              rw [sq_mul_weierstrassP_eq L hzne]
    calc z ^ (2 * (Q.natDegree + 1)) * (Q.eval (L.weierstrassP z) * L.weierstrassP (α * z))
        = (z ^ (2 * Q.natDegree) * Q.eval (L.weierstrassP z)) * (z ^ 2 * L.weierstrassP (α * z)) := by
            ring
      _ = (∑ i ∈ Finset.range (Q.natDegree + 1),
            Q.coeff i * z ^ (2 * (Q.natDegree - i)) * u z ^ i) * v z := by
            rw [hQ_eq, hv_eq]
  -- Apply `even_doubly_periodic_eq_poly_weierstrassP` to `F`.
  obtain ⟨P, _, hP_eq⟩ := even_doubly_periodic_eq_poly_weierstrassP L k F hF_diff hF_per hF_even ⟨g, hg_an, hg_eq⟩
  refine ⟨P, Q, hQ_ne, fun z hz hαz hQz => ?_⟩
  have h1 := hP_eq z hz
  rw [hF_eq_f z hz hαz] at h1
  dsimp only [f] at h1
  exact eq_div_of_mul_eq hQz (by rw [mul_comm]; exact h1)



/-! ### Section 3: CM Endomorphism Rationality over Subfield `F` (Theorem 2) -/

/-- `iteratedDeriv n` of `fun z => z ^ 2 * f z` at `0` for `n ≥ 2` and `f` analytic at `0`. -/
private lemma iteratedDeriv_sq_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (fun z : ℂ => z ^ 2 * f z) 0 =
      (n : ℂ) * ((n : ℂ) - 1) * iteratedDeriv (n - 2) f 0 := by
  have h1 : ContDiffAt ℂ n (fun z : ℂ => z ^ 2) 0 := by fun_prop
  have h2 : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1 h2]
  have hsq : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => z ^ 2) 0 = if i = 2 then 2 else 0 := by
    intro i
    have hpoly : (fun z : ℂ => z ^ 2) = fun z => Polynomial.eval z (Polynomial.X ^ 2 : Polynomial ℂ) := by
      ext z; simp
    rw [hpoly]
    have hd1 : deriv (fun w : ℂ => Polynomial.eval w (Polynomial.X ^ 2)) = fun w : ℂ => 2 * w := by
      ext w
      have hd : HasDerivAt (fun u : ℂ => u ^ 2) (2 * w ^ (2 - 1) * 1) w := (hasDerivAt_id' w).fun_pow 2
      simp [hd.deriv]
    have hd2 : iteratedDeriv 2 (fun w : ℂ => Polynomial.eval w (Polynomial.X ^ 2)) = fun _ => (2 : ℂ) := by
      ext w
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have hd : HasDerivAt (fun u : ℂ => 2 * u) 2 w := by
        simpa using (hasDerivAt_id w).const_mul 2
      exact hd.deriv
    match i with
    | 0 => simp
    | 1 => rw [iteratedDeriv_one, hd1]; simp
    | 2 => rw [hd2]; simp
    | k + 3 =>
      have hcomp : iteratedDeriv (k + 3) (fun z : ℂ => Polynomial.eval z (Polynomial.X ^ 2)) =
          iteratedDeriv (k + 1) (iteratedDeriv 2 (fun z : ℂ => Polynomial.eval z (Polynomial.X ^ 2))) := by
        have hadd : k + 3 = (k + 1) + 2 := by omega
        rw [hadd]
        simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hcomp, hd2]
      have hconst : iteratedDeriv (k + 1) (fun _ : ℂ => (2 : ℂ)) 0 = 0 := by
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℂ => (2 : ℂ)) = fun _ => 0 := by ext z; simp
        rw [h0]
        simp
      simp [hconst]
  rw [Finset.sum_eq_single 2]
  · simp only [hsq 2, ↓reduceIte]
    have hch : (n.choose 2 : ℂ) * 2 = (n : ℂ) * ((n : ℂ) - 1) := by
      have hnat : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have hcast : ((n.choose 2 * 2 : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      exact hcast
    rw [hch]
  · intro i _ hi2
    simp [hsq i, hi2]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- The local ODE satisfied by `P₀ = L.weierstrassPExcept 0` near `0`:
    `z ^ 2 * P₀''(z) - 12 * P₀(z) = 6 * z ^ 2 * P₀(z) ^ 2 - (L.g₂ / 2) * z ^ 2`. -/
private lemma weierstrassPExcept_zero_ode (L : PeriodPair) :
    (fun z : ℂ => z ^ 2 * iteratedDeriv 2 (L.weierstrassPExcept 0) z - 12 * L.weierstrassPExcept 0 z)
      =ᶠ[𝓝 (0 : ℂ)]
    (fun z : ℂ => 6 * z ^ 2 * (L.weierstrassPExcept 0 z * L.weierstrassPExcept 0 z) -
      (L.g₂ / 2) * z ^ 2) := by
  let P₀ : ℂ → ℂ := L.weierstrassPExcept 0
  let Q₀ : ℂ → ℂ := L.derivWeierstrassPExcept 0
  have hP₀_an : AnalyticAt ℂ P₀ 0 := L.analyticAt_weierstrassPExcept 0
  have hQ₀_an : AnalyticAt ℂ Q₀ 0 := L.analyticAt_derivWeierstrassPExcept 0
  -- First establish the identity on `𝓝[≠] 0`.
  have hpunct : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      z ^ 2 * iteratedDeriv 2 P₀ z - 12 * P₀ z =
        6 * z ^ 2 * (P₀ z * P₀ z) - (L.g₂ / 2) * z ^ 2 := by
    have hcont_aux : ContinuousAt (fun u : ℂ => u ^ 3 * Q₀ u - 2) 0 := by
      have := hQ₀_an.continuousAt; fun_prop
    have hnz_nhds : ∀ᶠ u in 𝓝 (0 : ℂ), u ^ 3 * Q₀ u - 2 ≠ 0 :=
      hcont_aux.eventually_ne (by norm_num)
    have hopen : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      L.compl_lattice_sdiff_singleton_mem_nhds 0
    have hP₀_an_nhds : ∀ᶠ u in 𝓝 (0 : ℂ), AnalyticAt ℂ P₀ u := hP₀_an.eventually_analyticAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, mem_nhdsWithin_of_mem_nhds hnz_nhds,
      mem_nhdsWithin_of_mem_nhds hP₀_an_nhds, self_mem_nhdsWithin] with z hz_lat hz_nz hz_an hzne
    have hz_ne : z ≠ 0 := hzne
    have hzL : z ∉ L.lattice := by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz_lat
      intro hm; exact hz_ne (hz_lat hm)
    have hopen_z : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hzL
    -- `℘'(z) ≠ 0` because `z^3 * ℘'(z) = z^3 * Q₀ z - 2 ≠ 0`.
    have hdP_ne : L.derivWeierstrassP z ≠ 0 := by
      have hQdef : L.derivWeierstrassP z = Q₀ z - 2 / z ^ 3 := by
        have := L.derivWeierstrassPExcept_sub 0 z
        simpa using this.symm
      intro h0
      apply hz_nz
      have : z ^ 3 * L.derivWeierstrassP z = z ^ 3 * Q₀ z - 2 := by
        rw [hQdef]; field_simp [hz_ne]
      rw [h0, mul_zero] at this
      exact this.symm
    -- Differentiate `(℘')^2 = 4 ℘^3 - g₂ ℘ - g₃` at `z`.
    have heq_sq : (fun u => L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 z]
        (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
      filter_upwards [hopen_z] with u hu
      exact L.derivWeierstrassP_sq u hu
    have hd1 : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      have h := ((L.differentiableOn_weierstrassP z hzL).differentiableAt hopen_z).hasDerivAt
      simpa [L.deriv_weierstrassP] using h
    have hd2 : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
      ((L.differentiableOn_derivWeierstrassP z hzL).differentiableAt hopen_z).hasDerivAt
    have hL := hd2.pow 2
    have hR := (((hd1.pow 3).const_mul 4).sub (hd1.const_mul L.g₂)).sub_const L.g₃
    have huniq := (hL.congr_of_eventuallyEq heq_sq.symm).unique hR
    have hddP : deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
      have hfac : L.derivWeierstrassP z *
          (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
        norm_num at huniq
        linear_combination huniq / 2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdP_ne)
    -- Relate `deriv L.derivWeierstrassP z` to `iteratedDeriv 2 P₀ z`.
    have hP_ev : L.weierstrassP =ᶠ[𝓝 z] (fun w => P₀ w + 1 / w ^ 2) :=
      Eventually.of_forall fun w => weierstrassP_eq_except_zero_add L w
    have hdP_ev : L.derivWeierstrassP =ᶠ[𝓝 z] (fun w => deriv P₀ w - 2 / w ^ 3) := by
      filter_upwards [hP_ev.deriv, hz_an.eventually_analyticAt,
        (isClosed_singleton.isOpen_compl).mem_nhds hz_ne] with w hw1 hw2 hwne
      have hw_ne : w ≠ 0 := hwne
      have hd_inv : HasDerivAt (fun u : ℂ => 1 / u ^ 2) (-(2 / w ^ 3)) w := by
        have h := ((hasDerivAt_id' w).fun_pow 2).fun_inv (pow_ne_zero 2 hw_ne)
        have h' : HasDerivAt (fun u : ℂ => 1 / u ^ 2) (-(((2 : ℕ) : ℂ) * w ^ (2 - 1) * 1) / (w ^ 2) ^ 2) w := by
          convert h using 1
          ext u; simp [one_div]
        refine h'.congr_deriv ?_
        norm_num; field_simp [hw_ne]
      have hsum := hw2.differentiableAt.hasDerivAt.fun_add hd_inv
      rw [← L.deriv_weierstrassP, hw1, hsum.deriv]
      ring
    have hddP_eq : deriv L.derivWeierstrassP z = iteratedDeriv 2 P₀ z + 6 / z ^ 4 := by
      have hdd1 := hdP_ev.deriv_eq
      rw [hdd1]
      have hd_inv3 : HasDerivAt (fun u : ℂ => 2 / u ^ 3) (-(6 / z ^ 4)) z := by
        have h := (((hasDerivAt_id' z).fun_pow 3).fun_inv (pow_ne_zero 3 hz_ne)).const_mul 2
        have h' : HasDerivAt (fun u : ℂ => 2 / u ^ 3)
            (2 * (-(((3 : ℕ) : ℂ) * z ^ (3 - 1) * 1) / (z ^ 3) ^ 2)) z := by
          convert h using 1
          ext u; simp [div_eq_mul_inv]
        refine h'.congr_deriv ?_
        norm_num; field_simp [hz_ne]; ring
      have hsum := hz_an.deriv.differentiableAt.hasDerivAt.fun_sub hd_inv3
      rw [hsum.deriv]
      have hiter2 : iteratedDeriv 2 P₀ z = deriv (deriv P₀) z := by simp [iteratedDeriv_succ]
      rw [hiter2]
      ring
    rw [hddP_eq, weierstrassP_eq_except_zero_add L z] at hddP
    field_simp [hz_ne] at hddP
    have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
    have hfac : z ^ 2 * ((z ^ 2 * iteratedDeriv 2 P₀ z - 12 * P₀ z) -
        (6 * z ^ 2 * (P₀ z * P₀ z) - L.g₂ / 2 * z ^ 2)) = 0 := by
      linear_combination hddP / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz2_ne)
  -- Extend across `z = 0` by continuity.
  have hLHS_cont : ContinuousAt
      (fun z : ℂ => z ^ 2 * iteratedDeriv 2 P₀ z - 12 * P₀ z) 0 := by
    have h2 : AnalyticAt ℂ (iteratedDeriv 2 P₀) 0 := by
      have : iteratedDeriv 2 P₀ = deriv (deriv P₀) := by ext z; simp [iteratedDeriv_succ]
      rw [this]; exact hP₀_an.deriv.deriv
    have h1 := h2.continuousAt
    have h3 := hP₀_an.continuousAt
    fun_prop
  have hRHS_cont : ContinuousAt
      (fun z : ℂ => 6 * z ^ 2 * (P₀ z * P₀ z) - (L.g₂ / 2) * z ^ 2) 0 := by
    have h3 := hP₀_an.continuousAt
    fun_prop
  have h0_eq : (0 : ℂ) ^ 2 * iteratedDeriv 2 P₀ 0 - 12 * P₀ 0 =
      6 * (0 : ℂ) ^ 2 * (P₀ 0 * P₀ 0) - (L.g₂ / 2) * (0 : ℂ) ^ 2 := by
    exact tendsto_nhds_unique
      (hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hpunct.mono fun _ h => h.symm))
  rw [eventually_nhdsWithin_iff] at hpunct
  filter_upwards [hpunct] with z hz
  by_cases hz0 : z = 0
  · subst hz0; exact h0_eq
  · exact hz hz0

/-- If `L.g₂ ∈ F` and `L.g₃ ∈ F`, then all derivatives `iteratedDeriv n (L.weierstrassPExcept 0) 0`
    lie in `F`. -/
lemma iteratedDeriv_weierstrassPExcept_zero_mem (L : PeriodPair) (F : Subfield ℂ)
    (hg₂ : L.g₂ ∈ F) (hg₃ : L.g₃ ∈ F) :
    ∀ n : ℕ, iteratedDeriv n (L.weierstrassPExcept 0) 0 ∈ F := by
  let P₀ : ℂ → ℂ := L.weierstrassPExcept 0
  have hP₀_an : AnalyticAt ℂ P₀ 0 := L.analyticAt_weierstrassPExcept 0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [L.weierstrassPExcept_zero 0]
    | 1 =>
      have h1 := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 1)
      simp only [Nat.one_ne_zero, ↓reduceIte, L.sumInvPow_zero,
        L.G_eq_zero_of_odd 3 (by decide), mul_zero] at h1
      simp [h1]
    | 2 =>
      have h2 := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 2)
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, L.sumInvPow_zero] at h2
      have heq : iteratedDeriv 2 P₀ 0 = L.g₂ / 10 := by
        dsimp only [P₀]
        rw [h2, PeriodPair.g₂]
        norm_num [Nat.factorial]
        ring
      rw [heq]
      exact F.div_mem hg₂ (natCast_mem F 10)
    | 3 =>
      have h3 := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 3)
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, L.sumInvPow_zero,
        L.G_eq_zero_of_odd 5 (by decide), mul_zero] at h3
      simp [h3]
    | 4 =>
      have h4 := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 4)
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, L.sumInvPow_zero] at h4
      have heq : iteratedDeriv 4 P₀ 0 = (6 : ℂ) / 7 * L.g₃ := by
        dsimp only [P₀]
        rw [h4, PeriodPair.g₃]
        norm_num [Nat.factorial]
        ring
      rw [heq]
      exact F.mul_mem (F.div_mem (natCast_mem F 6) (natCast_mem F 7)) hg₃
    | m + 5 =>
      let n := m + 5
      have hn2 : 2 ≤ n := by omega
      have hode := (weierstrassPExcept_zero_ode L).iteratedDeriv_eq n
      have hP₀2_an : AnalyticAt ℂ (iteratedDeriv 2 P₀) 0 := by
        have : iteratedDeriv 2 P₀ = deriv (deriv P₀) := by ext z; simp [iteratedDeriv_succ]
        rw [this]; exact hP₀_an.deriv.deriv
      -- Evaluate LHS of `hode`.
      have hLHS : iteratedDeriv n (fun z : ℂ => z ^ 2 * iteratedDeriv 2 P₀ z - 12 * P₀ z) 0 =
          ((n : ℂ) * ((n : ℂ) - 1) - 12) * iteratedDeriv n P₀ 0 := by
        have hc1 : ContDiffAt ℂ n (fun z : ℂ => z ^ 2 * iteratedDeriv 2 P₀ z) 0 :=
          ((analyticAt_id.pow 2).mul hP₀2_an).contDiffAt.of_le le_top
        have hc2 : ContDiffAt ℂ n (fun z : ℂ => (12 : ℂ) * P₀ z) 0 :=
          (analyticAt_const.mul hP₀_an).contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_sq_mul_zero hP₀2_an hn2,
          iteratedDeriv_const_mul_field]
        have hcomp : iteratedDeriv (n - 2) (iteratedDeriv 2 P₀) 0 = iteratedDeriv n P₀ 0 := by
          have hadd : n = (n - 2) + 2 := by omega
          conv_rhs => rw [hadd]
          simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hcomp]
        ring
      -- Evaluate RHS of `hode`.
      have hRHS : iteratedDeriv n
            (fun z : ℂ => 6 * z ^ 2 * (P₀ z * P₀ z) - (L.g₂ / 2) * z ^ 2) 0 =
          6 * ((n : ℂ) * ((n : ℂ) - 1) * iteratedDeriv (n - 2) (fun z => P₀ z * P₀ z) 0) := by
        have hc1 : ContDiffAt ℂ n (fun z : ℂ => (6 : ℂ) * (z ^ 2 * (P₀ z * P₀ z))) 0 :=
          (analyticAt_const.mul ((analyticAt_id.pow 2).mul (hP₀_an.mul hP₀_an))).contDiffAt.of_le le_top
        have hc2 : ContDiffAt ℂ n (fun z : ℂ => (L.g₂ / 2) * z ^ 2) 0 := by fun_prop
        have hrew : (fun z : ℂ => 6 * z ^ 2 * (P₀ z * P₀ z) - (L.g₂ / 2) * z ^ 2) =
            (fun z : ℂ => (6 : ℂ) * (z ^ 2 * (P₀ z * P₀ z)) - (L.g₂ / 2) * z ^ 2) := by
          ext z; ring
        rw [hrew, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_field,
          iteratedDeriv_const_mul_field,
          iteratedDeriv_sq_mul_zero (f := fun z => P₀ z * P₀ z) (hP₀_an.fun_mul hP₀_an) hn2]
        have hz2_zero : iteratedDeriv n (fun z : ℂ => z ^ 2) 0 = 0 := by
          have h1 := iteratedDeriv_sq_mul_zero (f := fun _ : ℂ => (1 : ℂ)) analyticAt_const hn2
          have hmul1 : (fun z : ℂ => z ^ 2 * (1 : ℂ)) = fun z : ℂ => z ^ 2 := by ext z; ring
          rw [hmul1] at h1
          rw [h1]
          have hpos : 0 < n - 2 := by omega
          have h0 : iteratedDeriv (n - 2) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 2 ≠ 0)
            rw [hk, iteratedDeriv_succ']
            have : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := by ext z; simp
            rw [this]; simp
          rw [h0, mul_zero]
        rw [hz2_zero, mul_zero, sub_zero]
      -- The RHS is in `F` by strong induction.
      have hprod_mem : iteratedDeriv (n - 2) (fun z => P₀ z * P₀ z) 0 ∈ F := by
        have hc : ContDiffAt ℂ (n - 2) P₀ 0 := hP₀_an.contDiffAt.of_le le_top
        rw [iteratedDeriv_fun_mul hc hc]
        refine F.sum_mem fun i hi => ?_
        have hi_le : i ≤ n - 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact F.mul_mem (F.mul_mem (natCast_mem F _) (ih i (by omega))) (ih (n - 2 - i) (by omega))
      have hcoeff_ne : (n : ℂ) * ((n : ℂ) - 1) - 12 ≠ 0 := by
        have hn5 : 5 ≤ n := by dsimp only [n]; omega
        have h4 : 4 ≤ n - 1 := by omega
        have h20 : 20 ≤ n * (n - 1) := by calc 20 = 5 * 4 := by norm_num
          _ ≤ n * (n - 1) := Nat.mul_le_mul hn5 h4
        have hnat : (n * (n - 1) - 12 : ℕ) ≠ 0 := by omega
        have hcast : ((n * (n - 1) - 12 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) - 12 := by
          have h1 : 12 ≤ n * (n - 1) := by omega
          have h2 : 1 ≤ n := by omega
          push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
          ring
        rw [← hcast]
        exact Nat.cast_ne_zero.mpr hnat
      have hcoeff_mem : (n : ℂ) * ((n : ℂ) - 1) - 12 ∈ F :=
        F.sub_mem (F.mul_mem (natCast_mem F n) (F.sub_mem (natCast_mem F n) F.one_mem))
          (natCast_mem F 12)
      have hRHS_mem : 6 * ((n : ℂ) * ((n : ℂ) - 1) *
          iteratedDeriv (n - 2) (fun z => P₀ z * P₀ z) 0) ∈ F :=
        F.mul_mem (natCast_mem F 6)
          (F.mul_mem (F.mul_mem (natCast_mem F n) (F.sub_mem (natCast_mem F n) F.one_mem)) hprod_mem)
      have heq : iteratedDeriv n P₀ 0 =
          (6 * ((n : ℂ) * ((n : ℂ) - 1) * iteratedDeriv (n - 2) (fun z => P₀ z * P₀ z) 0)) /
            ((n : ℂ) * ((n : ℂ) - 1) - 12) := by
        rw [eq_div_iff hcoeff_ne, mul_comm, ← hLHS, ← hRHS]
        exact hode
      rw [heq]
      exact F.div_mem hRHS_mem hcoeff_mem

/-- Closure properties of "all iterated derivatives at `0` belong to `F`". -/
private def AllIteratedDerivMem (F : Subfield ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, iteratedDeriv n f 0 ∈ F

private lemma allIteratedDerivMem_const (F : Subfield ℂ) {c : ℂ} (hc : c ∈ F) :
    AllIteratedDerivMem F (fun _ => c) := by
  intro n
  match n with
  | 0 => simpa using hc
  | k + 1 =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℂ => c) = fun _ => 0 := by ext z; simp
    rw [h0]
    simp

private lemma allIteratedDerivMem_id (F : Subfield ℂ) : AllIteratedDerivMem F id := by
  intro n
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have h1 : deriv (id : ℂ → ℂ) = fun _ => 1 := by ext z; simp
    rw [h1]
    have h2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := by ext z; simp
    rw [h2]
    simp

private lemma allIteratedDerivMem_add {F : Subfield ℂ} {f g : ℂ → ℂ}
    (hf_an : AnalyticAt ℂ f 0) (hg_an : AnalyticAt ℂ g 0)
    (hf : AllIteratedDerivMem F f) (hg : AllIteratedDerivMem F g) :
    AllIteratedDerivMem F (fun z => f z + g z) := by
  intro n
  rw [iteratedDeriv_fun_add (hf_an.contDiffAt.of_le le_top) (hg_an.contDiffAt.of_le le_top)]
  exact F.add_mem (hf n) (hg n)

private lemma allIteratedDerivMem_neg {F : Subfield ℂ} {f : ℂ → ℂ}
    (hf : AllIteratedDerivMem F f) :
    AllIteratedDerivMem F (fun z => -f z) := by
  intro n
  rw [iteratedDeriv_fun_neg]
  exact F.neg_mem (hf n)

private lemma allIteratedDerivMem_mul {F : Subfield ℂ} {f g : ℂ → ℂ}
    (hf_an : AnalyticAt ℂ f 0) (hg_an : AnalyticAt ℂ g 0)
    (hf : AllIteratedDerivMem F f) (hg : AllIteratedDerivMem F g) :
    AllIteratedDerivMem F (fun z => f z * g z) := by
  intro n
  rw [iteratedDeriv_fun_mul (hf_an.contDiffAt.of_le le_top) (hg_an.contDiffAt.of_le le_top)]
  refine F.sum_mem fun i _ => ?_
  exact F.mul_mem (F.mul_mem (natCast_mem F _) (hf i)) (hg (n - i))

private lemma allIteratedDerivMem_pow {F : Subfield ℂ} {f : ℂ → ℂ}
    (hf_an : AnalyticAt ℂ f 0) (hf : AllIteratedDerivMem F f) :
    ∀ k : ℕ, AllIteratedDerivMem F (fun z => f z ^ k) := by
  intro k
  induction k with
  | zero =>
    simpa using allIteratedDerivMem_const F F.one_mem
  | succ k ih =>
    have hpow : (fun z => f z ^ (k + 1)) = fun z => f z ^ k * f z := by
      ext z; ring
    rw [hpow]
    exact allIteratedDerivMem_mul (hf_an.pow k) hf_an ih hf

private lemma iteratedDeriv_comp_const_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (α : ℂ) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ => f (α * z)) 0 = α ^ n * iteratedDeriv n f 0 := by
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hderiv_ev : deriv (fun z : ℂ => f (α * z)) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => α * deriv f (α * z)) := by
      have hc : ContinuousAt (fun z : ℂ => α * z) 0 := continuousAt_const.mul continuousAt_id
      have hfa := hc.eventually (by simpa using hf.eventually_analyticAt)
      filter_upwards [hfa] with z hz
      have h1 : HasDerivAt (fun w : ℂ => α * w) α z := by simpa using (hasDerivAt_id z).const_mul α
      have h2 : HasDerivAt f (deriv f (α * z)) (α * z) := hz.differentiableAt.hasDerivAt
      have h3 := h2.comp z h1
      simpa [Function.comp_def, mul_comm] using h3.deriv
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hf.deriv, ← iteratedDeriv_succ', pow_succ']
    ring

private lemma allIteratedDerivMem_comp_const_mul {F : Subfield ℂ} {f : ℂ → ℂ} {α : ℂ}
    (hf_an : AnalyticAt ℂ f 0) (hα : α ∈ F) (hf : AllIteratedDerivMem F f) :
    AllIteratedDerivMem F (fun z => f (α * z)) := by
  intro n
  rw [iteratedDeriv_comp_const_mul_zero hf_an α n]
  exact F.mul_mem (F.pow_mem hα n) (hf n)

/-- Base-field descent for homogeneous linear systems: if a system with coefficients in a
    subfield `F ⊆ ℂ` has a nonzero solution in `ℂ^N`, it has a nonzero solution in `F^N`. -/
private lemma exists_ne_zero_linear_solution_in_subfield (F : Subfield ℂ) {N : ℕ}
    (M : ℕ → Fin N → F)
    (hx : ∃ x : Fin N → ℂ, x ≠ 0 ∧ ∀ m : ℕ, ∑ k : Fin N, (M m k : ℂ) * x k = 0) :
    ∃ y : Fin N → F, y ≠ 0 ∧ ∀ m : ℕ, ∑ k : Fin N, M m k * y k = 0 := by
  obtain ⟨x, hx_ne, hx_eq⟩ := hx
  have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin N, x k₀ ≠ 0 := Function.ne_iff.mp hx_ne
  let b := Module.Basis.ofVectorSpace F ℂ
  have hrepr_ne : b.repr (x k₀) ≠ 0 := fun h0 => hk₀ (b.repr.map_eq_zero_iff.mp h0)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr (x k₀) i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  let φ : ℂ →ₗ[F] F := (Finsupp.lapply i₀).comp b.repr.toLinearMap
  refine ⟨fun k => φ (x k), ?_, fun m => ?_⟩
  · intro h0
    have := congrFun h0 k₀
    exact hi₀ this
  · have hsum : (∑ k : Fin N, M m k • x k) = 0 := by
      change ∑ k : Fin N, (M m k : ℂ) * x k = 0
      exact hx_eq m
    have hmap := congrArg φ hsum
    simpa [map_sum, map_smul, smul_eq_mul] using hmap

/-- For any nonzero polynomial `R : Polynomial ℂ`, `R.eval (L.weierstrassP z) ≠ 0` on `𝓝[≠] 0`. -/
private lemma eventually_eval_weierstrassP_ne_zero (L : PeriodPair) {R : Polynomial ℂ} (hR : R ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), R.eval (L.weierstrassP z) ≠ 0 := by
  let d := R.natDegree
  let u : ℂ → ℂ := fun z => 1 + z ^ 2 * L.weierstrassPExcept 0 z
  let g : ℂ → ℂ := fun z =>
    ∑ i ∈ Finset.range (d + 1), R.coeff i * z ^ (2 * (d - i)) * u z ^ i
  have hg_cont : ContinuousAt g 0 := by
    have hu : ContinuousAt u 0 := by
      have hP₀ := (L.analyticAt_weierstrassPExcept 0).continuousAt
      dsimp only [u]; fun_prop
    dsimp only [g]; fun_prop
  have hg0 : g 0 = R.leadingCoeff := by
    dsimp only [g, u]
    rw [Finset.sum_eq_single d]
    · simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, one_pow]
      rfl
    · intro i hi hid
      have hi_lt : i < d := by
        have := Finset.mem_range.mp hi; omega
      have hpos : 2 * (d - i) ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hne0 : g 0 ≠ 0 := by
    rw [hg0]
    exact Polynomial.leadingCoeff_ne_zero.mpr hR
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hg_cont.eventually_ne hne0),
    self_mem_nhdsWithin] with z hgz hzne
  have hz_ne : z ≠ 0 := hzne
  have heq : z ^ (2 * d) * R.eval (L.weierstrassP z) = g z := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    dsimp only [g, d]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ R.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsplit : z ^ (2 * R.natDegree) = z ^ (2 * (R.natDegree - i)) * (z ^ 2) ^ i := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hsplit]
    calc z ^ (2 * (R.natDegree - i)) * (z ^ 2) ^ i * (R.coeff i * L.weierstrassP z ^ i)
        = R.coeff i * z ^ (2 * (R.natDegree - i)) * (z ^ 2 * L.weierstrassP z) ^ i := by
            rw [mul_pow]; ring
      _ = R.coeff i * z ^ (2 * (R.natDegree - i)) * u z ^ i := by
            rw [sq_mul_weierstrassP_eq L hz_ne]
  intro h0
  rw [h0, mul_zero] at heq
  exact hgz heq.symm

/-- Complement of a countable set in `ℂ` is preconnected. -/
private lemma isPreconnected_compl_countable_complex {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hs).2

/-- Rational representation of `℘(α z)` over a subfield `F ⊆ ℂ` with coprime `P, Q ∈ F[X]`. -/
theorem even_elliptic_eq_rat_weierstrassP_over_subfield (L : PeriodPair) (F : Subfield ℂ)
    (hg₂ : L.g₂ ∈ F) (hg₃ : L.g₃ ∈ F)
    (α : ℂ) (hαF : α ∈ F) (hα : α ≠ 0)
    (hlat : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∃ P Q : Polynomial F, IsCoprime P Q ∧ Q ≠ 0 ∧
      ∀ z : ℂ, z ∉ L.lattice → α * z ∉ L.lattice →
        (Q.map F.subtype).eval (L.weierstrassP z) * L.weierstrassP (α * z) =
          (P.map F.subtype).eval (L.weierstrassP z) := by
  obtain ⟨P₀, Q₀, hQ₀_ne, hPQ₀⟩ := even_elliptic_eq_rat_weierstrassP L α hα hlat
  let dP : ℕ := P₀.natDegree
  let dQ : ℕ := Q₀.natDegree
  let d : ℕ := max dP (dQ + 1)
  let N : ℕ := (dP + 1) + (dQ + 1)
  let u : ℂ → ℂ := fun z => 1 + z ^ 2 * L.weierstrassPExcept 0 z
  let v : ℂ → ℂ := fun z => 1 / α ^ 2 + z ^ 2 * L.weierstrassPExcept 0 (α * z)
  have hP₀_an : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
  have hP₀_mem : AllIteratedDerivMem F (L.weierstrassPExcept 0) :=
    iteratedDeriv_weierstrassPExcept_zero_mem L F hg₂ hg₃
  have hu_an : AnalyticAt ℂ u 0 := by dsimp only [u]; fun_prop
  have hu_mem : AllIteratedDerivMem F u :=
    allIteratedDerivMem_add analyticAt_const ((analyticAt_id.pow 2).mul hP₀_an)
      (allIteratedDerivMem_const F F.one_mem)
      (allIteratedDerivMem_mul (analyticAt_id.pow 2) hP₀_an
        (allIteratedDerivMem_pow analyticAt_id (allIteratedDerivMem_id F) 2) hP₀_mem)
  have hP₀α_an : AnalyticAt ℂ (fun z => L.weierstrassPExcept 0 (α * z)) 0 :=
    (by simpa using hP₀_an : AnalyticAt ℂ (L.weierstrassPExcept 0) (α * 0)).fun_comp
      (f := fun z => α * z) (analyticAt_const.fun_mul analyticAt_id)
  have hP₀α_mem : AllIteratedDerivMem F (fun z => L.weierstrassPExcept 0 (α * z)) :=
    allIteratedDerivMem_comp_const_mul hP₀_an hαF hP₀_mem
  have hv_an : AnalyticAt ℂ v 0 := by dsimp only [v]; fun_prop
  have hv_mem : AllIteratedDerivMem F v :=
    allIteratedDerivMem_add analyticAt_const ((analyticAt_id.pow 2).mul hP₀α_an)
      (allIteratedDerivMem_const F (F.div_mem F.one_mem (F.pow_mem hαF 2)))
      (allIteratedDerivMem_mul (analyticAt_id.pow 2) hP₀α_an
        (allIteratedDerivMem_pow analyticAt_id (allIteratedDerivMem_id F) 2) hP₀α_mem)
  -- Define the `N` basis functions `b : Fin N → ℂ → ℂ`.
  let b : Fin N → ℂ → ℂ := fun k z =>
    if h : (k : ℕ) < dP + 1 then
      z ^ (2 * (d - (k : ℕ))) * u z ^ (k : ℕ)
    else
      -(z ^ (2 * (d - 1 - ((k : ℕ) - (dP + 1)))) * u z ^ ((k : ℕ) - (dP + 1)) * v z)
  have hb_an : ∀ k : Fin N, AnalyticAt ℂ (b k) 0 := by
    intro k
    dsimp only [b]
    split_ifs <;> fun_prop
  have hb_mem : ∀ k : Fin N, AllIteratedDerivMem F (b k) := by
    intro k
    dsimp only [b]
    split_ifs with h
    · exact allIteratedDerivMem_mul (analyticAt_id.pow _) (hu_an.pow _)
        (allIteratedDerivMem_pow analyticAt_id (allIteratedDerivMem_id F) _)
        (allIteratedDerivMem_pow hu_an hu_mem _)
    · exact allIteratedDerivMem_neg
        (allIteratedDerivMem_mul ((analyticAt_id.pow _).mul (hu_an.pow _)) hv_an
          (allIteratedDerivMem_mul (analyticAt_id.pow _) (hu_an.pow _)
            (allIteratedDerivMem_pow analyticAt_id (allIteratedDerivMem_id F) _)
            (allIteratedDerivMem_pow hu_an hu_mem _))
          hv_mem)
  -- Helper expressing `∑ k, coeff(P, Q) * b k z` as `z^(2d) * (P(℘ z) - Q(℘ z) * ℘(α z))`.
  have hcomb_eq : ∀ (Pc Qc : Polynomial ℂ), Pc.natDegree ≤ dP → Qc.natDegree ≤ dQ →
      ∀ z : ℂ, z ≠ 0 →
        (∑ k : Fin N,
          (if (k : ℕ) < dP + 1 then Pc.coeff (k : ℕ) else Qc.coeff ((k : ℕ) - (dP + 1))) * b k z) =
        z ^ (2 * d) * (Pc.eval (L.weierstrassP z) - Qc.eval (L.weierstrassP z) * L.weierstrassP (α * z)) := by
    intro Pc Qc hPc_deg hQc_deg z hz_ne
    have hsplit_sum : ∀ f : Fin N → ℂ,
        ∑ k : Fin N, f k =
          (∑ i ∈ Finset.range (dP + 1), if h : i < N then f ⟨i, h⟩ else 0) +
          (∑ j ∈ Finset.range (dQ + 1), if h : dP + 1 + j < N then f ⟨dP + 1 + j, h⟩ else 0) := by
      intro f
      have h1 : ∑ k : Fin N, f k = ∑ k : Fin N, if h : (k : ℕ) < N then f ⟨k, h⟩ else 0 :=
        Finset.sum_congr rfl fun k _ => by simp
      rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < N then f ⟨i, h⟩ else 0)]
      dsimp only [N]
      rw [Finset.sum_range_add]
    rw [hsplit_sum]
    have hsum1 : (∑ i ∈ Finset.range (dP + 1),
        if h : i < N then
          (if i < dP + 1 then Pc.coeff i else Qc.coeff (i - (dP + 1))) * b ⟨i, h⟩ z
        else 0) = z ^ (2 * d) * Pc.eval (L.weierstrassP z) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPc_deg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < dP + 1 := Finset.mem_range.mp hi
      have hi_N : i < N := by dsimp only [N]; omega
      simp only [hi_N, hi_lt, ↓reduceDIte, ↓reduceIte, b]
      have hpow : z ^ (2 * d) = z ^ (2 * (d - i)) * (z ^ 2) ^ i := by
        rw [← pow_mul, ← pow_add]; congr 1; dsimp only [d]; omega
      dsimp only [u]; rw [hpow, ← sq_mul_weierstrassP_eq L hz_ne, mul_pow]
      ring
    have hsum2 : (∑ j ∈ Finset.range (dQ + 1),
        if h : dP + 1 + j < N then
          (if dP + 1 + j < dP + 1 then Pc.coeff (dP + 1 + j) else Qc.coeff (dP + 1 + j - (dP + 1))) *
            b ⟨dP + 1 + j, h⟩ z
        else 0) = -(z ^ (2 * d) * (Qc.eval (L.weierstrassP z) * L.weierstrassP (α * z))) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQc_deg), Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < dQ + 1 := Finset.mem_range.mp hj
      have hj_N : dP + 1 + j < N := by dsimp only [N]; omega
      have hnot : ¬ (dP + 1 + j < dP + 1) := by omega
      have hsub : dP + 1 + j - (dP + 1) = j := by omega
      simp only [hj_N, hnot, ↓reduceDIte, ↓reduceIte, hsub, b]
      have hv_eq : z ^ 2 * L.weierstrassP (α * z) = v z := by
        rw [weierstrassP_eq_except_zero_add]
        dsimp only [v]
        field_simp [hα, hz_ne]
        ring
      have hpow : z ^ (2 * d) = z ^ (2 * (d - 1 - j)) * (z ^ 2) ^ j * z ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; dsimp only [d]; omega
      dsimp only [u]; rw [hpow, ← hv_eq, ← sq_mul_weierstrassP_eq L hz_ne, mul_pow]
      ring
    rw [hsum1, hsum2]
    ring
  -- Build the nontrivial `ℂ`-solution `x₀ : Fin N → ℂ`.
  let x₀ : Fin N → ℂ := fun k =>
    if (k : ℕ) < dP + 1 then P₀.coeff (k : ℕ) else Q₀.coeff ((k : ℕ) - (dP + 1))
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    apply hQ₀_ne
    ext j
    by_cases hj : j ≤ dQ
    · have hk_N : dP + 1 + j < N := by dsimp only [N]; omega
      have h1 := congrFun h0 ⟨dP + 1 + j, hk_N⟩
      have hnot : ¬ (dP + 1 + j < dP + 1) := by omega
      have hsub : dP + 1 + j - (dP + 1) = j := by omega
      simp only [x₀, hnot, ↓reduceIte, hsub] at h1
      exact h1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum_x₀_zero : (fun z => ∑ k : Fin N, x₀ k * b k z) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hcont : ContinuousAt (fun z => ∑ k : Fin N, x₀ k * b k z) 0 := by
      have h1 : ∀ k : Fin N, ContinuousAt (b k) 0 := fun k => (hb_an k).continuousAt
      fun_prop
    have hpunct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (∑ k : Fin N, x₀ k * b k z) = 0 := by
      have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
        L.compl_lattice_sdiff_singleton_mem_nhds 0
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), α * z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
        have hc : ContinuousAt (fun z : ℂ => α * z) 0 := continuousAt_const.mul continuousAt_id
        exact hc.eventually (by dsimp only; rw [mul_zero]; exact L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
        eventually_eval_weierstrassP_ne_zero L hQ₀_ne, self_mem_nhdsWithin] with z hz1 hz2 hQz hzne
      have hz_ne : z ≠ 0 := hzne
      have hzL : z ∉ L.lattice := by
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz1
        intro hm; exact hz_ne (hz1 hm)
      have hαzL : α * z ∉ L.lattice := by
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz2
        intro hm; exact mul_ne_zero hα hz_ne (hz2 hm)
      rw [hcomb_eq P₀ Q₀ le_rfl le_rfl z hz_ne, hPQ₀ z hzL hαzL hQz, mul_div_cancel₀ _ hQz,
        sub_self, mul_zero]
    have h0 : (∑ k : Fin N, x₀ k * b k 0) = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hpunct.mono fun _ h => h.symm))
    rw [eventually_nhdsWithin_iff] at hpunct
    filter_upwards [hpunct] with z hz
    by_cases hz0 : z = 0
    · subst hz0; exact h0
    · exact hz hz0
  -- Descend the linear system from `ℂ` to `F`.
  let M : ℕ → Fin N → F := fun m k => ⟨iteratedDeriv m (b k) 0, hb_mem k m⟩
  have hx₀_sol : ∀ m : ℕ, ∑ k : Fin N, (M m k : ℂ) * x₀ k = 0 := by
    intro m
    have hd := hsum_x₀_zero.iteratedDeriv_eq m
    have hsum_d : iteratedDeriv m (fun z => ∑ k : Fin N, x₀ k * b k z) 0 =
        ∑ k : Fin N, x₀ k * iteratedDeriv m (b k) 0 := by
      rw [iteratedDeriv_fun_sum (f := fun k z => x₀ k * b k z) fun k _ => (analyticAt_const.fun_mul (hb_an k)).contDiffAt.of_le le_top]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_const_mul_field]
    rw [hsum_d] at hd
    have h0 : iteratedDeriv m (0 : ℂ → ℂ) 0 = 0 := by simp
    rw [h0] at hd
    convert hd using 1
    refine Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨y, hy_ne, hy_sol⟩ := exists_ne_zero_linear_solution_in_subfield F M ⟨x₀, hx₀_ne, hx₀_sol⟩
  -- Build polynomials `P₁, Q₁ : Polynomial F` from `y`.
  let P₁ : Polynomial F := ∑ i ∈ Finset.range (dP + 1),
    Polynomial.C (if h : i < N then y ⟨i, h⟩ else 0) * Polynomial.X ^ i
  let Q₁ : Polynomial F := ∑ j ∈ Finset.range (dQ + 1),
    Polynomial.C (if h : dP + 1 + j < N then y ⟨dP + 1 + j, h⟩ else 0) * Polynomial.X ^ j
  have hP₁_coeff : ∀ i, i < dP + 1 → P₁.coeff i = if h : i < N then y ⟨i, h⟩ else 0 := by
    intro i hi
    simp [P₁, Finset.mem_range.mpr hi]
  have hQ₁_coeff : ∀ j, j < dQ + 1 → Q₁.coeff j = if h : dP + 1 + j < N then y ⟨dP + 1 + j, h⟩ else 0 := by
    intro j hj
    simp [Q₁, Finset.mem_range.mpr hj]
  have hP₁_deg : P₁.natDegree ≤ dP := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le dP, fun i hi => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hQ₁_deg : Q₁.natDegree ≤ dQ := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le dQ, fun j hj => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  -- Show `h(z) := ∑ k, (y k : ℂ) * b k z` vanishes on `𝓝 0`.
  let h : ℂ → ℂ := fun z => ∑ k : Fin N, (y k : ℂ) * b k z
  have hh_an : AnalyticAt ℂ h 0 := by
    have : ∀ k : Fin N, AnalyticAt ℂ (fun z => (y k : ℂ) * b k z) 0 :=
      fun k => analyticAt_const.mul (hb_an k)
    dsimp only [h]; fun_prop
  have hh_deriv_zero : ∀ m : ℕ, iteratedDeriv m h 0 = 0 := by
    intro m
    dsimp only [h]
    rw [iteratedDeriv_fun_sum (f := fun k z => (y k : ℂ) * b k z) fun k _ => (analyticAt_const.fun_mul (hb_an k)).contDiffAt.of_le le_top]
    have h1 := congrArg (fun z : F => (z : ℂ)) (hy_sol m)
    simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, M] at h1
    trans ∑ k : Fin N, iteratedDeriv m (b k) 0 * (y k : ℂ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDeriv_const_mul_field]
      ring
    · exact h1
  have hh_ev0 : h =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hord : analyticOrderAt h 0 = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt h 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh_an).mpr (fun i _ => hh_deriv_zero i)
      rw [← hm] at hle
      exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
    exact analyticOrderAt_eq_top.mp hord
  -- Deduce `(Q₁.map F.subtype)(℘ z) * ℘(α z) = (P₁.map F.subtype)(℘ z)` on `𝓝[≠] 0`.
  have hPQ₁_punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (Q₁.map F.subtype).eval (L.weierstrassP z) * L.weierstrassP (α * z) =
        (P₁.map F.subtype).eval (L.weierstrassP z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh_ev0, self_mem_nhdsWithin] with z hhz hzne
    have hz_ne : z ≠ 0 := hzne
    have hdegP : (P₁.map F.subtype).natDegree ≤ dP :=
      Polynomial.natDegree_map_le.trans hP₁_deg
    have hdegQ : (Q₁.map F.subtype).natDegree ≤ dQ :=
      Polynomial.natDegree_map_le.trans hQ₁_deg
    have heq := hcomb_eq (P₁.map F.subtype) (Q₁.map F.subtype) hdegP hdegQ z hz_ne
    have hmatch : (∑ k : Fin N,
        (if (k : ℕ) < dP + 1 then (P₁.map F.subtype).coeff (k : ℕ)
          else (Q₁.map F.subtype).coeff ((k : ℕ) - (dP + 1))) * b k z) = h z := by
      dsimp only [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      by_cases hk : (k : ℕ) < dP + 1
      · simp only [hk, ↓reduceIte, Polynomial.coeff_map, hP₁_coeff (k : ℕ) hk, k.isLt, ↓reduceDIte]
        rfl
      · have hj : (k : ℕ) - (dP + 1) < dQ + 1 := by
          have := k.isLt; dsimp only [N] at this; omega
        have hk' : dP + 1 + ((k : ℕ) - (dP + 1)) = (k : ℕ) := by omega
        have hk_lt : dP + 1 + ((k : ℕ) - (dP + 1)) < N := by rw [hk']; exact k.isLt
        simp only [hk, ↓reduceIte, Polynomial.coeff_map, hQ₁_coeff _ hj, hk_lt, ↓reduceDIte]
        have hfin : (⟨dP + 1 + ((k : ℕ) - (dP + 1)), hk_lt⟩ : Fin N) = k := Fin.ext hk'
        rw [hfin]
        rfl
    rw [hmatch, hhz] at heq
    have hzd : z ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) hz_ne
    have hsub0 := (mul_eq_zero.mp heq.symm).resolve_left hzd
    exact (sub_eq_zero.mp hsub0).symm
  -- Show `Q₁ ≠ 0`.
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro hQ0
    have hP₁_ne : P₁ ≠ 0 := by
      intro hP0
      apply hy_ne
      ext k
      by_cases hk : (k : ℕ) < dP + 1
      · have h1 := hP₁_coeff (k : ℕ) hk
        rw [hP0, Polynomial.coeff_zero] at h1
        simpa [k.isLt] using h1.symm
      · have hj : (k : ℕ) - (dP + 1) < dQ + 1 := by
          have := k.isLt; dsimp only [N] at this; omega
        have hk' : dP + 1 + ((k : ℕ) - (dP + 1)) = (k : ℕ) := by omega
        have hk_lt : dP + 1 + ((k : ℕ) - (dP + 1)) < N := by rw [hk']; exact k.isLt
        have h1 := hQ₁_coeff ((k : ℕ) - (dP + 1)) hj
        rw [hQ0, Polynomial.coeff_zero] at h1
        have h2 : y ⟨dP + 1 + ((k : ℕ) - (dP + 1)), hk_lt⟩ = 0 := by simpa [hk_lt] using h1.symm
        have hfin : (⟨dP + 1 + ((k : ℕ) - (dP + 1)), hk_lt⟩ : Fin N) = k := Fin.ext hk'
        simpa [hfin] using h2
    have hP₁c_ne : P₁.map F.subtype ≠ 0 := by
      intro h0
      exact hP₁_ne ((Polynomial.map_eq_zero_iff F.subtype.injective).mp h0)
    have hcontra : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [hPQ₁_punct, eventually_eval_weierstrassP_ne_zero L hP₁c_ne] with z h1 h2
      rw [hQ0, Polynomial.map_zero, Polynomial.eval_zero, zero_mul] at h1
      exact h2 h1.symm
    have hbot : (𝓝[≠] (0 : ℂ)) = ⊥ := Filter.eventually_false_iff_eq_bot.mp hcontra
    exact (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot).ne hbot
  -- Reduce `(P₁, Q₁)` to a coprime pair `(P, Q)` by dividing by `g = gcd P₁ Q₁`.
  let g := EuclideanDomain.gcd P₁ Q₁
  have hg_ne : g ≠ 0 := fun h0 => hQ₁_ne ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  let P : Polynomial F := P₁ / g
  let Q : Polynomial F := Q₁ / g
  have hP_mul : g * P = P₁ := EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left P₁ Q₁)
  have hQ_mul : g * Q = Q₁ := EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right P₁ Q₁)
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ_mul; exact hQ₁_ne hQ_mul.symm
  have hcop : IsCoprime P Q := by
    refine ⟨EuclideanDomain.gcdA P₁ Q₁, EuclideanDomain.gcdB P₁ Q₁, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P₁ Q₁
    have heq : g * (EuclideanDomain.gcdA P₁ Q₁ * P + EuclideanDomain.gcdB P₁ Q₁ * Q) = g * 1 := by
      calc g * (EuclideanDomain.gcdA P₁ Q₁ * P + EuclideanDomain.gcdB P₁ Q₁ * Q)
          = (g * P) * EuclideanDomain.gcdA P₁ Q₁ + (g * Q) * EuclideanDomain.gcdB P₁ Q₁ := by ring
        _ = P₁ * EuclideanDomain.gcdA P₁ Q₁ + Q₁ * EuclideanDomain.gcdB P₁ Q₁ := by
            rw [hP_mul, hQ_mul]
        _ = g * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hg_ne heq
  -- Cancel `g` on `𝓝[≠] 0` and extend to all `z ∉ L.lattice, α * z ∉ L.lattice` by identity theorem.
  have hgc_ne : g.map F.subtype ≠ 0 := fun h0 => hg_ne ((Polynomial.map_eq_zero_iff F.subtype.injective).mp h0)
  have hPQ_punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (Q.map F.subtype).eval (L.weierstrassP z) * L.weierstrassP (α * z) =
        (P.map F.subtype).eval (L.weierstrassP z) := by
    filter_upwards [hPQ₁_punct, eventually_eval_weierstrassP_ne_zero L hgc_ne] with z h1 hgz
    have hP1 : (P₁.map F.subtype).eval (L.weierstrassP z) =
        (g.map F.subtype).eval (L.weierstrassP z) * (P.map F.subtype).eval (L.weierstrassP z) := by
      rw [← hP_mul, Polynomial.map_mul, Polynomial.eval_mul]
    have hQ1 : (Q₁.map F.subtype).eval (L.weierstrassP z) =
        (g.map F.subtype).eval (L.weierstrassP z) * (Q.map F.subtype).eval (L.weierstrassP z) := by
      rw [← hQ_mul, Polynomial.map_mul, Polynomial.eval_mul]
    rw [hP1, hQ1, mul_assoc] at h1
    exact mul_left_cancel₀ hgz h1
  -- Apply the identity theorem on `Sᶜ = (L.lattice ∪ α⁻¹ • L.lattice)ᶜ`.
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun l => α⁻¹ * l) '' (L.lattice : Set ℂ)
  have hL_cnt : (L.lattice : Set ℂ).Countable := by
    have : Countable L.lattice := Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance
    exact Set.countable_coe_iff.mp this
  have hΩ_conn : IsPreconnected Sᶜ :=
    isPreconnected_compl_countable_complex (hL_cnt.union (hL_cnt.image _))
  let G : ℂ → ℂ := fun z =>
    (Q.map F.subtype).eval (L.weierstrassP z) * L.weierstrassP (α * z) -
      (P.map F.subtype).eval (L.weierstrassP z)
  have hG_an : AnalyticOnNhd ℂ G Sᶜ := by
    intro w hw
    have hwL : w ∉ L.lattice := fun hm => hw (Or.inl hm)
    have hαwL : α * w ∉ L.lattice := fun hm => hw (Or.inr ⟨α * w, hm, by field_simp [hα]⟩)
    have ha1 : AnalyticAt ℂ L.weierstrassP w := L.analyticOnNhd_weierstrassP w hwL
    have ha2 : AnalyticAt ℂ (fun u => L.weierstrassP (α * u)) w :=
      (L.analyticOnNhd_weierstrassP (α * w) hαwL).fun_comp (f := fun u => α * u)
        (analyticAt_const.fun_mul analyticAt_id)
    have haQ : AnalyticAt ℂ (fun u => (Q.map F.subtype).eval (L.weierstrassP u)) w := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    have haP : AnalyticAt ℂ (fun u => (P.map F.subtype).eval (L.weierstrassP u)) w := by
      simp_rw [Polynomial.eval_eq_sum_range]; fun_prop
    exact (haQ.mul ha2).sub haP
  have hG_punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Sᶜ ∧ G z = 0 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      L.compl_lattice_sdiff_singleton_mem_nhds 0
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), α * z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
      have hc : ContinuousAt (fun z : ℂ => α * z) 0 := continuousAt_const.mul continuousAt_id
      exact hc.eventually (by dsimp only; rw [mul_zero]; exact L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2,
      hPQ_punct, self_mem_nhdsWithin] with z hz1 hz2 hPQz hzne
    have hz_ne : z ≠ 0 := hzne
    have hzS : z ∈ Sᶜ := by
      rintro (hm | ⟨l, hl, rfl⟩)
      · simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz1
        exact hz_ne (hz1 hm)
      · simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz2
        have hαl : α * (α⁻¹ * l) = l := by field_simp [hα]
        rw [hαl] at hz2
        have hl0 := hz2 hl
        exact hz_ne (by simp [hl0])
    exact ⟨hzS, sub_eq_zero.mpr hPQz⟩
  rw [eventually_nhdsWithin_iff, Metric.nhds_basis_ball.eventually_iff] at hG_punct
  obtain ⟨δ, hδ0, hδ⟩ := hG_punct
  let w₀ : ℂ := (δ / 2 : ℝ)
  have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, w₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ0)]
    linarith
  have hw₀_S : w₀ ∈ Sᶜ := (hδ hw₀_ball hw₀_ne).1
  have hG_ev0 : G =ᶠ[𝓝 w₀] 0 := by
    have hball_nhds : Metric.ball (0 : ℂ) δ \ {0} ∈ 𝓝 w₀ :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw₀_ball, hw₀_ne⟩
    filter_upwards [hball_nhds] with u ⟨hu_b, hu_ne⟩
    exact (hδ hu_b (Set.mem_singleton_iff.not.mp hu_ne)).2
  refine ⟨P, Q, hcop, hQ_ne, fun z hz hαz => ?_⟩
  have hzS : z ∈ Sᶜ := by
    rintro (hm | ⟨l, hl, rfl⟩)
    · exact hz hm
    · exact hαz (by simpa [mul_inv_cancel_left₀ hα] using hl)
  exact sub_eq_zero.mp (hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hw₀_S hG_ev0 hzS)

/-- **Theorem 2 (CM endomorphism rationality over `F`):**
    If `L.g₂, L.g₃ ∈ F` and `α ∈ F \ {0}` preserves `L.lattice`, then for any `u ∉ L.lattice`
    with `α * u ∉ L.lattice`, if `L.weierstrassP u ∈ F` and `L.derivWeierstrassP u / 2 ∈ F`,
    then `L.weierstrassP (α * u) ∈ F` and `L.derivWeierstrassP (α * u) / 2 ∈ F`. -/
theorem cm_endomorphism_mem_subfield (L : PeriodPair) (F : Subfield ℂ)
    (hg₂ : L.g₂ ∈ F) (hg₃ : L.g₃ ∈ F)
    (α : ℂ) (hαF : α ∈ F) (hα : α ≠ 0)
    (hlat : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℂ) (hu : u ∉ L.lattice) (hαu : α * u ∉ L.lattice)
    (huP : L.weierstrassP u ∈ F) (huP' : L.derivWeierstrassP u / 2 ∈ F) :
    L.weierstrassP (α * u) ∈ F ∧ L.derivWeierstrassP (α * u) / 2 ∈ F := by
  obtain ⟨P, Q, hcop, _, hPQ⟩ :=
    even_elliptic_eq_rat_weierstrassP_over_subfield L F hg₂ hg₃ α hαF hα hlat
  -- Helper: evaluating `R.map F.subtype` at `x ∈ F` stays in `F`.
  have heval_mem : ∀ (R : Polynomial F) {x : ℂ}, x ∈ F → (R.map F.subtype).eval x ∈ F := by
    intro R x hx
    let xF : F := ⟨x, hx⟩
    have : (R.map F.subtype).eval x = ((R.eval xF : F) : ℂ) := by
      rw [show x = F.subtype xF from rfl, Polynomial.eval_map_apply]
      rfl
    rw [this]
    exact (R.eval xF).property
  -- Show `(Q.map F.subtype).eval (L.weierstrassP u) ≠ 0` using coprimality of `P` and `Q`.
  have hQu_ne : (Q.map F.subtype).eval (L.weierstrassP u) ≠ 0 := by
    intro h0
    have hP0 : (P.map F.subtype).eval (L.weierstrassP u) = 0 := by
      have h1 := hPQ u hu hαu
      rw [h0, zero_mul] at h1
      exact h1.symm
    let xF : F := ⟨L.weierstrassP u, huP⟩
    have hQF : Q.eval xF = 0 := by
      apply F.subtype.injective
      rw [map_zero, ← Polynomial.eval_map_apply]
      simpa [xF] using h0
    have hPF : P.eval xF = 0 := by
      apply F.subtype.injective
      rw [map_zero, ← Polynomial.eval_map_apply]
      simpa [xF] using hP0
    have hdvdP : Polynomial.X - Polynomial.C xF ∣ P := Polynomial.dvd_iff_isRoot.mpr hPF
    have hdvdQ : Polynomial.X - Polynomial.C xF ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQF
    have hunit : IsUnit (Polynomial.X - Polynomial.C xF) := hcop.isUnit_of_dvd' hdvdP hdvdQ
    have hdeg0 : (Polynomial.X - Polynomial.C xF).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg1 : (Polynomial.X - Polynomial.C xF).natDegree = 1 := Polynomial.natDegree_X_sub_C xF
    omega
  -- Part 1: `L.weierstrassP (α * u) ∈ F`.
  have hPαu_mem : L.weierstrassP (α * u) ∈ F := by
    have h1 := hPQ u hu hαu
    have heq : L.weierstrassP (α * u) =
        (P.map F.subtype).eval (L.weierstrassP u) / (Q.map F.subtype).eval (L.weierstrassP u) :=
      eq_div_of_mul_eq hQu_ne (by rw [mul_comm]; exact h1)
    rw [heq]
    exact F.div_mem (heval_mem P huP) (heval_mem Q huP)
  -- Part 2: Differentiate `(Q.map F.subtype)(℘ z) * ℘(α z) = (P.map F.subtype)(℘ z)` at `z = u`.
  have hP'αu_mem : L.derivWeierstrassP (α * u) / 2 ∈ F := by
    have h1 : ∀ᶠ z in 𝓝 u, z ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hu
    have h2 : ∀ᶠ z in 𝓝 u, α * z ∉ L.lattice :=
      (continuousAt_const.mul continuousAt_id).eventually
        (L.isClosed_lattice.isOpen_compl.mem_nhds hαu)
    have heq_nhds : (fun z => (Q.map F.subtype).eval (L.weierstrassP z) * L.weierstrassP (α * z))
        =ᶠ[𝓝 u] (fun z => (P.map F.subtype).eval (L.weierstrassP z)) := by
      filter_upwards [h1, h2] with z hz1 hz2
      exact hPQ z hz1 hz2
    have hdu : HasDerivAt L.weierstrassP (L.derivWeierstrassP u) u := by
      have h := ((L.differentiableOn_weierstrassP u hu).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hu)).hasDerivAt
      simpa [L.deriv_weierstrassP] using h
    have hdαu : HasDerivAt (fun z => L.weierstrassP (α * z)) (L.derivWeierstrassP (α * u) * α) u := by
      have hm : HasDerivAt (fun z : ℂ => α * z) α u := by
        simpa using (hasDerivAt_id u).const_mul α
      have hp : HasDerivAt L.weierstrassP (L.derivWeierstrassP (α * u)) (α * u) := by
        have h := ((L.differentiableOn_weierstrassP (α * u) hαu).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hαu)).hasDerivAt
        simpa [L.deriv_weierstrassP] using h
      exact hp.comp u hm
    have hdQ : HasDerivAt (fun z => (Q.map F.subtype).eval (L.weierstrassP z))
        ((Q.map F.subtype).derivative.eval (L.weierstrassP u) * L.derivWeierstrassP u) u :=
      ((Q.map F.subtype).hasDerivAt (L.weierstrassP u)).comp u hdu
    have hdP : HasDerivAt (fun z => (P.map F.subtype).eval (L.weierstrassP z))
        ((P.map F.subtype).derivative.eval (L.weierstrassP u) * L.derivWeierstrassP u) u :=
      ((P.map F.subtype).hasDerivAt (L.weierstrassP u)).comp u hdu
    have huniq := ((hdQ.mul hdαu).congr_of_eventuallyEq heq_nhds.symm).unique hdP
    have hden_ne : (Q.map F.subtype).eval (L.weierstrassP u) * α ≠ 0 := mul_ne_zero hQu_ne hα
    have hsolve : L.derivWeierstrassP (α * u) / 2 =
        (((P.map F.subtype).derivative.eval (L.weierstrassP u) -
          (Q.map F.subtype).derivative.eval (L.weierstrassP u) * L.weierstrassP (α * u)) *
          (L.derivWeierstrassP u / 2)) /
        ((Q.map F.subtype).eval (L.weierstrassP u) * α) := by
      rw [eq_div_iff hden_ne]
      linear_combination huniq / 2
    rw [hsolve]
    have hdP_mem : (P.map F.subtype).derivative.eval (L.weierstrassP u) ∈ F := by
      rw [Polynomial.derivative_map]
      exact heval_mem P.derivative huP
    have hdQ_mem : (Q.map F.subtype).derivative.eval (L.weierstrassP u) ∈ F := by
      rw [Polynomial.derivative_map]
      exact heval_mem Q.derivative huP
    exact F.div_mem
      (F.mul_mem (F.sub_mem hdP_mem (F.mul_mem hdQ_mem hPαu_mem)) huP')
      (F.mul_mem (heval_mem Q huP) hαF)
  exact ⟨hPαu_mem, hP'αu_mem⟩

/-! ### Section 4: Integral Projective Coordinate Bound from Naïve Height (Theorem 3) -/

/-- The short Weierstrass curve `y² = x³ + A x + B` over a field `K` (`A, B ∈ ℤ`). -/
def shortWeierstrassCurve (K : Type*) [Field K] (A B : ℤ) : WeierstrassCurve K :=
  ⟨0, 0, 0, A, B⟩

/-- For any number field `K` with an embedding `ι : K →+* ℂ`, `‖ι x‖ ≤ Height.mulHeight₁ x`. -/
private lemma norm_embed_le_mulHeight₁ {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (x : K) :
    ‖ι x‖ ≤ Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  have hfin_ge : (1 : ℝ) ≤ ∏ᶠ v : NumberField.FinitePlace K, max (v x) 1 := by
    have hfin : (Function.mulSupport fun v : NumberField.FinitePlace K => max (v x) 1).Finite := by
      by_cases hx : x = 0
      · subst hx; simp
      · refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset fun v hv => ?_
        simp only [Function.mem_mulSupport, ne_eq] at hv ⊢
        intro h1
        apply hv
        simp [h1]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)]
    refine Finset.induction_on hfin.toFinset (by simp) fun a s ha ih => ?_
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) ih
  let v₀ : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk ι
  have hinf_ge : max (v₀ x) 1 ≤ ∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult := by
    have hpow : max (v₀ x) 1 ≤ max (v₀ x) 1 ^ v₀.mult := by
      have hm : 1 ≤ v₀.mult := Nat.one_le_iff_ne_zero.mpr v₀.mult_ne_zero
      calc max (v₀ x) 1 = max (v₀ x) 1 ^ 1 := (pow_one _).symm
        _ ≤ max (v₀ x) 1 ^ v₀.mult := pow_le_pow_right₀ (le_max_right _ _) hm
    have hprod : max (v₀ x) 1 ^ v₀.mult ≤ ∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hrest : (1 : ℝ) ≤ ∏ v ∈ Finset.univ.erase v₀, max (v x) 1 ^ v.mult := by
        refine Finset.induction_on (Finset.univ.erase v₀) (by simp) fun a s ha ih => ?_
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) ih
      exact le_mul_of_one_le_right (by positivity) hrest
    exact hpow.trans hprod
  have hv₀_eq : v₀ x = ‖ι x‖ := by simp [v₀]
  calc ‖ι x‖ = v₀ x := hv₀_eq.symm
    _ ≤ max (v₀ x) 1 := le_max_left _ _
    _ ≤ ∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult := hinf_ge
    _ ≤ (∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult) *
          ∏ᶠ v : NumberField.FinitePlace K, max (v x) 1 :=
        le_mul_of_one_le_right (Finset.prod_nonneg fun v _ => by positivity) hfin_ge

/-- If `z ^ 2` is integral over `ℤ`, then `z` is integral over `ℤ`. -/
private lemma isIntegral_of_sq_isIntegral {R : Type*} [CommRing R] {z : R}
    (hsq : IsIntegral ℤ (z ^ 2)) : IsIntegral ℤ z := by
  let S := integralClosure ℤ R
  have hz2 : z ^ 2 ∈ S := hsq
  have hint_S : IsIntegral S z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨z ^ 2, hz2⟩, ?_, ?_⟩
    · monicity!
    · simp [S, sub_self]
  exact isIntegral_trans (R := ℤ) (A := S) (B := R) z hint_S

/-- General number-field integral projective representative bound:
    For any number field `K` with embedding `ι : K →+* ℂ`, integers `A, B : ℤ`, and any affine
    point `P = .some x y hns` on `y² = x³ + A x + B`, there exist `X, Y, Z ∈ K` such that
    `IsIntegral ℤ (ι X)`, `IsIntegral ℤ (ι Y)`, `IsIntegral ℤ (ι Z)`, `Z ≠ 0`, `X / Z = x`,
    `Y / Z = y`, and
    `max ‖ι X‖ (max ‖ι Y‖ ‖ι Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight)`. -/
theorem exists_integral_proj_rep_of_naiveHeight_numberField
    {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ) (A B : ℤ)
    (x y : K) (hns : (shortWeierstrassCurve K A B).toAffine.Nonsingular x y) :
    let P : (shortWeierstrassCurve K A B).toAffine.Point := .some x y hns
    ∃ X Y Z : K,
      IsIntegral ℤ (ι X) ∧ IsIntegral ℤ (ι Y) ∧ IsIntegral ℤ (ι Z) ∧
      Z ≠ 0 ∧ X / Z = x ∧ Y / Z = y ∧
      max ‖ι X‖ (max ‖ι Y‖ ‖ι Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
  intro P
  have hheight : Height.mulHeight₁ x = Real.exp P.naiveHeight := by
    have h1 : P.naiveHeight = Height.logHeight₁ x := by
      simpa [P, WeierstrassCurve.Affine.Point.xRep] using
        (WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁ (P := P))
    rw [h1, Height.logHeight₁, Real.exp_log (Height.mulHeight₁_pos x)]
  have hH_ge1 : (1 : ℝ) ≤ Real.exp P.naiveHeight := by
    rw [← hheight]
    exact Height.one_le_mulHeight₁ x
  obtain ⟨n, hn_ne, hn_le, hnx_int⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hn_le_exp : (n : ℝ) ≤ Real.exp P.naiveHeight := hheight ▸ hn_le
  have hx_le_exp : ‖ι x‖ ≤ Real.exp P.naiveHeight := hheight ▸ norm_embed_le_mulHeight₁ ι x
  -- Define `Z₀ = n^2`, `X₀ = n^2 * x`, `Y₀ = n^2 * y`.
  let Z₀ : K := (n : K) ^ 2
  let X₀ : K := (n : K) ^ 2 * x
  let Y₀ : K := (n : K) ^ 2 * y
  have hnK_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hZ_ne : Z₀ ≠ 0 := pow_ne_zero 2 hnK_ne
  -- Integrality of `ι Z₀`, `ι X₀`, `ι Y₀`.
  have hZ_int : IsIntegral ℤ (ι Z₀) := by
    have : ι Z₀ = ((n ^ 2 : ℕ) : ℂ) := by simp [Z₀]
    rw [this]; exact isIntegral_natCast _
  have hnx_int_C : IsIntegral ℤ ((n : ℂ) * ι x) := by
    have h1 := hnx_int.map (RingHom.toIntAlgHom ι)
    simpa using h1
  have hX_int : IsIntegral ℤ (ι X₀) := by
    have : ι X₀ = (n : ℂ) * ((n : ℂ) * ι x) := by simp [X₀]; ring
    rw [this]
    exact (isIntegral_natCast n).mul hnx_int_C
  -- Curve equation `y² = x³ + A x + B`.
  have hcurve : y ^ 2 = x ^ 3 + (A : K) * x + (B : K) := by
    have heq := hns.left
    simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero] at heq
    linear_combination heq
  have hY_int : IsIntegral ℤ (ι Y₀) := by
    apply isIntegral_of_sq_isIntegral
    have hY2 : (ι Y₀) ^ 2 = (n : ℂ) * ((n : ℂ) * ι x) ^ 3 +
        (A : ℂ) * (n : ℂ) ^ 3 * ((n : ℂ) * ι x) + (B : ℂ) * (n : ℂ) ^ 4 := by
      have hcurveC := congrArg ι hcurve
      simp only [map_pow, map_add, map_mul, map_intCast] at hcurveC
      simp only [Y₀, map_mul, map_pow, map_natCast]
      linear_combination (n : ℂ) ^ 4 * hcurveC
    rw [hY2]
    exact (((isIntegral_natCast n).mul (hnx_int_C.pow 3)).add
      (((isIntegral_intCast A).mul ((isIntegral_natCast n).pow 3)).mul hnx_int_C)).add
      ((isIntegral_intCast B).mul ((isIntegral_natCast n).pow 4))
  -- Archimedean bounds on `‖ι Z₀‖`, `‖ι X₀‖`, `‖ι Y₀‖`.
  have hC1_ge1 : (1 : ℝ) ≤ 1 + |(A : ℝ)| + |(B : ℝ)| := by
    linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  have hnn : 0 ≤ P.naiveHeight := by
    have := Real.log_le_log zero_lt_one hH_ge1
    simpa using this
  have hZ_norm : ‖ι Z₀‖ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
    have h1 : ‖ι Z₀‖ = (n : ℝ) ^ 2 := by simp [Z₀]
    rw [h1]
    have hexp2 : Real.exp (2 * P.naiveHeight) ≤ Real.exp (4 * P.naiveHeight) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (n : ℝ) ^ 2 ≤ (Real.exp P.naiveHeight) ^ 2 := by gcongr
      _ = Real.exp (2 * P.naiveHeight) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp (4 * P.naiveHeight) := hexp2
      _ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) hC1_ge1
  have hX_norm : ‖ι X₀‖ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
    have h1 : ‖ι X₀‖ = (n : ℝ) ^ 2 * ‖ι x‖ := by simp [X₀]
    rw [h1]
    have hexp3 : Real.exp (3 * P.naiveHeight) ≤ Real.exp (4 * P.naiveHeight) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (n : ℝ) ^ 2 * ‖ι x‖
        ≤ (Real.exp P.naiveHeight) ^ 2 * Real.exp P.naiveHeight := by gcongr
      _ = (Real.exp P.naiveHeight) ^ 3 := by ring
      _ = Real.exp (3 * P.naiveHeight) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp (4 * P.naiveHeight) := hexp3
      _ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) hC1_ge1
  have hY_norm : ‖ι Y₀‖ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
    have h1 : ‖ι Y₀‖ = (n : ℝ) ^ 2 * ‖ι y‖ := by simp [Y₀]
    rw [h1]
    have hy_sq : ‖ι y‖ ^ 2 ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (3 * P.naiveHeight) := by
      have hcurveC := congrArg ι hcurve
      simp only [map_pow, map_add, map_mul, map_intCast] at hcurveC
      have hnorm : ‖ι y‖ ^ 2 = ‖(ι x) ^ 3 + (A : ℂ) * ι x + (B : ℂ)‖ := by
        rw [← norm_pow, hcurveC]
      rw [hnorm]
      have hE3 : (Real.exp P.naiveHeight) ^ 3 = Real.exp (3 * P.naiveHeight) := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
      have hE1_le_E3 : Real.exp P.naiveHeight ≤ Real.exp (3 * P.naiveHeight) :=
        Real.exp_le_exp.mpr (by linarith)
      have h1_le_E3 : (1 : ℝ) ≤ Real.exp (3 * P.naiveHeight) := hH_ge1.trans hE1_le_E3
      calc ‖(ι x) ^ 3 + (A : ℂ) * ι x + (B : ℂ)‖
          ≤ ‖(ι x) ^ 3 + (A : ℂ) * ι x‖ + ‖(B : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(ι x) ^ 3‖ + ‖(A : ℂ) * ι x‖ + ‖(B : ℂ)‖ := by linarith [norm_add_le ((ι x) ^ 3) ((A : ℂ) * ι x)]
        _ = ‖ι x‖ ^ 3 + |(A : ℝ)| * ‖ι x‖ + |(B : ℝ)| := by simp [Complex.norm_intCast]
        _ ≤ (Real.exp P.naiveHeight) ^ 3 + |(A : ℝ)| * Real.exp P.naiveHeight + |(B : ℝ)| * 1 := by
            have hA0 : 0 ≤ |(A : ℝ)| := abs_nonneg _
            gcongr; simp
        _ ≤ Real.exp (3 * P.naiveHeight) + |(A : ℝ)| * Real.exp (3 * P.naiveHeight) +
            |(B : ℝ)| * Real.exp (3 * P.naiveHeight) := by
            rw [hE3]
            have hA0 : 0 ≤ |(A : ℝ)| := abs_nonneg _
            have hB0 : 0 ≤ |(B : ℝ)| := abs_nonneg _
            nlinarith
        _ = (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (3 * P.naiveHeight) := by ring
    have hy_le : ‖ι y‖ ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (2 * P.naiveHeight) := by
      have hsq_rhs : ((1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (2 * P.naiveHeight)) ^ 2 =
          (1 + |(A : ℝ)| + |(B : ℝ)|) ^ 2 * Real.exp (4 * P.naiveHeight) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have hE3_le_E4 : Real.exp (3 * P.naiveHeight) ≤ Real.exp (4 * P.naiveHeight) :=
        Real.exp_le_exp.mpr (by linarith)
      have hC_sq : 1 + |(A : ℝ)| + |(B : ℝ)| ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) ^ 2 := by
        nlinarith [hC1_ge1]
      have hsq_le : ‖ι y‖ ^ 2 ≤ ((1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (2 * P.naiveHeight)) ^ 2 := by
        rw [hsq_rhs]
        exact hy_sq.trans (mul_le_mul hC_sq hE3_le_E4 (Real.exp_nonneg _) (by positivity))
      have hR_nn : 0 ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (2 * P.naiveHeight) := by positivity
      nlinarith [norm_nonneg (ι y), hR_nn]
    calc (n : ℝ) ^ 2 * ‖ι y‖
        ≤ (Real.exp P.naiveHeight) ^ 2 * ((1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (2 * P.naiveHeight)) := by
            gcongr
      _ = (1 + |(A : ℝ)| + |(B : ℝ)|) * (Real.exp (2 * P.naiveHeight) * Real.exp (2 * P.naiveHeight)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring
      _ = (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
            rw [← Real.exp_add]; ring_nf
  refine ⟨X₀, Y₀, Z₀, hX_int, hY_int, hZ_int, hZ_ne, ?_, ?_, max_le hX_norm (max_le hY_norm hZ_norm)⟩
  · dsimp only [X₀, Z₀]; exact mul_div_cancel_left₀ x hZ_ne
  · dsimp only [Y₀, Z₀]; exact mul_div_cancel_left₀ y hZ_ne

/-- **Theorem 3 (Integral projective coordinate bound over any finite-degree subfield `F ⊆ ℂ`,
    covering both `ℚ` and imaginary quadratic fields):** -/
theorem exists_integral_proj_rep_of_naiveHeight
    (F : Subfield ℂ) [FiniteDimensional ℚ F] (A B : ℤ)
    (x y : F) (hns : (shortWeierstrassCurve F A B).toAffine.Nonsingular x y) :
    let _ : NumberField F := {}
    let P : (shortWeierstrassCurve F A B).toAffine.Point := .some x y hns
    ∃ X Y Z : ℂ,
      IsIntegral ℤ X ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Z ∧
      X ∈ F ∧ Y ∈ F ∧ Z ∈ F ∧
      Z ≠ 0 ∧ X / Z = (x : ℂ) ∧ Y / Z = (y : ℂ) ∧
      max ‖X‖ (max ‖Y‖ ‖Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
  let _ : NumberField F := {}
  obtain ⟨XF, YF, ZF, hX, hY, hZ, hZ_ne, hXZ, hYZ, hbound⟩ :=
    exists_integral_proj_rep_of_naiveHeight_numberField F.subtype A B x y hns
  refine ⟨(XF : ℂ), (YF : ℂ), (ZF : ℂ), hX, hY, hZ, XF.property, YF.property, ZF.property,
    ?_, ?_, ?_, hbound⟩
  · exact_mod_cast hZ_ne
  · have := congrArg F.subtype hXZ; simpa using this
  · have := congrArg F.subtype hYZ; simpa using this

/-- Specialization of Theorem 3 to any imaginary quadratic field `F ⊆ ℂ` (`e = 1`). -/
theorem exists_integral_proj_rep_of_naiveHeight_imagQuad
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F) (A B : ℤ)
    (x y : F) (hns : (shortWeierstrassCurve F A B).toAffine.Nonsingular x y) :
    letI : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF.1]; norm_num)
    let _ : NumberField F := {}
    let P : (shortWeierstrassCurve F A B).toAffine.Point := .some x y hns
    ∃ X Y Z : ℂ,
      IsIntegral ℤ X ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Z ∧
      X ∈ F ∧ Y ∈ F ∧ Z ∈ F ∧
      Z ≠ 0 ∧ X / Z = (x : ℂ) ∧ Y / Z = (y : ℂ) ∧
      max ‖X‖ (max ‖Y‖ ‖Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
  have _ : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF.1]; norm_num)
  exact exists_integral_proj_rep_of_naiveHeight F A B x y hns

/-- Specialization of Theorem 3 to `ℚ` (`e = 2`). -/
theorem exists_integral_proj_rep_of_naiveHeight_rat
    (A B : ℤ) (x y : ℚ) (hns : (shortWeierstrassCurve ℚ A B).toAffine.Nonsingular x y) :
    let P : (shortWeierstrassCurve ℚ A B).toAffine.Point := .some x y hns
    ∃ X Y Z : ℂ,
      IsIntegral ℤ X ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Z ∧
      (∃ x₀ : ℚ, (x₀ : ℂ) = X) ∧ (∃ y₀ : ℚ, (y₀ : ℂ) = Y) ∧ (∃ z₀ : ℚ, (z₀ : ℂ) = Z) ∧
      Z ≠ 0 ∧ X / Z = (x : ℂ) ∧ Y / Z = (y : ℂ) ∧
      max ‖X‖ (max ‖Y‖ ‖Z‖) ≤ (1 + |(A : ℝ)| + |(B : ℝ)|) * Real.exp (4 * P.naiveHeight) := by
  obtain ⟨XQ, YQ, ZQ, hX, hY, hZ, hZ_ne, hXZ, hYZ, hbound⟩ :=
    exists_integral_proj_rep_of_naiveHeight_numberField (algebraMap ℚ ℂ) A B x y hns
  refine ⟨(XQ : ℂ), (YQ : ℂ), (ZQ : ℂ), hX, hY, hZ, ⟨XQ, rfl⟩, ⟨YQ, rfl⟩, ⟨ZQ, rfl⟩,
    by exact_mod_cast hZ_ne, ?_, ?_, hbound⟩
  · have := congrArg (algebraMap ℚ ℂ) hXZ; simpa using this
  · have := congrArg (algebraMap ℚ ℂ) hYZ; simpa using this

end EllipticLog.CMRationality
