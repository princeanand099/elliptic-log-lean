import EllipticLog.PeriodCaseCore
import EllipticLog.PeriodReduction
import EllipticLog.PointGridCore
import EllipticLog.CMArithmeticCore
import EllipticLog.NormalBasis
import EllipticLog.CurveInequalityCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Period / Torsion Interpolation Bridge (Section 7)

This module bridges the period/torsion case (`N * u ∈ L.lattice` with `N ≥ 1`, `u ≠ 0`)
into the exact same `Section567Pipeline` geometry as the infinite-order case:

1. **Distinctness of period-case centres** (`period_centres_distinct_nonCM`,
   `period_centres_distinct_CM`, `period_centres_distinct`, `period_centre_tuples_distinct`):
   When `r = p₁ / q₁ ∈ ℚ \ {0}` is a nonzero rational approximation to a nonzero real period
   `ω ∈ L.lattice \ {0}`:
   - For `e = 2` (non-CM, `Λ_grid = {1, ..., K}`), the `K` points `c_λ = λ * r` are pairwise
     distinct (`λ₁ ≠ λ₂ → c_{λ₁} ≠ c_{λ₂}`).
   - For `e = 1` (CM, `Λ_grid = {j + k α | 1 ≤ j, k ≤ L}` with `α.im ≠ 0`), the `K = L²` points
     `c_λ = (j + k α) * r` are pairwise distinct.

2. **Reduction of torsion points to real periods** (`torsion_reduces_to_period`):
   Using `ReductionToShortWeierstrass.diophantine_bound_of_rat_mul`, if `1 ≤ N` and
   `(N : ℂ) * (u : ℂ) ∈ L.lattice` with `u ≠ 0`, then `ω := (N : ℝ) * u` satisfies `ω ≠ 0`,
   `(ω : ℂ) ∈ L.lattice`, and any Diophantine bound on `ω` immediately transfers to `u`.

3. **Single-fiber polynomial interpolation degree bound** (`single_fiber_curve_bound_period`):
   In the period case all `K` centres share the constant basepoint `Q₀ ∈ E°` and lie on the
   single line `L_line = {t • r | t ∈ ℂ} ⊂ 𝔸^m` (`periodLine r`):
   - `mem_periodLine_iff`: for `r 0 ≠ 0`, `x ∈ periodLine r` iff `x j - (r j / r 0) * x 0 = 0`
     for all `j : Fin m`.
   - `curve_not_in_periodLine_exists_hyperplane`: any curve `Γ ⊄ periodLine r` misses some
     coordinate hyperplane `X_j - (r_j / r_0) X_0 = 0` containing `periodLine r`.
   - `mvPolynomial_roots_on_periodLine_le_totalDegree`: any polynomial `P ∈ ℂ[X₁, ..., Xₘ]`
     not vanishing identically on `periodLine r` vanishes at most `P.totalDegree` times on
     `periodLine r`.
   - `periodLine_curve_ineq`: on `Γ = periodLine r`, `ord_{P_λ}(X_i - λ r_i) = 1` for every `i`,
     so `h_P = min_i (1 / v_i) = θ / w_m` and `d_W(L_line) = max_i (1 / w_i) = 1 / w_1`.
     Whenever `w_m > (1 + σ) * K * θ * w_1`, we have `(1 + σ) * (K * θ / w_m) < 1 / w_1`.
   - `single_fiber_curve_bound_period`: combines both branches (`Γ ⊄ L_line` via
     `CurveInequalityCore.step4_single_fiber_contradiction` and `Γ = L_line` via
     `periodLine_curve_ineq`) to yield `(1 + σ) * H_sum < d_W`.
-/

namespace EllipticLog.PeriodInterpolationBridge

/-! ## Section 1: Distinctness of Period-Case Centres -/

/-- Non-CM (`e = 2`) period-case centre distinctness: for any nonzero rational `r : ℚ`,
    the map `λ ↦ (λ : ℂ) * (r : ℂ)` is injective on `ℤ`, hence pairwise distinct on
    `{1, ..., K}`. -/
theorem period_centres_distinct_nonCM {r : ℚ} (hr : r ≠ 0) {lam₁ lam₂ : ℤ}
    (hne : lam₁ ≠ lam₂) :
    (lam₁ : ℂ) * (r : ℂ) ≠ (lam₂ : ℂ) * (r : ℂ) := by
  intro heq
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hlam : (lam₁ : ℂ) = (lam₂ : ℂ) := mul_right_cancel₀ hrC heq
  exact hne (by exact_mod_cast hlam)

/-- Non-CM (`e = 2`) period-case centre distinctness with explicit fraction `p₁ / q₁`. -/
theorem period_centres_distinct_nonCM_frac {p₁ q₁ : ℤ} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0)
    {lam₁ lam₂ : ℕ} (hne : lam₁ ≠ lam₂) :
    (lam₁ : ℂ) * ((p₁ : ℂ) / (q₁ : ℂ)) ≠ (lam₂ : ℂ) * ((p₁ : ℂ) / (q₁ : ℂ)) := by
  have hr : ((p₁ : ℚ) / (q₁ : ℚ)) ≠ 0 := div_ne_zero (by exact_mod_cast hp₁) (by exact_mod_cast hq₁)
  have hneZ : (lam₁ : ℤ) ≠ (lam₂ : ℤ) := by exact_mod_cast hne
  have h := period_centres_distinct_nonCM hr hneZ
  simpa [Rat.cast_div, Rat.cast_intCast] using h

/-- Cardinality of the non-CM (`e = 2`) period-case centre grid `{λ * r | 1 ≤ λ ≤ K}` is `K`. -/
theorem period_centres_card_nonCM {r : ℚ} (hr : r ≠ 0) (K : ℕ) :
    ((Finset.Icc 1 K).image (fun lam : ℕ => (lam : ℂ) * (r : ℂ))).card = K := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    by_contra hne
    have hneZ : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hne
    exact period_centres_distinct_nonCM hr hneZ (by simpa using hab)

/-- CM (`e = 1`) period-case centre distinctness: for any `α : ℂ` with `α.im ≠ 0` and any
    nonzero rational `r : ℚ`, the map `(j, k) ↦ ((j : ℂ) + (k : ℂ) * α) * (r : ℂ)` is
    injective on `ℤ × ℤ`, hence pairwise distinct on `{1, ..., L} × {1, ..., L}`. -/
theorem period_centres_distinct_CM {α : ℂ} (hαim : α.im ≠ 0) {r : ℚ} (hr : r ≠ 0)
    {j₁ k₁ j₂ k₂ : ℤ} (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    ((j₁ : ℂ) + (k₁ : ℂ) * α) * (r : ℂ) ≠ ((j₂ : ℂ) + (k₂ : ℂ) * α) * (r : ℂ) := by
  intro heq
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hlin : (j₁ : ℂ) + (k₁ : ℂ) * α = (j₂ : ℂ) + (k₂ : ℂ) * α :=
    mul_right_cancel₀ hrC heq
  have him := congrArg Complex.im hlin
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add] at him
  have hkR : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ hαim him
  have hk : k₁ = k₂ := by exact_mod_cast hkR
  subst hk
  have hjC : (j₁ : ℂ) = (j₂ : ℂ) := add_right_cancel hlin
  have hj : j₁ = j₂ := by exact_mod_cast hjC
  exact hne (Prod.ext hj rfl)

/-- CM (`e = 1`) period-case centre distinctness with explicit fraction `p₁ / q₁`. -/
theorem period_centres_distinct_CM_frac {α : ℂ} (hαim : α.im ≠ 0)
    {p₁ q₁ : ℤ} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0)
    {j₁ k₁ j₂ k₂ : ℕ} (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    ((j₁ : ℂ) + (k₁ : ℂ) * α) * ((p₁ : ℂ) / (q₁ : ℂ)) ≠
      ((j₂ : ℂ) + (k₂ : ℂ) * α) * ((p₁ : ℂ) / (q₁ : ℂ)) := by
  have hr : ((p₁ : ℚ) / (q₁ : ℚ)) ≠ 0 := div_ne_zero (by exact_mod_cast hp₁) (by exact_mod_cast hq₁)
  have hneZ : ((j₁ : ℤ), (k₁ : ℤ)) ≠ ((j₂ : ℤ), (k₂ : ℤ)) := by
    intro h
    have h1 : (j₁ : ℤ) = (j₂ : ℤ) := congrArg Prod.fst h
    have h2 : (k₁ : ℤ) = (k₂ : ℤ) := congrArg Prod.snd h
    exact hne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  have h := period_centres_distinct_CM hαim hr hneZ
  simpa [Rat.cast_div, Rat.cast_intCast] using h

/-- Cardinality of the CM (`e = 1`) period-case centre grid
    `{(j + k α) * r | 1 ≤ j, k ≤ L}` is `L²`. -/
theorem period_centres_card_CM {α : ℂ} (hαim : α.im ≠ 0) {r : ℚ} (hr : r ≠ 0) (L : ℕ) :
    (((Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L)).image
      (fun p : ℕ × ℕ => ((p.1 : ℂ) + (p.2 : ℂ) * α) * (r : ℂ))).card = L ^ 2 := by
  rw [Finset.card_image_of_injective]
  · simp [sq]
  · intro a b hab
    by_contra hne
    have hneZ : ((a.1 : ℤ), (a.2 : ℤ)) ≠ ((b.1 : ℤ), (b.2 : ℤ)) := by
      intro h
      have h1 : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.fst h
      have h2 : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.snd h
      exact hne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
    exact period_centres_distinct_CM hαim hr hneZ (by simpa using hab)

/-- Unified distinctness of period-case centres for both non-CM (`e = 2`) and CM (`e = 1`). -/
theorem period_centres_distinct {r : ℚ} (hr : r ≠ 0) :
    (∀ lam₁ lam₂ : ℤ, lam₁ ≠ lam₂ → (lam₁ : ℂ) * (r : ℂ) ≠ (lam₂ : ℂ) * (r : ℂ)) ∧
    (∀ α : ℂ, α.im ≠ 0 →
      ∀ j₁ k₁ j₂ k₂ : ℤ, (j₁, k₁) ≠ (j₂, k₂) →
        ((j₁ : ℂ) + (k₁ : ℂ) * α) * (r : ℂ) ≠ ((j₂ : ℂ) + (k₂ : ℂ) * α) * (r : ℂ)) :=
  ⟨fun _ _ hne => period_centres_distinct_nonCM hr hne,
   fun _ hαim _ _ _ _ hne => period_centres_distinct_CM hαim hr hne⟩

/-- Vector-valued `m`-tuple centre distinctness: if `r : Fin m → ℚ` has a nonzero coordinate
    `r i₀ ≠ 0`, then the `m`-tuples `c_λ = (λ * r 0, ..., λ * r (m-1))` are pairwise distinct
    for distinct multipliers `lam₁ ≠ lam₂ : ℂ`. -/
theorem period_centre_tuples_distinct {m : ℕ} {r : Fin m → ℚ} {i₀ : Fin m} (hr : r i₀ ≠ 0)
    {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂) :
    (fun i : Fin m => lam₁ * (r i : ℂ)) ≠ (fun i : Fin m => lam₂ * (r i : ℂ)) := by
  intro heq
  have hi := congr_fun heq i₀
  have hrC : (r i₀ : ℂ) ≠ 0 := by exact_mod_cast hr
  exact hne (mul_right_cancel₀ hrC hi)

/-! ## Section 2: Reduction of Torsion Points to Real Periods -/

/-- **Torsion-to-period reduction (`torsion_reduces_to_period`):**
    If `1 ≤ N`, `u ≠ 0`, and `(N : ℂ) * (u : ℂ) ∈ L.lattice`, then `ω := (N : ℝ) * u`
    is a nonzero real period (`ω ≠ 0` and `(ω : ℂ) ∈ L.lattice`), and any Diophantine
    lower bound for `ω` with exponent `μ₀` immediately yields the same Diophantine lower
    bound for `u` via `ReductionToShortWeierstrass.diophantine_bound_of_rat_mul`. -/
theorem torsion_reduces_to_period (L : PeriodPair) {u μ₀ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hu : u ≠ 0) (hmem : ((N : ℂ) * (u : ℂ)) ∈ L.lattice)
    (hperiod : ∀ ν' : ℝ, μ₀ < ν' →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν') < |((N : ℝ) * u) - (p : ℝ) / (q : ℝ)|) :
    let ω : ℝ := (N : ℝ) * u
    ω ≠ 0 ∧ (ω : ℂ) ∈ L.lattice ∧
    (∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) := by
  intro ω
  have hN_ne_nat : N ≠ 0 := by omega
  have hN_ne_R : (N : ℝ) ≠ 0 := by exact_mod_cast hN_ne_nat
  have hN_ne_Q : (N : ℚ) ≠ 0 := by exact_mod_cast hN_ne_nat
  have hω_ne : ω ≠ 0 := mul_ne_zero hN_ne_R hu
  have hω_mem : (ω : ℂ) ∈ L.lattice := by
    simpa [ω, Complex.ofReal_mul, Complex.ofReal_natCast] using hmem
  have hbound : ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
    apply ReductionToShortWeierstrass.diophantine_bound_of_rat_mul (c := (N : ℚ)) hN_ne_Q
    simpa using hperiod
  exact ⟨hω_ne, hω_mem, hbound⟩

/-! ## Section 3: Single-Fiber Polynomial Interpolation Degree Bound (Period Case) -/

/-- The line `L_line = {t • r | t ∈ ℂ} ⊂ ℂ^m` containing all period-case centres
    `c_λ = λ • (p₁/q₁, ..., pₘ/qₘ)`. -/
def periodLine {m : ℕ} (r : Fin m → ℂ) : Set (Fin m → ℂ) :=
  {x | ∃ t : ℂ, x = fun i => t * r i}

/-- Every period-case centre `c_λ = λ • r` lies on `periodLine r`. -/
lemma period_centre_mem_periodLine {m : ℕ} (r : Fin m → ℂ) (lam : ℂ) :
    (fun i => lam * r i) ∈ periodLine r :=
  ⟨lam, rfl⟩

/-- Exact hyperplane characterization of `periodLine r` when `r 0 ≠ 0`:
    `x ∈ periodLine r` iff `x j - (r j / r 0) * x 0 = 0` for all `j : Fin (m + 1)`. -/
theorem mem_periodLine_iff {m : ℕ} {r : Fin (m + 1) → ℂ} (hr0 : r 0 ≠ 0)
    (x : Fin (m + 1) → ℂ) :
    x ∈ periodLine r ↔ ∀ j : Fin (m + 1), x j - (r j / r 0) * x 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ j
    field_simp [hr0]
    ring
  · intro h
    refine ⟨x 0 / r 0, ?_⟩
    funext j
    have hj := h j
    have hxj : x j = (r j / r 0) * x 0 := sub_eq_zero.mp hj
    rw [hxj]
    ring

/-- If a set (curve) `Γ ⊆ ℂ^{m+1}` is not contained in `periodLine r` (with `r 0 ≠ 0`),
    then there exists a coordinate `j ≠ 0` such that the hyperplane `X_j - (r_j / r_0) X_0 = 0`
    contains `periodLine r` (hence all `K` centres) but does not contain `Γ`. -/
theorem curve_not_in_periodLine_exists_hyperplane {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hr0 : r 0 ≠ 0) {Γ : Set (Fin (m + 1) → ℂ)} (hnot : ¬ (Γ ⊆ periodLine r)) :
    ∃ j : Fin (m + 1), j ≠ 0 ∧
      (∀ x ∈ periodLine r, x j - (r j / r 0) * x 0 = 0) ∧
      (∃ x ∈ Γ, x j - (r j / r 0) * x 0 ≠ 0) := by
  rw [Set.not_subset] at hnot
  obtain ⟨x, hxΓ, hxnot⟩ := hnot
  rw [mem_periodLine_iff hr0] at hxnot
  push Not at hxnot
  obtain ⟨j, hj⟩ := hxnot
  have hj0 : j ≠ 0 := by
    intro h0
    subst h0
    apply hj
    field_simp [hr0]
    ring
  exact ⟨j, hj0, fun y hy => (mem_periodLine_iff hr0 y).mp hy j, x, hxΓ, hj⟩

/-- Restriction of a multivariate polynomial `P ∈ ℂ[X₀, ..., X_{m-1}]` to the line
    `t ↦ t • r` has univariate degree at most `P.totalDegree`. -/
lemma natDegree_restrict_periodLine_le {m : ℕ} (r : Fin m → ℂ)
    (P : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.aeval (fun i : Fin m => Polynomial.C (r i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le P.support _ (fun d hd => ?_)
  have h1 : (algebraMap ℂ (Polynomial ℂ) (P.coeff d) *
      ∏ i : Fin m, (Polynomial.C (r i) * Polynomial.X) ^ d i).natDegree ≤
      (∏ i : Fin m, (Polynomial.C (r i) * Polynomial.X) ^ d i).natDegree := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.algebraMap_eq]
  have h2 : (∏ i : Fin m, (Polynomial.C (r i) * Polynomial.X) ^ d i).natDegree ≤
      ∑ i : Fin m, ((Polynomial.C (r i) * Polynomial.X) ^ d i).natDegree :=
    Polynomial.natDegree_prod_le Finset.univ _
  have h3 : ∑ i : Fin m, ((Polynomial.C (r i) * Polynomial.X) ^ d i).natDegree ≤
      ∑ i : Fin m, d i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hlin : (Polynomial.C (r i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    simpa using Nat.mul_le_mul_left (d i) hlin
  have hsum_eq : ∑ i : Fin m, d i = d.sum (fun _ e => e) :=
    (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
  have h4 : ∑ i : Fin m, d i ≤ P.totalDegree := by
    rw [hsum_eq]
    exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hd
  exact h1.trans (h2.trans (h3.trans h4))

/-- Evaluation compatibility: evaluating the restricted univariate polynomial at `t` equals
    evaluating `P` at `t • r`. -/
lemma eval_restrict_periodLine {m : ℕ} (r : Fin m → ℂ)
    (P : MvPolynomial (Fin m) ℂ) (t : ℂ) :
    (MvPolynomial.aeval (fun i : Fin m => Polynomial.C (r i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i : Fin m => t * r i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, map_mul, MvPolynomial.eval_X]
    ring

/-- **Algebraic intersection bound (`mvPolynomial_roots_on_periodLine_le_totalDegree`):**
    If a polynomial `P ∈ ℂ[X₀, ..., X_{m-1}]` does not vanish identically on `periodLine r`,
    then `P` vanishes at most `P.totalDegree` points along `periodLine r`. -/
theorem mvPolynomial_roots_on_periodLine_le_totalDegree {m : ℕ} (r : Fin m → ℂ)
    (P : MvPolynomial (Fin m) ℂ)
    (hnot : ∃ t : ℂ, MvPolynomial.eval (fun i => t * r i) P ≠ 0)
    (S : Finset ℂ) (hS : ∀ t ∈ S, MvPolynomial.eval (fun i => t * r i) P = 0) :
    S.card ≤ P.totalDegree := by
  set f : Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin m => Polynomial.C (r i) * Polynomial.X) P
  have hf_ne : f ≠ 0 := by
    intro hf0
    obtain ⟨t, ht⟩ := hnot
    apply ht
    rw [← eval_restrict_periodLine r P t]
    change f.eval t = 0
    rw [hf0, Polynomial.eval_zero]
  have hsub : S.val ⊆ f.roots := by
    intro t ht
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def, eval_restrict_periodLine]
    exact hS t ht
  have hcard_le : S.card ≤ f.roots.card := by
    have hle : S.val ≤ f.roots := Multiset.le_iff_subset S.nodup |>.mpr hsub
    exact Multiset.card_le_card hle
  exact hcard_le.trans ((Polynomial.card_roots' f).trans (natDegree_restrict_periodLine_le r P))

/-- **Weighted degree of `L_line`:** for monotonically increasing positive weights
    `0 < w 0 ≤ w 1 ≤ ... ≤ w m`, the weighted degree `d_W(L_line) = max_i (1 / w i)`
    equals `1 / w 0`. -/
theorem periodLine_weighted_degree {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : Monotone w) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => 1 / w i) = 1 / w 0 := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact one_div_le_one_div_of_le (hw_pos 0) (hw_mono (Fin.zero_le i))
  · exact Finset.le_sup' (fun i : Fin (m + 1) => 1 / w i) (Finset.mem_univ 0)

/-- **Weighted multiplicity on `L_line`:** for monotonically increasing positive weights
    `0 < w 0 ≤ ... ≤ w m` and `v i = w i / θ` (`θ > 0`), the multiplicity parameter
    `h_P = min_i (1 / v i)` equals `θ / w (Fin.last m)`. -/
theorem periodLine_centre_weight {m : ℕ} {w : Fin (m + 1) → ℝ} {θ : ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_mono : Monotone w) (hθ : 0 < θ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (m + 1) => 1 / (w i / θ)) =
      θ / w (Fin.last m) := by
  apply le_antisymm
  · have hmem := Finset.inf'_le (fun i : Fin (m + 1) => 1 / (w i / θ))
      (Finset.mem_univ (Fin.last m))
    rwa [one_div_div] at hmem
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [one_div_div]
    exact div_le_div_of_nonneg_left hθ.le (hw_pos i) (hw_mono (Fin.le_last i))

/-- **Exact on-line inequality (`periodLine_curve_ineq`):**
    On `Γ = L_line`, `d_W(L_line) = 1 / w₁` while `∑_λ h_{P_λ} = K * θ / wₘ`.
    Whenever `wₘ > (1 + σ) * K * θ * w₁`, we immediately get
    `(1 + σ) * (K * θ / wₘ) < 1 / w₁`. -/
theorem periodLine_curve_ineq {w₁ wₘ θ σ K : ℝ}
    (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hsep : (1 + σ) * K * θ * w₁ < wₘ) :
    (1 + σ) * (K * θ / wₘ) < 1 / w₁ := by
  rw [show (1 + σ) * (K * θ / wₘ) = ((1 + σ) * K * θ) / wₘ by ring]
  rw [div_lt_div_iff₀ hwₘ hw₁]
  linarith

/-- **Single-fiber curve inequality dichotomy in the period/torsion case
    (`single_fiber_curve_bound_period`):**
    For any irreducible curve `Γ ⊂ {Q₀} × 𝔸^{m+1}` meeting the `K` period-case centres
    on `L_line = periodLine r`:
    - **Off-line branch (`Γ ⊄ L_line`):** picking a hyperplane `X_j - (r_j / r_0) X_0 = 0`
      not containing `Γ` gives `(w_j / θ) * H_sum ≤ w_j * d_W`, whence
      `CurveInequalityCore.step4_single_fiber_contradiction` yields `(1 + σ) * H_sum < d_W`.
    - **On-line branch (`Γ = L_line`):** `d_W ≥ 1 / w₁` and `H_sum ≤ K * θ / wₘ`, whence
      `periodLine_curve_ineq` with `wₘ > (1 + σ) * K * θ * w₁` yields `(1 + σ) * H_sum < d_W`.

    In BOTH branches, `(1 + σ) * H_sum < d_W` holds unconditionally. -/
theorem single_fiber_curve_bound_period {w₁ wₘ w_j d_W θ σ K H_sum : ℝ}
    (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ) (hw_j : 0 < w_j)
    (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hmargin : (1 + σ) * θ < 1)
    (hH : 0 < H_sum)
    (hsep_line : (1 + σ) * K * θ * w₁ < wₘ)
    (hdich : ((w_j / θ) * H_sum ≤ w_j * d_W) ∨
             (1 / w₁ ≤ d_W ∧ H_sum ≤ K * θ / wₘ)) :
    (1 + σ) * H_sum < d_W := by
  rcases hdich with h_off_line | ⟨hd_line, hH_line⟩
  · exact CurveInequalityCore.step4_single_fiber_contradiction hw_j hθ hmargin hH h_off_line
  · have h1 : (1 + σ) * H_sum ≤ (1 + σ) * (K * θ / wₘ) :=
      mul_le_mul_of_nonneg_left hH_line (by linarith)
    have h2 : (1 + σ) * (K * θ / wₘ) < 1 / w₁ :=
      periodLine_curve_ineq hw₁ hwₘ hsep_line
    linarith

end EllipticLog.PeriodInterpolationBridge
