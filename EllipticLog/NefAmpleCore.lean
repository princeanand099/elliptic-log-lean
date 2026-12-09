import EllipticLog.CechSerreVanishing
import EllipticLog.CechSurjectivityBridge
import EllipticLog.CurveInequalityCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Algebraic Hilbert-Polynomial, Euler-Characteristic & Nakai–Moishezon / Kleiman Core

This module formalizes the algebraic intersection-theory and cohomological core used for
Nakai–Moishezon / Kleiman ampleness and asymptotic global section growth on top of Mathlib:

1. **Numerical Polynomials & Finite Differences (`exists_numerical_poly_of_diff`):**
   Any `f : ℤ → ℤ` whose `(d + 1)`-th forward difference `Δ^{d+1} f` vanishes identically is
   represented by a polynomial `P : Polynomial ℚ` of degree `≤ d` with
   `P.coeff d = (Δ^d f 0 : ℚ) / d!` (and hence `P.natDegree = d` and
   `P.leadingCoeff = (Δ^d f 0 : ℚ) / d!` whenever `Δ^d f 0 ≠ 0`).
2. **Euler Characteristic Additivity on Short Exact Sequences (`eulerChar_ses_add`):**
   For any bounded cochain complex `0 → C^0 → C^1 → ... → C^N → 0` of finite-dimensional
   `K`-vector spaces and any short exact sequence `0 → A → B → C → 0` of such complexes,
   `χ(B) = χ(A) + χ(C)`, proved directly via `LinearMap.finrank_range_add_finrank_ker`,
   together with the Euler–Poincaré identity `χ(C) = ∑ (-1)^i dim H^i(C)` and the
   higher-vanishing specialization `χ(C) = dim H^0(C)`.
3. **Kleiman / Nakai–Moishezon Multilinear Positivity (`nef_plus_ample_top_intersection_pos`):**
   For any symmetric `d`-multilinear intersection form `I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ`,
   exact binomial expansion shows that if `D₁` is nef with respect to `D₂` and `D₂` has positive
   top self-intersection, then for all `α ≥ 0` and `β > 0`,
   `I(α • D₁ + β • D₂, ..., α • D₁ + β • D₂) ≥ β ^ d * I(D₂, ..., D₂) > 0`.
   Specializing via `CurveInequalityCore.nef_plus_ample_identity` to
   `A - E = α • (A - (1 + σ) • E) + β • (k₀ • A - E)` (`k₀ > 1`, `σ > 0`) establishes strict
   positivity of every top self-intersection `((A - E)^d · V) > 0`.
4. **Asymptotic Global Section Growth (`eventually_pos_of_leading_pos`):**
   Every `P : Polynomial ℚ` with `P.natDegree = d ≥ 1` and `0 < P.leadingCoeff` is strictly
   positive for all sufficiently large integers `n ≥ n₀`, yielding `h^0(X', n D) > 0` for large
   `n` whenever higher cohomology vanishes.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace EllipticLog.NefAmpleCore

universe u

/-! ### Section 1: Numerical Polynomials & Finite Differences -/

/-- The forward difference operator `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fwdDiff (f : ℤ → ℤ) : ℤ → ℤ := fun n => f (n + 1) - f n

/-- The `k`-th iterated forward difference `Δ^k f`. -/
def fwdDiffIter : ℕ → (ℤ → ℤ) → (ℤ → ℤ)
  | 0, f => f
  | k + 1, f => fwdDiff (fwdDiffIter k f)

lemma fwdDiffIter_zero (f : ℤ → ℤ) : fwdDiffIter 0 f = f := rfl

lemma fwdDiffIter_succ (k : ℕ) (f : ℤ → ℤ) :
    fwdDiffIter (k + 1) f = fwdDiff (fwdDiffIter k f) := rfl

lemma fwdDiffIter_succ' (k : ℕ) (f : ℤ → ℤ) :
    fwdDiffIter (k + 1) f = fwdDiffIter k (fwdDiff f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fwdDiffIter_succ, ih, fwdDiffIter_succ]

/-- Binomial polynomials `C(X, k) = X(X-1)...(X-k+1) / k! ∈ ℚ[X]`. -/
def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => binomPoly k * (X - C (k : ℚ)) * C ((k + 1 : ℚ)⁻¹)

lemma binomPoly_zero : binomPoly 0 = 1 := rfl

lemma binomPoly_succ (k : ℕ) :
    binomPoly (k + 1) = binomPoly k * (X - C (k : ℚ)) * C ((k + 1 : ℚ)⁻¹) := rfl

lemma binomPoly_natDegree_and_coeff (k : ℕ) :
    (binomPoly k).natDegree = k ∧ (binomPoly k).coeff k = ((k.factorial : ℚ)⁻¹) := by
  induction k with
  | zero =>
    simp [binomPoly]
  | succ k ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    have hbk_ne : binomPoly k ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hcoeff
      have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact inv_ne_zero hfac hcoeff.symm
    have hlin_ne : (X - C (k : ℚ) : Polynomial ℚ) ≠ 0 := X_sub_C_ne_zero (k : ℚ)
    have hinv_ne : ((k + 1 : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    have hC_ne : (C ((k + 1 : ℚ)⁻¹) : Polynomial ℚ) ≠ 0 := C_ne_zero.mpr hinv_ne
    have hmul_ne : binomPoly k * (X - C (k : ℚ)) ≠ 0 := mul_ne_zero hbk_ne hlin_ne
    have hdeg1 : (binomPoly k * (X - C (k : ℚ))).natDegree = k + 1 := by
      rw [natDegree_mul hbk_ne hlin_ne, hdeg, natDegree_X_sub_C]
    have hdeg2 : (binomPoly (k + 1)).natDegree = k + 1 := by
      rw [binomPoly_succ, natDegree_mul hmul_ne hC_ne, hdeg1, natDegree_C, add_zero]
    refine ⟨hdeg2, ?_⟩
    have hlc : (binomPoly (k + 1)).leadingCoeff = ((k + 1).factorial : ℚ)⁻¹ := by
      rw [binomPoly_succ, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_sub_C,
        leadingCoeff_C, mul_one]
      have hlc_k : (binomPoly k).leadingCoeff = (k.factorial : ℚ)⁻¹ := by
        rw [leadingCoeff, hdeg, hcoeff]
      rw [hlc_k, Nat.factorial_succ]
      push_cast
      rw [mul_inv, mul_comm]
    simpa [leadingCoeff, hdeg2] using hlc

lemma binomPoly_natDegree (k : ℕ) : (binomPoly k).natDegree = k :=
  (binomPoly_natDegree_and_coeff k).1

lemma binomPoly_coeff_self (k : ℕ) : (binomPoly k).coeff k = ((k.factorial : ℚ)⁻¹) :=
  (binomPoly_natDegree_and_coeff k).2

lemma binomPoly_eval_add_one (k : ℕ) (x : ℚ) :
    (binomPoly (k + 1)).eval (x + 1) - (binomPoly (k + 1)).eval x = (binomPoly k).eval x := by
  induction k with
  | zero =>
    simp [binomPoly]
  | succ k ih =>
    have h1 : (binomPoly (k + 1)).eval (x + 1) =
        (binomPoly (k + 1)).eval x + (binomPoly k).eval x := by
      linarith
    have h2 : (binomPoly k).eval x * (x - (k : ℚ)) =
        ((k : ℚ) + 1) * (binomPoly (k + 1)).eval x := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [binomPoly_succ k]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      field_simp [hk1]
    have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    rw [binomPoly_succ (k + 1)]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [h1]
    push_cast
    have hcalc :
        (((binomPoly (k + 1)).eval x + (binomPoly k).eval x) * (x + 1 - ((k : ℚ) + 1)) *
            ((k : ℚ) + 1 + 1)⁻¹ -
          (binomPoly (k + 1)).eval x * (x - ((k : ℚ) + 1)) * ((k : ℚ) + 1 + 1)⁻¹) =
        ((binomPoly (k + 1)).eval x + (binomPoly k).eval x * (x - (k : ℚ))) *
            ((k : ℚ) + 2)⁻¹ := by
      ring
    rw [hcalc, h2]
    field_simp [hk2]
    ring

/-- Every polynomial `Q : Polynomial ℚ` of degree `≤ d` admits an anti-difference polynomial `P`
of degree `≤ d + 1` with `P(x + 1) - P(x) = Q(x)` and `P.coeff (d + 1) = Q.coeff d / (d + 1)`. -/
lemma exists_antidiff_poly (d : ℕ) (Q : Polynomial ℚ) (hdeg : Q.natDegree ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d + 1 ∧
      P.coeff (d + 1) = Q.coeff d / (d + 1 : ℚ) ∧
      (∀ x : ℚ, P.eval (x + 1) - P.eval x = Q.eval x) := by
  induction d generalizing Q with
  | zero =>
    have hQ : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hdeg
    refine ⟨C (Q.coeff 0) * binomPoly 1, ?_, ?_, ?_⟩
    · calc
        (C (Q.coeff 0) * binomPoly 1).natDegree
            ≤ (C (Q.coeff 0)).natDegree + (binomPoly 1).natDegree := natDegree_mul_le
        _ = 0 + 1 := by rw [natDegree_C, binomPoly_natDegree]
        _ = 1 := by omega
    · rw [coeff_C_mul, binomPoly_coeff_self 1]
      simp
    · intro x
      rw [hQ]
      simp only [eval_mul, eval_C]
      rw [← mul_sub, binomPoly_eval_add_one 0 x, binomPoly_zero, eval_one, mul_one, coeff_C_zero]
  | succ d ih =>
    let c : ℚ := Q.coeff (d + 1) * ((d + 1).factorial : ℚ)
    let Q' : Polynomial ℚ := Q - C c * binomPoly (d + 1)
    have hQ'_coeff_gt : ∀ m > d, Q'.coeff m = 0 := by
      intro m hm
      by_cases hmd : m = d + 1
      · subst hmd
        simp only [Q', coeff_sub, coeff_C_mul, binomPoly_coeff_self (d + 1), c]
        have hfac : ((d + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
        field_simp [hfac]
        ring
      · have hgt : d + 1 < m := by omega
        have h1 : Q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)
        have h2 : (binomPoly (d + 1)).coeff m = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hgt)
        simp [Q', h1, h2]
    have hQ'_deg : Q'.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr hQ'_coeff_gt
    rcases ih Q' hQ'_deg with ⟨P', hP'_deg, _, hP'_diff⟩
    refine ⟨P' + C c * binomPoly (d + 2), ?_, ?_, ?_⟩
    · have hcb : (C c * binomPoly (d + 2)).natDegree ≤ d + 2 := by
        calc
          (C c * binomPoly (d + 2)).natDegree
              ≤ (C c).natDegree + (binomPoly (d + 2)).natDegree := natDegree_mul_le
          _ = 0 + (d + 2) := by rw [natDegree_C, binomPoly_natDegree]
          _ = d + 2 := zero_add _
      exact le_trans (natDegree_add_le _ _) (max_le (le_trans hP'_deg (Nat.le_succ (d + 1))) hcb)
    · have hP'_zero : P'.coeff (d + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP'_deg (Nat.lt_succ_self (d + 1)))
      rw [coeff_add, hP'_zero, zero_add, coeff_C_mul, binomPoly_coeff_self (d + 2)]
      simp only [c, Nat.factorial_succ]
      have hfac : ((d + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
      have hd2 : (d + 2 : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [hfac, hd2]
    · intro x
      simp only [eval_add, eval_mul, eval_C]
      have hlin :
          (P'.eval (x + 1) + c * (binomPoly (d + 2)).eval (x + 1)) -
            (P'.eval x + c * (binomPoly (d + 2)).eval x) =
          (P'.eval (x + 1) - P'.eval x) +
            c * ((binomPoly (d + 2)).eval (x + 1) - (binomPoly (d + 2)).eval x) := by
        ring
      rw [hlin, hP'_diff x, binomPoly_eval_add_one (d + 1) x]
      simp only [Q', eval_sub, eval_mul, eval_C]
      ring

/-- A function `g : ℤ → ℚ` with vanishing forward difference everywhere is constant. -/
lemma eq_const_of_diff_zero (g : ℤ → ℚ) (h : ∀ n : ℤ, g (n + 1) - g n = 0) :
    ∀ n : ℤ, g n = g 0 := by
  have hstep : ∀ n : ℤ, g (n + 1) = g n := fun n => sub_eq_zero.mp (h n)
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [show ((k : ℤ) + 1) = (k : ℤ) + 1 from rfl, hstep, ih]
  | pred k ih =>
    have h1 := hstep (-(k : ℤ) - 1)
    have h2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [h2] at h1
    rw [← h1, ih]

/-- **Required Theorem 1 (Numerical Polynomials & Finite Differences):**
Any function `f : ℤ → ℤ` whose `(d + 1)`-th forward difference `Δ^{d+1} f` vanishes identically
is represented by a polynomial `P : Polynomial ℚ` of degree `≤ d` with degree-`d` coefficient
`(Δ^d f 0 : ℚ) / d!`. -/
theorem exists_numerical_poly_of_diff (d : ℕ) (f : ℤ → ℤ)
    (hvanish : ∀ n : ℤ, fwdDiffIter (d + 1) f n = 0) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      P.coeff d = (fwdDiffIter d f 0 : ℚ) / (d.factorial : ℚ) ∧
      (∀ n : ℤ, (f n : ℚ) = P.eval (n : ℚ)) := by
  induction d generalizing f with
  | zero =>
    have hconst : ∀ n : ℤ, (f n : ℚ) = (f 0 : ℚ) := by
      apply eq_const_of_diff_zero (fun n => (f n : ℚ))
      intro n
      have h0 : f (n + 1) - f n = 0 := hvanish n
      exact_mod_cast h0
    refine ⟨C (f 0 : ℚ), by simp, by simp [fwdDiffIter], ?_⟩
    intro n
    simpa [eval_C] using hconst n
  | succ d ih =>
    have hvanish' : ∀ n : ℤ, fwdDiffIter (d + 1) (fwdDiff f) n = 0 := by
      intro n
      rw [← fwdDiffIter_succ']
      exact hvanish n
    rcases ih (fwdDiff f) hvanish' with ⟨Q, hQ_deg, hQ_coeff, hQ_eval⟩
    rcases exists_antidiff_poly d Q hQ_deg with ⟨P₀, hP₀_deg, hP₀_coeff, hP₀_diff⟩
    let c₀ : ℚ := (f 0 : ℚ) - P₀.eval 0
    let P : Polynomial ℚ := P₀ + C c₀
    refine ⟨P, ?_, ?_, ?_⟩
    · exact le_trans (natDegree_add_le _ _) (max_le hP₀_deg (by simp))
    · have hC0 : (C c₀ : Polynomial ℚ).coeff (d + 1) = 0 :=
        coeff_C_of_ne_zero (Nat.succ_ne_zero d)
      rw [show P = P₀ + C c₀ from rfl, coeff_add, hC0, add_zero, hP₀_coeff, hQ_coeff]
      rw [← fwdDiffIter_succ' d f, Nat.factorial_succ]
      have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hd1 : ((d : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hfac, hd1]
    · have hdiff_zero : ∀ n : ℤ, ((f (n + 1) : ℚ) - P.eval ((n + 1 : ℤ) : ℚ)) -
          ((f n : ℚ) - P.eval (n : ℚ)) = 0 := by
        intro n
        have hP_step : P.eval ((n + 1 : ℤ) : ℚ) - P.eval (n : ℚ) = Q.eval (n : ℚ) := by
          simp only [P, eval_add, eval_C, Int.cast_add, Int.cast_one]
          linarith [hP₀_diff (n : ℚ)]
        have hf_step : (f (n + 1) : ℚ) - (f n : ℚ) = Q.eval (n : ℚ) := by
          have := hQ_eval n
          simp only [fwdDiff, Int.cast_sub] at this
          exact this
        linarith
      have heq0 : ∀ n : ℤ, (f n : ℚ) - P.eval (n : ℚ) = (f 0 : ℚ) - P.eval 0 :=
        eq_const_of_diff_zero (fun n => (f n : ℚ) - P.eval (n : ℚ)) hdiff_zero
      intro n
      have h0 : (f 0 : ℚ) - P.eval 0 = 0 := by
        simp only [P, eval_add, eval_C, c₀]
        ring
      have hn := heq0 n
      linarith

/-- When `Δ^d f 0 ≠ 0`, the numerical polynomial `P` from `exists_numerical_poly_of_diff` has
exact degree `d` and leading coefficient `(Δ^d f 0 : ℚ) / d!`. -/
theorem exists_numerical_poly_of_diff_leadingCoeff (d : ℕ) (f : ℤ → ℤ)
    (hvanish : ∀ n : ℤ, fwdDiffIter (d + 1) f n = 0)
    (hne : fwdDiffIter d f 0 ≠ 0) :
    ∃ P : Polynomial ℚ, P.natDegree = d ∧
      P.leadingCoeff = (fwdDiffIter d f 0 : ℚ) / (d.factorial : ℚ) ∧
      (∀ n : ℤ, (f n : ℚ) = P.eval (n : ℚ)) := by
  rcases exists_numerical_poly_of_diff d f hvanish with ⟨P, hdeg, hcoeff, heval⟩
  have hcoeff_ne : P.coeff d ≠ 0 := by
    rw [hcoeff]
    apply div_ne_zero
    · exact Int.cast_ne_zero.mpr hne
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hdeg_ge : d ≤ P.natDegree := le_natDegree_of_ne_zero hcoeff_ne
  have hdeg_eq : P.natDegree = d := le_antisymm hdeg hdeg_ge
  refine ⟨P, hdeg_eq, ?_, heval⟩
  rw [leadingCoeff, hdeg_eq, hcoeff]

/-! ### Section 2: Euler Characteristic Additivity on Short Exact Sequences -/

/-- A bounded cochain complex `0 → C^0 → C^1 → ... → C^N → 0` of finite-dimensional
`K`-vector spaces. -/
structure BoundedFDComplex (K : Type u) [Field K] (N : ℕ) where
  obj : Fin (N + 1) → Type u
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [moduleK : ∀ i, Module K (obj i)]
  [finiteDim : ∀ i, Module.Finite K (obj i)]
  diff : ∀ i : Fin N, obj i.castSucc →ₗ[K] obj i.succ
  diff_comp : ∀ (i : ℕ) (hi : i + 1 < N),
    (diff ⟨i + 1, hi⟩).comp (diff ⟨i, Nat.lt_of_succ_lt hi⟩) = 0

attribute [instance] BoundedFDComplex.addCommGroup BoundedFDComplex.moduleK
  BoundedFDComplex.finiteDim

/-- A short exact sequence `0 → A --f--> B --g--> C → 0` of bounded finite-dimensional
`K`-vector space complexes. -/
structure BoundedFDComplexSES {K : Type u} [Field K] {N : ℕ}
    (A B C : BoundedFDComplex K N) where
  f : ∀ i : Fin (N + 1), A.obj i →ₗ[K] B.obj i
  g : ∀ i : Fin (N + 1), B.obj i →ₗ[K] C.obj i
  f_inj : ∀ i, Function.Injective (f i)
  g_surj : ∀ i, Function.Surjective (g i)
  exact : ∀ i, LinearMap.range (f i) = LinearMap.ker (g i)
  comm_f : ∀ i : Fin N, (B.diff i).comp (f i.castSucc) = (f i.succ).comp (A.diff i)
  comm_g : ∀ i : Fin N, (C.diff i).comp (g i.castSucc) = (g i.succ).comp (B.diff i)

/-- The Euler characteristic `χ(C) = ∑_{i=0}^N (-1)^i dim_K(C^i)` of a bounded finite-dimensional
cochain complex. -/
def eulerChar {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) : ℤ :=
  ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (C.obj i) : ℤ)

/-- Rank-nullity additivity for a single short exact sequence `0 → U --f--> V --g--> W → 0`
of finite-dimensional `K`-vector spaces, proved directly via
`LinearMap.finrank_range_add_finrank_ker`. -/
lemma finrank_ses_add {K : Type u} [Field K] {U V W : Type u}
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    Module.finrank K V = Module.finrank K U + Module.finrank K W := by
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  have hrange_g : Module.finrank K (LinearMap.range g) = Module.finrank K W := by
    rw [LinearMap.range_eq_top.mpr hg, finrank_top]
  have hker_g : Module.finrank K (LinearMap.ker g) = Module.finrank K U := by
    rw [← hexact]
    exact (LinearEquiv.ofInjective f hf).symm.finrank_eq
  omega

/-- **Required Theorem 2 (Euler Characteristic Additivity on Short Exact Sequences):**
For any short exact sequence `0 → A → B → C → 0` of bounded finite-dimensional `K`-vector space
complexes, `χ(B) = χ(A) + χ(C)`. -/
theorem eulerChar_ses_add {K : Type u} [Field K] {N : ℕ}
    {A B C : BoundedFDComplex K N} (ses : BoundedFDComplexSES A B C) :
    eulerChar B = eulerChar A + eulerChar C := by
  unfold eulerChar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdim := finrank_ses_add (ses.f i) (ses.g i) (ses.f_inj i) (ses.g_surj i) (ses.exact i)
  have hdimZ : (Module.finrank K (B.obj i) : ℤ) =
      (Module.finrank K (A.obj i) : ℤ) + (Module.finrank K (C.obj i) : ℤ) := by
    exact_mod_cast hdim
  rw [hdimZ, mul_add]

/-- Cocycles `Z^i(C) ≤ C^i`: `ker(d^i)` for `i = j.castSucc` and `⊤` for `i = Fin.last N`. -/
def cocycles {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) :
    ∀ i : Fin (N + 1), Submodule K (C.obj i) :=
  Fin.lastCases ⊤ (fun j => LinearMap.ker (C.diff j))

/-- Coboundaries `B^i(C) ≤ C^i`: `⊥` for `i = 0` and `range(d^j)` for `i = j.succ`. -/
def coboundaries {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) :
    ∀ i : Fin (N + 1), Submodule K (C.obj i) :=
  Fin.cases ⊥ (fun j => LinearMap.range (C.diff j))

lemma cocycles_last {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) :
    cocycles C (Fin.last N) = ⊤ :=
  Fin.lastCases_last

lemma cocycles_castSucc {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) (j : Fin N) :
    cocycles C j.castSucc = LinearMap.ker (C.diff j) :=
  Fin.lastCases_castSucc j

lemma coboundaries_zero {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) :
    coboundaries C 0 = ⊥ := rfl

lemma coboundaries_succ {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) (j : Fin N) :
    coboundaries C j.succ = LinearMap.range (C.diff j) := rfl

lemma coboundaries_le_cocycles {K : Type u} [Field K] {N : ℕ}
    (C : BoundedFDComplex K N) (i : Fin (N + 1)) :
    coboundaries C i ≤ cocycles C i := by
  refine Fin.cases ?_ ?_ i
  · rw [coboundaries_zero]
    exact bot_le
  · rintro ⟨jval, hj⟩
    rw [coboundaries_succ]
    by_cases hlt : jval + 1 < N
    · change LinearMap.range (C.diff ⟨jval, hj⟩) ≤ cocycles C (⟨jval + 1, hlt⟩ : Fin N).castSucc
      rw [cocycles_castSucc]
      rintro _ ⟨x, rfl⟩
      have hcomp := LinearMap.ext_iff.mp (C.diff_comp jval hlt) x
      simpa [LinearMap.comp_apply] using hcomp
    · have hlast : (⟨jval, hj⟩ : Fin N).succ = Fin.last N := by
        ext; simp [Fin.last]; omega
      have htop_of_eq : ∀ (a b : Fin (N + 1)), a = b → cocycles C b = ⊤ → cocycles C a = ⊤ := by
        rintro a _ rfl h; exact h
      rw [htop_of_eq _ (Fin.last N) hlast (cocycles_last C)]
      exact le_top

/-- The `i`-th cohomology space `H^i(C) = Z^i(C) / B^i(C)`. -/
def cohom {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N)
    (i : Fin (N + 1)) : Type u :=
  (cocycles C i) ⧸ ((coboundaries C i).comap (cocycles C i).subtype)

instance {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) (i : Fin (N + 1)) :
    AddCommGroup (cohom C i) :=
  Submodule.Quotient.addCommGroup _

instance {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) (i : Fin (N + 1)) :
    Module K (cohom C i) :=
  Submodule.Quotient.module _

instance {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) (i : Fin (N + 1)) :
    Module.Finite K (cohom C i) :=
  Module.Finite.quotient K _

lemma finrank_cohom_add_coboundaries {K : Type u} [Field K] {N : ℕ}
    (C : BoundedFDComplex K N) (i : Fin (N + 1)) :
    Module.finrank K (cohom C i) + Module.finrank K (coboundaries C i) =
      Module.finrank K (cocycles C i) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((coboundaries C i).comap (cocycles C i).subtype)
  have h2 : Module.finrank K ((coboundaries C i).comap (cocycles C i).subtype) =
      Module.finrank K (coboundaries C i) := by
    have hle := coboundaries_le_cocycles C i
    let e : ((coboundaries C i).comap (cocycles C i).subtype) ≃ₗ[K] (coboundaries C i) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← h2]
  exact h1

/-- **Euler–Poincaré Formula:**
`χ(C) = ∑_{i=0}^N (-1)^i dim_K H^i(C)` for any bounded finite-dimensional cochain complex `C`. -/
theorem eulerChar_eq_cohom_sum {K : Type u} [Field K] {N : ℕ} (C : BoundedFDComplex K N) :
    eulerChar C = ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (cohom C i) : ℤ) := by
  have hsum_cohom :
      ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (cohom C i) : ℤ) =
      (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (cocycles C i) : ℤ)) -
      (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (coboundaries C i) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := finrank_cohom_add_coboundaries C i
    have hZ : (Module.finrank K (cohom C i) : ℤ) + (Module.finrank K (coboundaries C i) : ℤ) =
        (Module.finrank K (cocycles C i) : ℤ) := by exact_mod_cast h
    have hsub : (Module.finrank K (cohom C i) : ℤ) =
        (Module.finrank K (cocycles C i) : ℤ) - (Module.finrank K (coboundaries C i) : ℤ) := by
      linarith
    rw [hsub, mul_sub]
  have hsum_Z :
      ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (cocycles C i) : ℤ) =
      eulerChar C -
      ∑ j : Fin N, (-1 : ℤ) ^ (j : ℕ) * (Module.finrank K (coboundaries C j.succ) : ℤ) := by
    unfold eulerChar
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [cocycles_last, finrank_top]
    have hdiff :
        ∑ j : Fin N, (-1 : ℤ) ^ (j.castSucc : ℕ) * (Module.finrank K (cocycles C j.castSucc) : ℤ) =
        (∑ j : Fin N, (-1 : ℤ) ^ (j.castSucc : ℕ) * (Module.finrank K (C.obj j.castSucc) : ℤ)) -
        (∑ j : Fin N, (-1 : ℤ) ^ (j : ℕ) * (Module.finrank K (coboundaries C j.succ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cocycles_castSucc, coboundaries_succ]
      have hrk : (Module.finrank K (LinearMap.range (C.diff j)) : ℤ) +
          (Module.finrank K (LinearMap.ker (C.diff j)) : ℤ) =
          (Module.finrank K (C.obj j.castSucc) : ℤ) := by
        exact_mod_cast LinearMap.finrank_range_add_finrank_ker (C.diff j)
      have hker : (Module.finrank K (LinearMap.ker (C.diff j)) : ℤ) =
          (Module.finrank K (C.obj j.castSucc) : ℤ) -
            (Module.finrank K (LinearMap.range (C.diff j)) : ℤ) := by
        linarith
      simp only [Fin.val_castSucc]
      rw [hker, mul_sub]
    rw [hdiff]
    ring
  have hsum_B :
      ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (coboundaries C i) : ℤ) =
      -(∑ j : Fin N, (-1 : ℤ) ^ (j : ℕ) * (Module.finrank K (coboundaries C j.succ) : ℤ)) := by
    rw [Fin.sum_univ_succ, coboundaries_zero, finrank_bot, Nat.cast_zero, mul_zero, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, pow_succ]
    ring
  linarith

/-- If all higher cohomology groups `H^i(C)` (`i ≥ 1`) vanish, then `χ(C) = dim_K H^0(C)`. -/
theorem eulerChar_eq_h0_of_higher_vanishing {K : Type u} [Field K] {N : ℕ}
    (C : BoundedFDComplex K N)
    (hvanish : ∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → Subsingleton (cohom C i)) :
    eulerChar C = (Module.finrank K (cohom C 0) : ℤ) := by
  rw [eulerChar_eq_cohom_sum, Fin.sum_univ_succ]
  have htail : ∑ i : Fin N, (-1 : ℤ) ^ (i.succ : ℕ) * (Module.finrank K (cohom C i.succ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have : Subsingleton (cohom C i.succ) := hvanish i.succ (Nat.succ_le_succ (Nat.zero_le _))
    simp [Module.finrank_zero_of_subsingleton]
  rw [htail]
  simp

/-! ### Section 3: Kleiman / Nakai–Moishezon Multilinear Positivity -/

/-- A `d`-multilinear form `I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ` is symmetric if it is
invariant under all permutations of `Fin d`. -/
def IsSymmMultilinear {Div : Type*} [AddCommGroup Div] [Module ℝ Div] {d : ℕ}
    (I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → Div), I (v ∘ σ) = I v

/-- Constant tuple `(D, ..., D) : Fin d → Div`. -/
def constArg (d : ℕ) {Div : Type*} (D : Div) : Fin d → Div := fun _ => D

/-- Mixed tuple `(D₁, ..., D₁, D₂, ..., D₂) : Fin d → Div` with `r` copies of `D₁` followed by
`d - r` copies of `D₂`. -/
def mixedArg (d r : ℕ) {Div : Type*} (D₁ D₂ : Div) : Fin d → Div :=
  fun i => if i.val < r then D₁ else D₂

lemma mixedArg_zero (d : ℕ) {Div : Type*} (D₁ D₂ : Div) :
    mixedArg d 0 D₁ D₂ = constArg d D₂ := by
  ext i
  simp [mixedArg, constArg]

/-- Any two subsets of `Fin d` of the same cardinality are related by a permutation of `Fin d`,
so a symmetric multilinear form evaluates identically on indicator tuples of equal weight. -/
lemma symm_multilinear_indicator_eq {Div : Type*} [AddCommGroup Div] [Module ℝ Div] {d : ℕ}
    (I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I)
    (D₁ D₂ : Div) (p : Fin d → Bool) :
    I (fun i => if p i then D₁ else D₂) =
      I (mixedArg d (Finset.univ.filter (fun i : Fin d => p i = true)).card D₁ D₂) := by
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => p i = true)
  let T : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < S.card)
  have hS_le : S.card ≤ d := by
    calc S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ S
      _ = d := Fintype.card_fin d
  have hT_card : T.card = S.card := by
    have hbij : T.card = (Finset.range S.card).card := by
      refine Finset.card_bij (fun (i : Fin d) _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkd : k < d := lt_of_lt_of_le (Finset.mem_range.mp hk) hS_le
        refine ⟨⟨k, hkd⟩, ?_, rfl⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_range.mp hk
    rw [hbij, Finset.card_range]
  have hcompl_card : (Tᶜ : Finset (Fin d)).card = (Sᶜ : Finset (Fin d)).card := by
    rw [Finset.card_compl, Finset.card_compl, hT_card]
  have e1 : {x : Fin d // x ∈ T} ≃ {x : Fin d // x ∈ S} :=
    Fintype.equivOfCardEq (by simp [hT_card])
  have e2 : {x : Fin d // x ∉ T} ≃ {x : Fin d // x ∉ S} :=
    Fintype.equivOfCardEq (by
      have hc1 : Fintype.card {x : Fin d // x ∉ T} = (Tᶜ : Finset (Fin d)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp
      have hc2 : Fintype.card {x : Fin d // x ∉ S} = (Sᶜ : Finset (Fin d)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp
      rw [hc1, hc2, hcompl_card])
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  have hσ_mem : ∀ i : Fin d, σ i ∈ S ↔ i ∈ T := by
    intro i
    by_cases hi : i ∈ T
    · have h1 : σ i = (e1 ⟨i, hi⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [h1]
      exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).2⟩
    · have h1 : σ i = (e2 ⟨i, hi⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [h1]
      exact ⟨fun hmem => absurd hmem (e2 ⟨i, hi⟩).2, fun hmem => absurd hmem hi⟩
  have hcomp : (fun i : Fin d => if p i then D₁ else D₂) ∘ σ = mixedArg d S.card D₁ D₂ := by
    ext i
    simp only [Function.comp_apply, mixedArg]
    have hiff : p (σ i) = true ↔ i.val < S.card := by
      have h1 : p (σ i) = true ↔ σ i ∈ S := by simp [S]
      have h2 : i ∈ T ↔ i.val < S.card := by simp [T]
      exact h1.trans ((hσ_mem i).trans h2)
    by_cases h : i.val < S.card
    · simp [h, hiff.mpr h]
    · have hf : p (σ i) = false := Bool.eq_false_iff.mpr (mt hiff.mp h)
      simp [h, hf]
  rw [← hI σ (fun i => if p i then D₁ else D₂), hcomp]

/-- Exact binomial expansion of a symmetric `d`-multilinear form evaluated on
`(α • D₁ + β • D₂, ..., α • D₁ + β • D₂)`. -/
theorem symm_multilinear_binomial_expansion {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {d : ℕ} (I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I)
    (D₁ D₂ : Div) (α β : ℝ) :
    I (constArg d (α • D₁ + β • D₂)) =
      ∑ r ∈ Finset.range (d + 1),
        (Nat.choose d r : ℝ) * α ^ r * β ^ (d - r) * I (mixedArg d r D₁ D₂) := by
  have hsum_vec : constArg d (α • D₁ + β • D₂) =
      fun i : Fin d => ∑ b ∈ (Finset.univ : Finset Bool), if b then α • D₁ else β • D₂ := by
    ext i
    simp [constArg]
  rw [hsum_vec, MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext p; simp
  rw [hpi]
  have hterm : ∀ p : Fin d → Bool,
      I (fun i => if p i then α • D₁ else β • D₂) =
        α ^ (Finset.univ.filter (fun i : Fin d => p i = true)).card *
        β ^ (d - (Finset.univ.filter (fun i : Fin d => p i = true)).card) *
        I (mixedArg d (Finset.univ.filter (fun i : Fin d => p i = true)).card D₁ D₂) := by
    intro p
    have hsmul : (fun i : Fin d => if p i then α • D₁ else β • D₂) =
        fun i : Fin d => (if p i then α else β) • (if p i then D₁ else D₂) := by
      ext i; cases p i <;> rfl
    rw [hsmul, MultilinearMap.map_smul_univ, symm_multilinear_indicator_eq I hI D₁ D₂ p]
    congr 1
    let S := Finset.univ.filter (fun i : Fin d => p i = true)
    have hprod : ∏ i : Fin d, (if p i then α else β) =
        (∏ i ∈ S, α) * (∏ i ∈ Sᶜ, β) := by
      rw [← Finset.prod_mul_prod_compl S (fun i => if p i then α else β)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hf : p i = false := Bool.eq_false_iff.mpr hi
        simp [hf]
    rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin d → Bool =>
      (Finset.univ.filter (fun i : Fin d => p i = true)).card)
      (t := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hcongr :
        ∑ p ∈ Finset.univ.filter (fun p : Fin d → Bool =>
            (Finset.univ.filter (fun i : Fin d => p i = true)).card = r),
          α ^ (Finset.univ.filter (fun i : Fin d => p i = true)).card *
          β ^ (d - (Finset.univ.filter (fun i : Fin d => p i = true)).card) *
          I (mixedArg d (Finset.univ.filter (fun i : Fin d => p i = true)).card D₁ D₂) =
        ∑ _p ∈ Finset.univ.filter (fun p : Fin d → Bool =>
            (Finset.univ.filter (fun i : Fin d => p i = true)).card = r),
          (α ^ r * β ^ (d - r) * I (mixedArg d r D₁ D₂)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun p : Fin d → Bool =>
          (Finset.univ.filter (fun i : Fin d => p i = true)).card = r)).card = Nat.choose d r := by
      have hbij :
          (Finset.univ.filter (fun p : Fin d → Bool =>
            (Finset.univ.filter (fun i : Fin d => p i = true)).card = r)).card =
          (Finset.powersetCard r (Finset.univ : Finset (Fin d))).card := by
        refine Finset.card_bij (fun (p : Fin d → Bool) _ =>
            Finset.univ.filter (fun i : Fin d => p i = true)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩
        · intro p₁ _ p₂ _ h
          funext i
          have hmem : i ∈ Finset.univ.filter (fun j : Fin d => p₁ j = true) ↔
              i ∈ Finset.univ.filter (fun j : Fin d => p₂ j = true) := by rw [h]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases h1 : p₁ i <;> cases h2 : p₂ i <;> simp_all
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
          refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfilt : Finset.univ.filter (fun i : Fin d => decide (i ∈ S) = true) = S := by
              ext i; simp
            rw [hfilt, hScard]
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    ring
  · intro p _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (Finset.univ.filter (fun i : Fin d => p i = true)).card
        ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := Fintype.card_fin d

/-- **Required Theorem 3a (Kleiman / Nakai–Moishezon Multilinear Positivity):**
If `I` is a symmetric `d`-multilinear intersection form, `D₁` is nef with respect to `D₂`
(every mixed intersection `I(D₁, ..., D₁, D₂, ..., D₂) ≥ 0`), and `I(D₂, ..., D₂) > 0`, then for
all `α ≥ 0` and `β > 0`,
`I(α • D₁ + β • D₂, ..., α • D₁ + β • D₂) ≥ β ^ d * I(D₂, ..., D₂) > 0`. -/
theorem nef_plus_ample_top_intersection_pos {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {d : ℕ} (I : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I)
    {D₁ D₂ : Div}
    (hnef : ∀ r ≤ d, 0 ≤ I (mixedArg d r D₁ D₂))
    (hpos : 0 < I (constArg d D₂))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    β ^ d * I (constArg d D₂) ≤ I (constArg d (α • D₁ + β • D₂)) ∧
      0 < I (constArg d (α • D₁ + β • D₂)) := by
  have hexp := symm_multilinear_binomial_expansion I hI D₁ D₂ α β
  have hge : β ^ d * I (constArg d D₂) ≤ I (constArg d (α • D₁ + β • D₂)) := by
    rw [hexp]
    have h0_mem : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have h0_term :
        (Nat.choose d 0 : ℝ) * α ^ 0 * β ^ (d - 0) * I (mixedArg d 0 D₁ D₂) =
          β ^ d * I (constArg d D₂) := by
      simp [mixedArg_zero]
    rw [← h0_term]
    refine Finset.single_le_sum (f := fun r => (Nat.choose d r : ℝ) * α ^ r * β ^ (d - r) * I (mixedArg d r D₁ D₂)) (fun r hr => ?_) h0_mem
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : 0 ≤ (Nat.choose d r : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ α ^ r := pow_nonneg hα r
    have h3 : 0 ≤ β ^ (d - r) := pow_nonneg hβ.le (d - r)
    have h4 : 0 ≤ I (mixedArg d r D₁ D₂) := hnef r hrd
    positivity
  have hstrict : 0 < β ^ d * I (constArg d D₂) := mul_pos (pow_pos hβ d) hpos
  exact ⟨hge, lt_of_lt_of_le hstrict hge⟩

/-- Vector-space lifting of `CurveInequalityCore.nef_plus_ample_identity`:
for `k₀ > 1`, `σ > 0`, and any divisor classes `A, E` in a real vector space `Div`,
`A - E = α • (A - (1 + σ) • E) + β • (k₀ • A - E)` with `α > 0` and `β > 0`. -/
theorem nef_plus_ample_div_identity {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A E : Div) :
    let den := k₀ * (1 + σ) - 1
    let α := (k₀ - 1) / den
    let β := σ / den
    0 < α ∧ 0 < β ∧
      A - E = α • (A - (1 + σ) • E) + β • (k₀ • A - E) := by
  intro den α β
  have hA := CurveInequalityCore.nef_plus_ample_identity (A := (1 : ℝ)) (E := (0 : ℝ)) hk₀ hσ
  have hE := CurveInequalityCore.nef_plus_ample_identity (A := (0 : ℝ)) (E := (1 : ℝ)) hk₀ hσ
  rcases hA with ⟨hα, hβ, hcA⟩
  rcases hE with ⟨_, _, hcE⟩
  refine ⟨hα, hβ, ?_⟩
  have hcoeffA : α + β * k₀ = 1 := by
    dsimp [α, β, den] at hcA ⊢
    linarith
  have hcoeffE : α * (1 + σ) + β = 1 := by
    dsimp [α, β, den] at hcE ⊢
    linarith
  calc
    A - E = (1 : ℝ) • A - (1 : ℝ) • E := by simp
    _ = (α + β * k₀) • A - (α * (1 + σ) + β) • E := by rw [hcoeffA, hcoeffE]
    _ = α • (A - (1 + σ) • E) + β • (k₀ • A - E) := by
      simp only [add_smul, smul_sub, mul_smul]
      abel

/-- **Required Theorem 3b (Specialization to `A - E` on Every Subvariety `V`):**
Combining `CurveInequalityCore.nef_plus_ample_identity` with `nef_plus_ample_top_intersection_pos`:
for `k₀ > 1`, `σ > 0`, any dimension `d ≥ 1`, and any symmetric `d`-multilinear top-intersection
form `I_V` on a `d`-dimensional subvariety `V` for which `A - (1 + σ) • E` is nef with respect
to `k₀ • A - E` and `((k₀ • A - E)^d · V) > 0`, we have `((A - E)^d · V) > 0`. -/
theorem blowup_divisor_top_intersection_pos {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {d : ℕ} (_hd : 1 ≤ d)
    (I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I_V)
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A E : Div)
    (hnef : ∀ r ≤ d, 0 ≤ I_V (mixedArg d r (A - (1 + σ) • E) (k₀ • A - E)))
    (hample : 0 < I_V (constArg d (k₀ • A - E))) :
    let β := σ / (k₀ * (1 + σ) - 1)
    β ^ d * I_V (constArg d (k₀ • A - E)) ≤ I_V (constArg d (A - E)) ∧
      0 < I_V (constArg d (A - E)) := by
  intro β
  rcases nef_plus_ample_div_identity hk₀ hσ A E with ⟨hα, hβ, hid⟩
  rw [hid]
  exact nef_plus_ample_top_intersection_pos I_V hI hnef hample hα.le hβ

/-! ### Section 4: Asymptotic Global Section Growth -/

/-- **Required Theorem 4 (Asymptotic Positivity from Positive Leading Coefficient):**
If `P : Polynomial ℚ` has `P.natDegree = d ≥ 1` and `0 < P.leadingCoeff`, then there exists
`n₀ : ℤ` such that `0 < P.eval (n : ℚ)` for all `n ≥ n₀`. -/
theorem eventually_pos_of_leading_pos (P : Polynomial ℚ) {d : ℕ}
    (hdeg : P.natDegree = d) (hd : 1 ≤ d) (hlc : 0 < P.leadingCoeff) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → 0 < P.eval (n : ℚ) := by
  let M : ℚ := ∑ i ∈ Finset.range d, |P.coeff i|
  let c : ℤ := Int.ceil (M / P.leadingCoeff)
  let n₀ : ℤ := max (1 : ℤ) (c + 1)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by
    have : (1 : ℤ) ≤ n := le_trans (le_max_left (1 : ℤ) _) hn
    exact_mod_cast this
  have hnpos : (0 : ℚ) < (n : ℚ) := lt_of_lt_of_le zero_lt_one hn1
  have hnM : M / P.leadingCoeff < (n : ℚ) := by
    have h1 : c + 1 ≤ n := le_trans (le_max_right (1 : ℤ) _) hn
    have h2 : M / P.leadingCoeff ≤ (c : ℚ) := Int.le_ceil _
    have h3 : (c : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast h1
    linarith
  have hdom : M < P.leadingCoeff * (n : ℚ) := by
    rwa [div_lt_iff₀ hlc, mul_comm] at hnM
  have heval : P.eval (n : ℚ) =
      P.leadingCoeff * (n : ℚ) ^ d + ∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i := by
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, leadingCoeff, hdeg, add_comm]
  have htail : -(M * (n : ℚ) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i := by
    have habs : |∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i| ≤ M * (n : ℚ) ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, P.coeff i * (n : ℚ) ^ i|
          ≤ ∑ i ∈ Finset.range d, |P.coeff i * (n : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |P.coeff i| * (n : ℚ) ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hnpos i)]
        _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * (n : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hi_le) (abs_nonneg _)
        _ = M * (n : ℚ) ^ (d - 1) := by rw [← Finset.sum_mul]
    exact neg_le_of_abs_le habs
  have hpow : (n : ℚ) ^ d = (n : ℚ) * (n : ℚ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ d' => simp [pow_succ']
  have hpos_pow : 0 < (n : ℚ) ^ (d - 1) := pow_pos hnpos (d - 1)
  have hdiff : 0 < (P.leadingCoeff * (n : ℚ) - M) * (n : ℚ) ^ (d - 1) :=
    mul_pos (sub_pos.mpr hdom) hpos_pow
  rw [heval, hpow]
  linarith

/-- **Asymptotic Global Section Growth from Numerical Hilbert Polynomial + Higher Vanishing:**
If a family of bounded finite-dimensional cochain complexes `C n` has Euler characteristic
`χ(C n)` given by a numerical polynomial of degree `d ≥ 1` with positive `d`-th difference
`Δ^d χ(0) > 0`, and all higher cohomology groups `H^q(C n)` (`q ≥ 1`) vanish for `n ≥ n₁`,
then `dim_K H^0(C n) > 0` for all sufficiently large `n ≥ n₀`. -/
theorem eventually_h0_pos_of_eulerChar_diff_and_vanishing {K : Type u} [Field K] {N : ℕ}
    (C : ℤ → BoundedFDComplex K N) (d : ℕ) (hd : 1 ≤ d)
    (hdiff_vanish : ∀ n : ℤ, fwdDiffIter (d + 1) (fun m => eulerChar (C m)) n = 0)
    (hdiff_pos : 0 < fwdDiffIter d (fun m => eulerChar (C m)) 0)
    (n₁ : ℤ)
    (hserre : ∀ n ≥ n₁, ∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → Subsingleton (cohom (C n) i)) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, 0 < Module.finrank K (cohom (C n) 0) := by
  rcases exists_numerical_poly_of_diff_leadingCoeff d (fun m => eulerChar (C m))
    hdiff_vanish (ne_of_gt hdiff_pos) with ⟨P, hdeg, hlc_eq, heval⟩
  have hlc : 0 < P.leadingCoeff := by
    rw [hlc_eq]
    apply div_pos
    · exact Int.cast_pos.mpr hdiff_pos
    · exact Nat.cast_pos.mpr (Nat.factorial_pos d)
  rcases eventually_pos_of_leading_pos P hdeg hd hlc with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hchi_pos : (0 : ℚ) < (eulerChar (C n) : ℚ) := by
    rw [heval n]
    exact hn₂ n (le_trans (le_max_right _ _) hn)
  have hchi_eq : eulerChar (C n) = (Module.finrank K (cohom (C n) 0) : ℤ) :=
    eulerChar_eq_h0_of_higher_vanishing (C n) (hserre n (le_trans (le_max_left _ _) hn))
  rw [hchi_eq] at hchi_pos
  exact_mod_cast hchi_pos

end EllipticLog.NefAmpleCore
