import EllipticLog.WeightedBlowupCore
import EllipticLog.SimplexAsymptotics
import EllipticLog.InvariantFrame
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Algebraic Intersection-Multiplicity & Weighted Bézout Core (Lemma 4.3)

This module formalizes the purely algebraic core of **Lemma 4.3** (Section 4.3, weighted
transverse multiplicity on `E° × 𝔸^m`) strictly on top of Mathlib:

1. **Rectangular Taylor / Jet Lower Bound (`colength_ge_of_frame_vanishing`,
   `colength_ge_simplex_volume`):**
   In `MvPowerSeries (Fin (m + 1)) ℂ`, if an ideal `I` is contained in
   `WeightedBlowupCore.weightGeIdeal v hv M`, then the monomials `{X^α | ∑ v_b α_b < M}` are
   `ℂ`-linearly independent modulo `I`, yielding
   `M^(m + 1) / ((m + 1)! * ∏ v_b) ≤ |strictWeightedSimplex v hv M| ≤ finrank ℂ (O ⧸ I)`.
2. **Weighted Bézout / Affine Degree Upper Bound (`colength_le_univariate`,
   `colength_le_weighted_bezout_affine`) and Equation (4.7) (`lemma_4_3_eq_4_7`,
   `weighted_bezout_comparison_affine`):**
   - For `k = 1` and nonzero `f ∈ ℂ[X]` of weighted degree `w₀ * deg f ≤ N'`,
     `finrank ℂ (ℂ[X] ⧸ (f)) ≤ deg f ≤ N' / w₀`.
   - For general `k ≥ 1`, if an ideal `I` in `MvPolynomial (Fin k) ℂ` contains `k` elements
     `g_a` with `w`-leading monomial `X_a^(d a)` and `w a * d a ≤ N'`, then well-founded
     reduction on `w`-weight shows `MvPolynomial (Fin k) ℂ ⧸ I` is finite-dimensional over `ℂ`
     with `finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) ≤ ∏ d a ≤ (N')^k / ∏ w a`.
   - Comparing the lower bound `(σ' N' / ℓ₀)^k / (k! * ∏ v_b)` against the upper bound
     `2 * (N')^k / ∏ w_a` yields equation (4.7):
     `∏ w_a ≤ 2 * k! * (ℓ₀ / σ')^k * ∏ v_b`.
3. **Elliptic-Slice Degree Bound (`elliptic_slice_dim_le`):**
   In `InvariantFrame.WeierstrassCoordRing ℂ A B`, for any nonzero `f = p(x) + y q(x)` of
   polar weight `≤ D`, its norm `N(f) = p(x)^2 - (x^3 + A x + B) q(x)^2 ∈ ℂ[x]` is nonzero of
   degree `≤ D`, and `finrank ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) ≤ deg N(f) ≤ D`.
-/

noncomputable section

namespace EllipticLog.WeightedBezout

open Finset Polynomial
open scoped Classical
open EllipticLog.WeightedBlowupCore
open EllipticLog.SimplexAsymptotics
open EllipticLog.InvariantFrame

/-! ### Helper: `finrank` upper bound from a finite spanning family -/

private lemma finrank_le_fintype_card_of_span_eq_top {K M ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Fintype ι] {v : ι → M}
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    Module.finrank K M ≤ Fintype.card ι := by
  let f : (ι → K) →ₗ[K] M := Fintype.linearCombination K v
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hprod_nn (hfa.trans hfga)

/-! ### Part 1: Strict Weighted Simplex & Rectangular Taylor / Jet Lower Bound -/

section JetLowerBound

/-- The finite set of lattice points in the strict weighted `k`-simplex
`{a : Fin k → ℕ | ∑ v_i a_i < M}`. -/
def strictWeightedSimplex {k : ℕ} (v : Fin k → ℝ) (_hv : ∀ i, 0 < v i) (M : ℝ) :
    Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun i : Fin k => Finset.range (Nat.floor (max M 0 / v i) + 1))).filter
    (fun a => ∑ i : Fin k, v i * (a i : ℝ) < M)

lemma mem_strictWeightedSimplex {k : ℕ} {v : Fin k → ℝ} {hv : ∀ i, 0 < v i} {M : ℝ}
    (a : Fin k → ℕ) :
    a ∈ strictWeightedSimplex v hv M ↔ ∑ i : Fin k, v i * (a i : ℝ) < M := by
  unfold strictWeightedSimplex
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    rw [Finset.mem_range]
    have hi : v i * (a i : ℝ) ≤ max M 0 := by
      have hsingle : v i * (a i : ℝ) ≤ ∑ j : Fin k, v j * (a j : ℝ) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hv j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
      exact (hsingle.trans hsum.le).trans (le_max_left M 0)
    have hdiv : (a i : ℝ) ≤ max M 0 / v i := (le_div_iff₀ (hv i)).mpr (by linarith)
    have hfl : a i ≤ Nat.floor (max M 0 / v i) := Nat.le_floor hdiv
    omega

lemma weightedSimplex_subset_strictWeightedSimplex {k : ℕ} {v : Fin k → ℝ} {hv : ∀ i, 0 < v i}
    {H M : ℝ} (hH : 0 ≤ H) (hHM : H < M) :
    weightedSimplex v hv H ⊆ strictWeightedSimplex v hv M := by
  intro a ha
  rw [mem_strictWeightedSimplex]
  exact lt_of_le_of_lt ((mem_weightedSimplex hH a).mp ha) hHM

/-- Exact volume lower bound on the strict weighted `(m + 1)`-simplex:
`M^(m + 1) / ((m + 1)! * ∏ v_i) ≤ |{a : Fin (m + 1) → ℕ | ∑ v_i a_i < M}|` for all `M ≥ 0`. -/
theorem strictWeightedSimplex_card_ge (m : ℕ) (v : Fin (m + 1) → ℝ) (hv : ∀ i, 0 < v i)
    {M : ℝ} (hM : 0 ≤ M) :
    M ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), v i) ≤
      ((strictWeightedSimplex v hv M).card : ℝ) := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · simp [zero_pow (Nat.succ_ne_zero m)]
  · let D : ℝ := ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), v i
    -- Approximate `M` from below by `H_n = M * (1 - 1 / (n + 2))`.
    let H : ℕ → ℝ := fun n => M * (1 - 1 / ((n : ℝ) + 2))
    have hH_le : ∀ n : ℕ, H n ^ (m + 1) / D ≤ ((strictWeightedSimplex v hv M).card : ℝ) := by
      intro n
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn2]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hHnn : 0 ≤ H n := mul_nonneg hMpos.le (by linarith)
      have hHlt : H n < M := by
        have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        nlinarith
      have hsub : weightedSimplex v hv (H n) ⊆ strictWeightedSimplex v hv M :=
        weightedSimplex_subset_strictWeightedSimplex hHnn hHlt
      have hcard : ((weightedSimplex v hv (H n)).card : ℝ) ≤
          ((strictWeightedSimplex v hv M).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact (weightedSimplex_card_ge (m + 1) v hv hHnn).trans hcard
    have htendH : Filter.Tendsto H Filter.atTop (nhds M) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine h0.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h2 : Filter.Tendsto (fun n : ℕ => M * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop
          (nhds (M * (1 - 0))) :=
        (tendsto_const_nhds.sub h1).const_mul M
      simpa [H] using h2
    have htend : Filter.Tendsto (fun n : ℕ => H n ^ (m + 1) / D) Filter.atTop
        (nhds (M ^ (m + 1) / D)) :=
      (htendH.pow (m + 1)).div_const D
    exact le_of_tendsto htend (Filter.Eventually.of_forall hH_le)

/-- Monomials `{X^α | ∑ v_b α_b < M}` are `K`-linearly independent in
`MvPowerSeries (Fin (m + 1)) K ⧸ I` whenever `I ≤ weightGeIdeal v hv M`. -/
theorem monomials_linearIndependent_mod_ideal {K : Type*} [Field K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ i, 0 < v i) (M : ℝ)
    (I : Ideal (MvPowerSeries (Fin (m + 1)) K))
    (hI : I ≤ weightGeIdeal v (fun i => (hv i).le) M) :
    LinearIndependent K
      (fun α : {a : Fin (m + 1) → ℕ // a ∈ strictWeightedSimplex v hv M} =>
        Ideal.Quotient.mk I
          (MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : K))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  -- Lift the linear combination to `MvPowerSeries (Fin (m + 1)) K`.
  let f : MvPowerSeries (Fin (m + 1)) K :=
    ∑ β : {a : Fin (m + 1) → ℕ // a ∈ strictWeightedSimplex v hv M},
      MvPowerSeries.C (c β) *
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K)
  have hf_mk : Ideal.Quotient.mk I f = 0 := by
    have hmap : Ideal.Quotient.mk I f =
        ∑ β : {a : Fin (m + 1) → ℕ // a ∈ strictWeightedSimplex v hv M},
          c β • Ideal.Quotient.mk I
            (MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K)) := by
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hsm : MvPowerSeries.C (c β) *
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K) =
          c β • MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K) :=
        (Algebra.smul_def _ _).symm
      rw [hsm]
      exact map_smul (Ideal.Quotient.mkₐ K I) _ _
    rw [hmap, hc]
  have hf_mem : f ∈ weightGeIdeal v (fun i => (hv i).le) M :=
    hI (Ideal.Quotient.eq_zero_iff_mem.mp hf_mk)
  have hlt : vWeight v (Finsupp.equivFunOnFinite.symm α.1) < M := by
    have hmem := (mem_strictWeightedSimplex α.1).mp α.2
    simpa [vWeight] using hmem
  have hcoeff0 : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f = 0 :=
    hf_mem (Finsupp.equivFunOnFinite.symm α.1) hlt
  have hcoeff_eq : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm α.1) f = c α := by
    simp only [f, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      simp [hβα.symm]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  rw [hcoeff_eq] at hcoeff0
  exact hcoeff0

/-- **Rectangular Taylor / Jet Lower Bound (Lemma 4.3, lower bound):**
If `I ≤ weightGeIdeal v hv M` in `MvPowerSeries (Fin (m + 1)) ℂ` and the quotient is
finite-dimensional over `ℂ`, then its `ℂ`-dimension is at least the cardinality of the strict
weighted simplex `{α : Fin (m + 1) → ℕ | ∑ v_b α_b < M}`. -/
theorem colength_ge_of_frame_vanishing {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ i, 0 < v i) (M : ℝ)
    (I : Ideal (MvPowerSeries (Fin (m + 1)) ℂ))
    (hI : I ≤ weightGeIdeal v (fun i => (hv i).le) M)
    [Module.Finite ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I)] :
    (strictWeightedSimplex v hv M).card ≤
      Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I) := by
  have hli := monomials_linearIndependent_mod_ideal (K := ℂ) v hv M I hI
  have hle := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hle

/-- **Volume form of the Jet Lower Bound:**
Under the hypotheses of `colength_ge_of_frame_vanishing` with `0 ≤ M`,
`M^(m + 1) / ((m + 1)! * ∏ v_b) ≤ finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I)`. -/
theorem colength_ge_simplex_volume {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ i, 0 < v i) {M : ℝ} (hM : 0 ≤ M)
    (I : Ideal (MvPowerSeries (Fin (m + 1)) ℂ))
    (hI : I ≤ weightGeIdeal v (fun i => (hv i).le) M)
    [Module.Finite ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I)] :
    M ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ b : Fin (m + 1), v b) ≤
      (Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I) : ℝ) := by
  have h1 := strictWeightedSimplex_card_ge m v hv hM
  have h2 : ((strictWeightedSimplex v hv M).card : ℝ) ≤
      (Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I) : ℝ) := by
    exact_mod_cast colength_ge_of_frame_vanishing v hv M I hI
  exact h1.trans h2

end JetLowerBound

/-! ### Part 2: Weighted Bézout / Affine Degree Upper Bound & Equation (4.7) -/

section AffineUpperBound

/-- For any nonzero univariate polynomial `f ∈ K[X]` over a field `K`, the classes
`{X^i mod (f) | i < deg f}` span `K[X] ⧸ (f)` over `K`. -/
lemma poly_quotient_span_eq_top {K : Type*} [Field K] {f : Polynomial K} (hf : f ≠ 0) :
    Submodule.span K
      (Set.range fun i : Fin f.natDegree =>
        Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.X ^ i.val)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  let r : Polynomial K := g % f
  have hmod : Ideal.Quotient.mk (Ideal.span {f}) g = Ideal.Quotient.mk (Ideal.span {f}) r := by
    rw [Ideal.Quotient.eq]
    have hdiv : g - r = f * (g / f) := by
      calc g - r = (f * (g / f) + r) - r := by rw [EuclideanDomain.div_add_mod]
        _ = f * (g / f) := by ring
    rw [hdiv, Ideal.mem_span_singleton]
    exact dvd_mul_right f (g / f)
  rw [hmod]
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hdeg : r.natDegree < f.natDegree := by
      have hlt := Polynomial.degree_mod_lt g hf
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf] at hlt
      exact_mod_cast hlt
    rw [Polynomial.as_sum_range' r f.natDegree hdeg]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i < f.natDegree := Finset.mem_range.mp hi
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hsm : Polynomial.C (r.coeff i) * (Polynomial.X : Polynomial K) ^ i =
        r.coeff i • (Polynomial.X : Polynomial K) ^ i := (Algebra.smul_def _ _).symm
    rw [hsm]
    have hmk_smul : Ideal.Quotient.mk (Ideal.span {f}) (r.coeff i • (Polynomial.X : Polynomial K) ^ i) =
        r.coeff i • Ideal.Quotient.mk (Ideal.span {f}) (Polynomial.X ^ i) :=
      map_smul (Ideal.Quotient.mkₐ K (Ideal.span {f})) _ _
    rw [hmk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)

/-- For any nonzero univariate polynomial `f ∈ K[X]` over a field `K`, `K[X] ⧸ (f)` is
finite-dimensional over `K`. -/
lemma poly_quotient_finite {K : Type*} [Field K] {f : Polynomial K} (hf : f ≠ 0) :
    Module.Finite K (Polynomial K ⧸ Ideal.span {f}) := by
  refine Module.Finite.of_fg_top ?_
  rw [← poly_quotient_span_eq_top hf]
  exact Submodule.fg_span (Set.finite_range _)

/-- For any nonzero univariate polynomial `f ∈ K[X]` over a field `K`,
`finrank K (K[X] ⧸ (f)) ≤ f.natDegree`. -/
theorem poly_quotient_finrank_le {K : Type*} [Field K] {f : Polynomial K} (hf : f ≠ 0) :
    Module.finrank K (Polynomial K ⧸ Ideal.span {f}) ≤ f.natDegree := by
  have h := finrank_le_fintype_card_of_span_eq_top (poly_quotient_span_eq_top hf)
  simpa using h

/-- **Univariate Weighted Bézout Bound (`k = 1`):**
For a nonzero polynomial `f ∈ ℂ[X]` of weighted degree `w₀ * deg f ≤ N'` (`0 < w₀`),
`finrank ℂ (ℂ[X] ⧸ Ideal.span {f}) ≤ N' / w₀`. -/
theorem colength_le_univariate {f : Polynomial ℂ} (hf : f ≠ 0) {w₀ N' : ℝ}
    (hw₀ : 0 < w₀) (hdeg : w₀ * (f.natDegree : ℝ) ≤ N') :
    (Module.finrank ℂ (Polynomial ℂ ⧸ Ideal.span {f}) : ℝ) ≤ N' / w₀ := by
  have h1 : (Module.finrank ℂ (Polynomial ℂ ⧸ Ideal.span {f}) : ℝ) ≤ (f.natDegree : ℝ) := by
    exact_mod_cast poly_quotient_finrank_le hf
  have h2 : (f.natDegree : ℝ) ≤ N' / w₀ := (le_div_iff₀ hw₀).mpr (by linarith)
  exact h1.trans h2

/-- The `w`-weight of a multi-index `α : Fin k →₀ ℕ`. -/
def mvWeight {k : ℕ} (w : Fin k → ℝ) (α : Fin k →₀ ℕ) : ℝ :=
  ∑ a : Fin k, w a * (α a : ℝ)

lemma mvWeight_add {k : ℕ} (w : Fin k → ℝ) (α β : Fin k →₀ ℕ) :
    mvWeight w (α + β) = mvWeight w α + mvWeight w β := by
  unfold mvWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
  ring

lemma mvWeight_single {k : ℕ} (w : Fin k → ℝ) (a : Fin k) (d : ℕ) :
    mvWeight w (Finsupp.single a d) = w a * (d : ℝ) := by
  unfold mvWeight
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Finsupp.single_eq_of_ne hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- A multivariate polynomial `g ∈ K[X_0, ..., X_{k-1}]` has `w`-weighted leading monomial
`X_a^d` if the coefficient of `X_a^d` is `1` and every other monomial in `g` has strictly
smaller `w`-weight than `w a * d`. -/
def HasWeightedLeadingMonomial {K : Type*} [CommRing K] {k : ℕ}
    (w : Fin k → ℝ) (a : Fin k) (d : ℕ) (g : MvPolynomial (Fin k) K) : Prop :=
  g.coeff (Finsupp.single a d) = 1 ∧
  ∀ β ∈ g.support, β ≠ Finsupp.single a d → mvWeight w β < w a * (d : ℝ)

/-- Every monomial in `MvPolynomial (Fin k) K` reduces modulo an ideal `I` containing `k`
polynomials with `w`-leading monomials `X_a^(d a)` to a `K`-linear combination of monomials
in the box `{α | ∀ a, α a < d a}`. -/
lemma mvPoly_monomial_mem_box_span {K : Type*} [Field K] {k : ℕ}
    (w : Fin k → ℝ) (hw : ∀ a, 0 < w a)
    (d : Fin k → ℕ) (I : Ideal (MvPolynomial (Fin k) K))
    (g : Fin k → MvPolynomial (Fin k) K)
    (hg_mem : ∀ a, g a ∈ I)
    (hg_lead : ∀ a, HasWeightedLeadingMonomial w a (d a) (g a)) :
    ∀ α : Fin k →₀ ℕ,
      Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) ∈
        Submodule.span K
          (Set.range fun β : {b : Fin k → ℕ // b ∈ Fintype.piFinset (fun a : Fin k => Finset.range (d a))} =>
            Ideal.Quotient.mk I (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K))) := by
  let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun a : Fin k => Finset.range (d a))
  let S : Submodule K (MvPolynomial (Fin k) K ⧸ I) :=
    Submodule.span K
      (Set.range fun β : {b : Fin k → ℕ // b ∈ box} =>
        Ideal.Quotient.mk I (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : K)))
  -- Strong induction on the cardinality of `{b | ∑ w_i b_i < mvWeight w α}`.
  suffices h : ∀ n : ℕ, ∀ α : Fin k →₀ ℕ,
      (strictWeightedSimplex w hw (mvWeight w α)).card = n →
      Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) ∈ S by
    intro α
    exact h _ α rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α hn
    by_cases hbox : ∀ a : Fin k, α a < d a
    · have hmem_box : (α : Fin k → ℕ) ∈ box := by
        rw [Fintype.mem_piFinset]
        intro a
        exact Finset.mem_range.mpr (hbox a)
      have heq : Finsupp.equivFunOnFinite.symm (α : Fin k → ℕ) = α := by
        ext a; rfl
      refine Submodule.subset_span ⟨⟨α, hmem_box⟩, ?_⟩
      dsimp only
      rw [heq]
    · push Not at hbox
      obtain ⟨a, ha⟩ := hbox
      let α' : Fin k →₀ ℕ := α - Finsupp.single a (d a)
      have hsplit : α' + Finsupp.single a (d a) = α := by
        ext b
        simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hba : b = a
        · subst hba; simp [Nat.sub_add_cancel ha]
        · simp [Finsupp.single_eq_of_ne hba]
      let r : MvPolynomial (Fin k) K := g a - MvPolynomial.monomial (Finsupp.single a (d a)) 1
      have hr_supp : ∀ β ∈ r.support, mvWeight w β < w a * (d a : ℝ) := by
        intro β hβ
        have hβne : β ≠ Finsupp.single a (d a) := by
          intro heq
          subst heq
          have h0 : r.coeff (Finsupp.single a (d a)) = 0 := by
            simp [r, (hg_lead a).1]
          exact (MvPolynomial.mem_support_iff.mp hβ) h0
        have hβg : β ∈ (g a).support := by
          rw [MvPolynomial.mem_support_iff] at hβ ⊢
          intro h0
          apply hβ
          simp [r, h0, MvPolynomial.coeff_monomial, hβne.symm]
        exact (hg_lead a).2 β hβg hβne
      have hdecomp : MvPolynomial.monomial α (1 : K) =
          MvPolynomial.monomial α' 1 * g a - MvPolynomial.monomial α' 1 * r := by
        have h1 : MvPolynomial.monomial α' (1 : K) * MvPolynomial.monomial (Finsupp.single a (d a)) 1 =
            MvPolynomial.monomial α 1 := by
          rw [MvPolynomial.monomial_mul_monomial, one_mul, hsplit]
        calc MvPolynomial.monomial α (1 : K)
            = MvPolynomial.monomial α' 1 * MvPolynomial.monomial (Finsupp.single a (d a)) 1 := h1.symm
          _ = MvPolynomial.monomial α' 1 * (g a - r) := by simp [r]
          _ = MvPolynomial.monomial α' 1 * g a - MvPolynomial.monomial α' 1 * r := by ring
      have hmk_eq : Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : K)) =
          - Ideal.Quotient.mk I (MvPolynomial.monomial α' 1 * r) := by
        rw [hdecomp, map_sub]
        have hg0 : Ideal.Quotient.mk I (MvPolynomial.monomial α' 1 * g a) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_left I _ (hg_mem a)
        rw [hg0, zero_sub]
      rw [hmk_eq]
      refine Submodule.neg_mem S ?_
      have hr_expand : MvPolynomial.monomial α' (1 : K) * r =
          ∑ β ∈ r.support, MvPolynomial.C (r.coeff β) *
            MvPolynomial.monomial (α' + β) (1 : K) := by
        conv_lhs => rw [MvPolynomial.as_sum r]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
      rw [hr_expand, map_sum]
      refine Submodule.sum_mem S fun β hβ => ?_
      have hsm : MvPolynomial.C (r.coeff β) * MvPolynomial.monomial (α' + β) (1 : K) =
          r.coeff β • MvPolynomial.monomial (α' + β) (1 : K) := (Algebra.smul_def _ _).symm
      rw [hsm]
      have hmk_smul : Ideal.Quotient.mk I (r.coeff β • MvPolynomial.monomial (α' + β) (1 : K)) =
          r.coeff β • Ideal.Quotient.mk I (MvPolynomial.monomial (α' + β) (1 : K)) :=
        map_smul (Ideal.Quotient.mkₐ K I) _ _
      rw [hmk_smul]
      refine Submodule.smul_mem S _ ?_
      -- Show `mvWeight w (α' + β) < mvWeight w α`, so the strict simplex cardinality strictly drops.
      have hwt_lt : mvWeight w (α' + β) < mvWeight w α := by
        rw [← hsplit, mvWeight_add, mvWeight_add, mvWeight_single]
        linarith [hr_supp β hβ]
      have hssub : strictWeightedSimplex w hw (mvWeight w (α' + β)) ⊂
          strictWeightedSimplex w hw (mvWeight w α) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro γ hγ
          rw [mem_strictWeightedSimplex] at hγ ⊢
          exact hγ.trans hwt_lt
        · intro heq
          have hmem : ((α' + β : Fin k →₀ ℕ) : Fin k → ℕ) ∈
              strictWeightedSimplex w hw (mvWeight w α) := by
            rw [mem_strictWeightedSimplex]
            exact hwt_lt
          rw [← heq, mem_strictWeightedSimplex] at hmem
          exact lt_irrefl _ hmem
      have hcard_lt : (strictWeightedSimplex w hw (mvWeight w (α' + β))).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hssub
      exact ih _ hcard_lt (α' + β) rfl

/-- **Weighted Bézout / Affine Degree Upper Bound (Lemma 4.3, affine upper bound):**
If `I : Ideal (MvPolynomial (Fin k) ℂ)` contains `k` elements `g_0, ..., g_{k-1}` whose
`w`-weighted leading monomials are `X_a^(d a)` with `w a * d a ≤ N'` (`0 < w a`, `0 ≤ N'`),
then:
1. `MvPolynomial (Fin k) ℂ ⧸ I` is finite-dimensional over `ℂ`,
2. `finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) ≤ ∏ a, d a`, and
3. `(finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) : ℝ) ≤ (N')^k / ∏ a, w a`. -/
theorem colength_le_weighted_bezout_affine {k : ℕ}
    (w : Fin k → ℝ) (hw : ∀ a, 0 < w a) {N' : ℝ} (_hN' : 0 ≤ N')
    (d : Fin k → ℕ) (hd : ∀ a, w a * (d a : ℝ) ≤ N')
    (I : Ideal (MvPolynomial (Fin k) ℂ))
    (g : Fin k → MvPolynomial (Fin k) ℂ)
    (hg_mem : ∀ a, g a ∈ I)
    (hg_lead : ∀ a, HasWeightedLeadingMonomial w a (d a) (g a)) :
    Module.Finite ℂ (MvPolynomial (Fin k) ℂ ⧸ I) ∧
    Module.finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) ≤ ∏ a : Fin k, d a ∧
    (Module.finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) : ℝ) ≤
      (N') ^ k / ∏ a : Fin k, w a := by
  let box : Finset (Fin k → ℕ) := Fintype.piFinset (fun a : Fin k => Finset.range (d a))
  have htop : Submodule.span ℂ
      (Set.range fun β : {b : Fin k → ℕ // b ∈ box} =>
        Ideal.Quotient.mk I (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.1) (1 : ℂ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [MvPolynomial.as_sum p, map_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    have h1 : MvPolynomial.monomial α (p.coeff α) =
        p.coeff α • MvPolynomial.monomial α (1 : ℂ) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [h1]
    have hmk_smul : Ideal.Quotient.mk I (p.coeff α • MvPolynomial.monomial α (1 : ℂ)) =
        p.coeff α • Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : ℂ)) :=
      map_smul (Ideal.Quotient.mkₐ ℂ I) _ _
    rw [hmk_smul]
    exact Submodule.smul_mem _ _ (mvPoly_monomial_mem_box_span w hw d I g hg_mem hg_lead α)
  have hfin : Module.Finite ℂ (MvPolynomial (Fin k) ℂ ⧸ I) := by
    refine Module.Finite.of_fg_top ?_
    rw [← htop]
    exact Submodule.fg_span (Set.finite_range _)
  have hcard_box : box.card = ∏ a : Fin k, d a := by
    simp [box, Fintype.card_piFinset]
  have hle_prod : Module.finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) ≤ ∏ a : Fin k, d a := by
    have h := finrank_le_fintype_card_of_span_eq_top htop
    simpa [Fintype.card_coe, hcard_box] using h
  have hle_real : (Module.finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) : ℝ) ≤
      (N') ^ k / ∏ a : Fin k, w a := by
    have hprod_pos : 0 < ∏ a : Fin k, w a := Finset.prod_pos fun a _ => hw a
    have h1 : (Module.finrank ℂ (MvPolynomial (Fin k) ℂ ⧸ I) : ℝ) ≤
        ∏ a : Fin k, (d a : ℝ) := by
      exact_mod_cast hle_prod
    have h2 : (∏ a : Fin k, w a) * (∏ a : Fin k, (d a : ℝ)) ≤ (N') ^ k := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ a : Fin k, w a * (d a : ℝ)
          ≤ ∏ _a : Fin k, N' :=
            prod_le_prod_of_nonneg Finset.univ
              (fun a _ => mul_nonneg (hw a).le (Nat.cast_nonneg _))
              (fun a _ => hd a)
        _ = (N') ^ k := by simp
    have h3 : ∏ a : Fin k, (d a : ℝ) ≤ (N') ^ k / ∏ a : Fin k, w a :=
      (le_div_iff₀ hprod_pos).mpr (by linarith)
    exact h1.trans h3
  exact ⟨hfin, hle_prod, hle_real⟩

/-- **Algebraic Weight-Product Comparison (general factor `C > 0`):**
Combining a weighted-simplex lower bound `(σ' N' / ℓ₀)^k / (k! * ∏ v_b) ≤ dim` with a
weighted-Bézout upper bound `dim ≤ C * (N')^k / ∏ w_a` cancels `(N')^k` and yields
`∏ w_a ≤ C * k! * (ℓ₀ / σ')^k * ∏ v_b`. -/
theorem lemma_4_3_weight_product_bound {k : ℕ}
    (w v : Fin k → ℝ) (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    {N' σ' ℓ₀ C dim : ℝ} (hN' : 0 < N') (hσ' : 0 < σ') (hℓ₀ : 0 < ℓ₀)
    (hlow : (σ' * N' / ℓ₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b) ≤ dim)
    (hhigh : dim ≤ C * (N') ^ k / ∏ a : Fin k, w a) :
    ∏ a : Fin k, w a ≤
      C * ((Nat.factorial k : ℕ) : ℝ) * (ℓ₀ / σ') ^ k * ∏ b : Fin k, v b := by
  have hprod_w : 0 < ∏ a : Fin k, w a := Finset.prod_pos fun a _ => hw a
  have hprod_v : 0 < ∏ b : Fin k, v b := Finset.prod_pos fun b _ => hv b
  have hfact : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hNpow : 0 < (N') ^ k := pow_pos hN' k
  have htrans : (σ' * N' / ℓ₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b) ≤
      C * (N') ^ k / ∏ a : Fin k, w a := hlow.trans hhigh
  have hsplit : (σ' * N' / ℓ₀) ^ k = (σ' / ℓ₀) ^ k * (N') ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hsplit] at htrans
  have hcross : ((σ' / ℓ₀) ^ k * (N') ^ k) * (∏ a : Fin k, w a) ≤
      (C * (N') ^ k) * (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b) := by
    have hdenom1 : 0 < ((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b := mul_pos hfact hprod_v
    rw [div_le_div_iff₀ hdenom1 hprod_w] at htrans
    exact htrans
  have hcancel : (σ' / ℓ₀) ^ k * (∏ a : Fin k, w a) ≤
      C * (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b) := by
    nlinarith
  have hinv : (ℓ₀ / σ') ^ k * (σ' / ℓ₀) ^ k = 1 := by
    rw [← mul_pow]
    have h1 : (ℓ₀ / σ') * (σ' / ℓ₀) = 1 := by field_simp [hσ'.ne', hℓ₀.ne']
    rw [h1, one_pow]
  have hmul : (ℓ₀ / σ') ^ k * ((σ' / ℓ₀) ^ k * (∏ a : Fin k, w a)) ≤
      (ℓ₀ / σ') ^ k * (C * (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b)) :=
    mul_le_mul_of_nonneg_left hcancel (pow_nonneg (div_pos hℓ₀ hσ').le k)
  calc ∏ a : Fin k, w a
      = ((ℓ₀ / σ') ^ k * (σ' / ℓ₀) ^ k) * (∏ a : Fin k, w a) := by rw [hinv, one_mul]
    _ = (ℓ₀ / σ') ^ k * ((σ' / ℓ₀) ^ k * (∏ a : Fin k, w a)) := by ring
    _ ≤ (ℓ₀ / σ') ^ k * (C * (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b)) := hmul
    _ = C * ((Nat.factorial k : ℕ) : ℝ) * (ℓ₀ / σ') ^ k * ∏ b : Fin k, v b := by ring

/-- **Equation (4.7) of Lemma 4.3 (`C = 2`):**
`∏ w_a ≤ 2 * k! * (ℓ₀ / σ')^k * ∏ v_b`. -/
theorem lemma_4_3_eq_4_7 {k : ℕ}
    (w v : Fin k → ℝ) (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    {N' σ' ℓ₀ dim : ℝ} (hN' : 0 < N') (hσ' : 0 < σ') (hℓ₀ : 0 < ℓ₀)
    (hlow : (σ' * N' / ℓ₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) * ∏ b : Fin k, v b) ≤ dim)
    (hhigh : dim ≤ 2 * (N') ^ k / ∏ a : Fin k, w a) :
    ∏ a : Fin k, w a ≤
      2 * ((Nat.factorial k : ℕ) : ℝ) * (ℓ₀ / σ') ^ k * ∏ b : Fin k, v b :=
  lemma_4_3_weight_product_bound w v hw hv hN' hσ' hℓ₀ hlow hhigh

/-- **End-to-End Affine Weighted Bézout Comparison:**
Combining `colength_ge_simplex_volume` and `colength_le_weighted_bezout_affine` via any
surjective `ℂ`-linear completion map `ℂ[X] ⧸ I_poly ↠ ℂ[[X]] ⧸ I_pow` directly yields
equation (4.7) of Lemma 4.3. -/
theorem weighted_bezout_comparison_affine {m : ℕ}
    (w v : Fin (m + 1) → ℝ) (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    {N' σ' ℓ₀ : ℝ} (hN' : 0 < N') (hσ' : 0 < σ') (hℓ₀ : 0 < ℓ₀)
    (d : Fin (m + 1) → ℕ) (hd : ∀ a, w a * (d a : ℝ) ≤ N')
    (I_poly : Ideal (MvPolynomial (Fin (m + 1)) ℂ))
    (g : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ)
    (hg_mem : ∀ a, g a ∈ I_poly)
    (hg_lead : ∀ a, HasWeightedLeadingMonomial w a (d a) (g a))
    (I_pow : Ideal (MvPowerSeries (Fin (m + 1)) ℂ))
    (hI_pow : I_pow ≤ weightGeIdeal v (fun b => (hv b).le) (σ' * N' / ℓ₀))
    (φ : (MvPolynomial (Fin (m + 1)) ℂ ⧸ I_poly) →ₗ[ℂ]
      (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I_pow))
    (hφ : Function.Surjective φ) :
    ∏ a : Fin (m + 1), w a ≤
      2 * ((Nat.factorial (m + 1) : ℕ) : ℝ) * (ℓ₀ / σ') ^ (m + 1) * ∏ b : Fin (m + 1), v b := by
  obtain ⟨hfin_poly, _, hhigh_poly⟩ :=
    colength_le_weighted_bezout_affine w hw hN'.le d hd I_poly g hg_mem hg_lead
  have _ : Module.Finite ℂ (MvPolynomial (Fin (m + 1)) ℂ ⧸ I_poly) := hfin_poly
  have _ : Module.Finite ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I_pow) :=
    Module.Finite.of_surjective φ hφ
  have hMnn : 0 ≤ σ' * N' / ℓ₀ := by positivity
  have hlow := colength_ge_simplex_volume v hv hMnn I_pow hI_pow
  have hsurj_dim : (Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I_pow) : ℝ) ≤
      (Module.finrank ℂ (MvPolynomial (Fin (m + 1)) ℂ ⧸ I_poly) : ℝ) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_surjective hφ
  have hhigh2 : (Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I_pow) : ℝ) ≤
      2 * (N') ^ (m + 1) / ∏ a : Fin (m + 1), w a := by
    have hprod_w : 0 < ∏ a : Fin (m + 1), w a := Finset.prod_pos fun a _ => hw a
    have hnn : 0 ≤ (N') ^ (m + 1) / ∏ a : Fin (m + 1), w a := by positivity
    calc (Module.finrank ℂ (MvPowerSeries (Fin (m + 1)) ℂ ⧸ I_pow) : ℝ)
        ≤ (Module.finrank ℂ (MvPolynomial (Fin (m + 1)) ℂ ⧸ I_poly) : ℝ) := hsurj_dim
      _ ≤ (N') ^ (m + 1) / ∏ a : Fin (m + 1), w a := hhigh_poly
      _ ≤ 2 * ((N') ^ (m + 1) / ∏ a : Fin (m + 1), w a) := by linarith
      _ = 2 * (N') ^ (m + 1) / ∏ a : Fin (m + 1), w a := by ring
  exact lemma_4_3_eq_4_7 w v hw hv hN' hσ' hℓ₀ hlow hhigh2

end AffineUpperBound

/-! ### Part 3: Elliptic-Slice Degree Bound (`elliptic_slice_dim_le`) -/

section EllipticSliceBound

/-- `R`-algebra structure on `WeierstrassCoordRing R A B` via `ofBase A B`. -/
instance weierstrassCoordRingAlgebra {R : Type*} [CommRing R] (A B : R) :
    Algebra R (WeierstrassCoordRing R A B) :=
  (WeierstrassCoordRing.ofBase A B).toAlgebra

/-- The hyperelliptic involution `p(x) + y q(x) ↦ p(x) - y q(x)` on `WeierstrassCoordRing`. -/
def weierstrassConj {R : Type*} [CommRing R] {A B : R}
    (f : WeierstrassCoordRing R A B) : WeierstrassCoordRing R A B :=
  ⟨f.p, -f.q⟩

/-- The norm `N(p(x) + y q(x)) = p(x)^2 - (x^3 + A x + B) q(x)^2 ∈ R[x]`. -/
def weierstrassNorm {R : Type*} [CommRing R] {A B : R}
    (f : WeierstrassCoordRing R A B) : Polynomial R :=
  f.p ^ 2 - weierstrassCubic A B * f.q ^ 2

lemma mul_weierstrassConj {R : Type*} [CommRing R] {A B : R}
    (f : WeierstrassCoordRing R A B) :
    f * weierstrassConj f = ⟨weierstrassNorm f, 0⟩ := by
  apply WeierstrassCoordRing.ext
  · simp [weierstrassConj, weierstrassNorm, pow_two]; ring
  · simp [weierstrassConj]; ring

lemma natDegree_weierstrassCubic {K : Type*} [Field K] (A B : K) :
    (weierstrassCubic A B).natDegree = 3 := by
  unfold weierstrassCubic
  have h1 : (C A * X + C B : Polynomial K).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans natDegree_mul_le (by simp)
  have h2 : (X ^ 3 : Polynomial K).natDegree = 3 := natDegree_X_pow 3
  have h3 : (X ^ 3 + C A * X + C B : Polynomial K) = X ^ 3 + (C A * X + C B) := by ring
  rw [h3, natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

lemma weierstrassCubic_ne_zero {K : Type*} [Field K] (A B : K) :
    weierstrassCubic A B ≠ 0 := by
  intro h
  have hdeg := natDegree_weierstrassCubic A B
  rw [h, natDegree_zero] at hdeg
  omega

/-- Over any field `K`, the norm `N(f) = p(x)^2 - (x^3 + A x + B) q(x)^2` of a nonzero
element `f ∈ WeierstrassCoordRing K A B` is nonzero (by degree parity: `deg(p^2)` is even
while `deg((x^3 + Ax + B) q^2)` is odd). -/
theorem weierstrassNorm_ne_zero {K : Type*} [Field K] {A B : K}
    {f : WeierstrassCoordRing K A B} (hf : f ≠ 0) :
    weierstrassNorm f ≠ 0 := by
  intro h0
  have heq : f.p ^ 2 = weierstrassCubic A B * f.q ^ 2 := sub_eq_zero.mp h0
  by_cases hq : f.q = 0
  · rw [hq, zero_pow (by norm_num), mul_zero] at heq
    have hp : f.p = 0 := eq_zero_of_pow_eq_zero heq
    apply hf
    exact WeierstrassCoordRing.ext hp hq
  · have hq2 : f.q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hc : weierstrassCubic A B ≠ 0 := weierstrassCubic_ne_zero A B
    have hdeg_lhs : (f.p ^ 2).natDegree = 2 * f.p.natDegree := by
      rw [natDegree_pow]
    have hdeg_rhs : (weierstrassCubic A B * f.q ^ 2).natDegree = 3 + 2 * f.q.natDegree := by
      rw [natDegree_mul hc hq2, natDegree_weierstrassCubic, natDegree_pow]
    have hdeg_eq : (f.p ^ 2).natDegree = (weierstrassCubic A B * f.q ^ 2).natDegree :=
      congrArg Polynomial.natDegree heq
    omega

/-- If `polarWeight f ≤ D`, then `(weierstrassNorm f).natDegree ≤ D`. -/
theorem natDegree_weierstrassNorm_le {K : Type*} [Field K] {A B : K}
    {f : WeierstrassCoordRing K A B} {D : ℕ}
    (hwt : WeierstrassCoordRing.polarWeight f ≤ D) :
    (weierstrassNorm f).natDegree ≤ D := by
  unfold WeierstrassCoordRing.polarWeight at hwt
  have hp_le : 2 * f.p.natDegree ≤ D := le_trans (le_max_left _ _) hwt
  have hq_le : (if f.q = 0 then 0 else 2 * f.q.natDegree + 3) ≤ D :=
    le_trans (le_max_right _ _) hwt
  unfold weierstrassNorm
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans natDegree_pow_le hp_le
  · by_cases hq : f.q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte] at hq_le
      have h1 : (weierstrassCubic A B * f.q ^ 2).natDegree ≤
          (weierstrassCubic A B).natDegree + (f.q ^ 2).natDegree := natDegree_mul_le
      have h2 : (weierstrassCubic A B).natDegree = 3 := natDegree_weierstrassCubic A B
      have h3 : (f.q ^ 2).natDegree ≤ 2 * f.q.natDegree := natDegree_pow_le
      omega

/-- Canonical `K`-algebra map `K[x] →ₐ[K] WeierstrassCoordRing K A B` sending `r ↦ ⟨r, 0⟩`. -/
def polyToWeierstrass {K : Type*} [Field K] (A B : K) :
    Polynomial K →ₐ[K] WeierstrassCoordRing K A B where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := by apply WeierstrassCoordRing.ext <;> simp
  map_zero' := rfl
  map_add' r s := by apply WeierstrassCoordRing.ext <;> simp
  commutes' _ := rfl

/-- When `f₁ = ⟨p₁, q₁⟩` has coprime components (`u * p₁ + v * q₁ = 1`), the quotient
`WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}` is a `K`-linear quotient of
`K[x] ⧸ Ideal.span {weierstrassNorm f₁}`, hence finite-dimensional of dimension
`≤ (weierstrassNorm f₁).natDegree`. -/
lemma elliptic_slice_coprime_dim_le {K : Type*} [Field K] {A B : K}
    {f₁ : WeierstrassCoordRing K A B} (hf₁ : f₁ ≠ 0)
    (u v : Polynomial K) (huv : u * f₁.p + v * f₁.q = 1) :
    Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) ∧
    Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) ≤
      (weierstrassNorm f₁).natDegree := by
  let N₁ : Polynomial K := weierstrassNorm f₁
  have hN₁ : N₁ ≠ 0 := weierstrassNorm_ne_zero hf₁
  let baseAlg : Polynomial K →ₐ[K] (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) :=
    (Ideal.Quotient.mkₐ K (Ideal.span {f₁})).comp (polyToWeierstrass A B)
  -- Descend `baseAlg` along `Ideal.span {N₁}` to a `K`-algebra hom `ψAlg`.
  have hker : ∀ a ∈ Ideal.span {N₁}, baseAlg a = 0 := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk (Ideal.span {f₁}) ⟨N₁ * r, 0⟩ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨weierstrassConj f₁ * ⟨r, 0⟩, ?_⟩
    rw [← mul_assoc, mul_weierstrassConj]
    apply WeierstrassCoordRing.ext <;> simp [N₁]
  let ψAlg : (Polynomial K ⧸ Ideal.span {N₁}) →ₐ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) :=
    Ideal.Quotient.liftₐ (Ideal.span {N₁}) baseAlg hker
  let ψ : (Polynomial K ⧸ Ideal.span {N₁}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) := ψAlg.toLinearMap
  -- Show `ψ` is surjective using `⟨v, u⟩ * f₁ = ⟨h, 1⟩`, which eliminates `y` modulo `f₁`.
  have hsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    let h : Polynomial K := v * f₁.p + weierstrassCubic A B * u * f₁.q
    have helim : (⟨v, u⟩ : WeierstrassCoordRing K A B) * f₁ = ⟨h, 1⟩ := by
      apply WeierstrassCoordRing.ext
      · simp [h]
      · simp only [WeierstrassCoordRing.mul_q]
        linear_combination huv
    refine ⟨Ideal.Quotient.mk (Ideal.span {N₁}) (w.p - w.q * h), ?_⟩
    change Ideal.Quotient.mk (Ideal.span {f₁}) ⟨w.p - w.q * h, 0⟩ =
      Ideal.Quotient.mk (Ideal.span {f₁}) w
    rw [Ideal.Quotient.eq]
    have hdiff : (⟨w.p - w.q * h, 0⟩ : WeierstrassCoordRing K A B) - w =
        -(⟨w.q, 0⟩ * (⟨v, u⟩ * f₁)) := by
      rw [helim]
      apply WeierstrassCoordRing.ext <;> simp
    rw [hdiff]
    refine Submodule.neg_mem _ ?_
    rw [← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f₁))
  have _ : Module.Finite K (Polynomial K ⧸ Ideal.span {N₁}) := poly_quotient_finite hN₁
  have hfin : Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) :=
    Module.Finite.of_surjective ψ hsurj
  have hdim : Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) ≤ N₁.natDegree :=
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans (poly_quotient_finrank_le hN₁)
  exact ⟨hfin, hdim⟩

/-- For any nonzero `g ∈ K[x]`, `WeierstrassCoordRing K A B ⧸ Ideal.span {⟨g, 0⟩}` is
a `K`-linear quotient of `(K[x] ⧸ (g)) × (K[x] ⧸ (g))`, hence finite-dimensional of
dimension `≤ 2 * g.natDegree`. -/
lemma elliptic_slice_base_dim_le {K : Type*} [Field K] {A B : K}
    {g : Polynomial K} (hg : g ≠ 0) :
    Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {(⟨g, 0⟩ : WeierstrassCoordRing K A B)}) ∧
    Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {(⟨g, 0⟩ : WeierstrassCoordRing K A B)}) ≤
      2 * g.natDegree := by
  let gW : WeierstrassCoordRing K A B := ⟨g, 0⟩
  let leftAlg : Polynomial K →ₐ[K] (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    (Ideal.Quotient.mkₐ K (Ideal.span {gW})).comp (polyToWeierstrass A B)
  have hleft_ker : ∀ a ∈ Ideal.span {g}, leftAlg a = 0 := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk (Ideal.span {gW}) ⟨g * r, 0⟩ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨⟨r, 0⟩, ?_⟩
    apply WeierstrassCoordRing.ext <;> simp [gW]
  let leftMap : (Polynomial K ⧸ Ideal.span {g}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    (Ideal.Quotient.liftₐ (Ideal.span {g}) leftAlg hleft_ker).toLinearMap
  let yMul : (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {gW}) (WeierstrassCoordRing.yGen A B))
  let rightMap : (Polynomial K ⧸ Ideal.span {g}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    yMul.comp leftMap
  let pairMap : ((Polynomial K ⧸ Ideal.span {g}) × (Polynomial K ⧸ Ideal.span {g})) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    leftMap.coprod rightMap
  have hsurj : Function.Surjective pairMap := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(Ideal.Quotient.mk (Ideal.span {g}) w.p, Ideal.Quotient.mk (Ideal.span {g}) w.q), ?_⟩
    change Ideal.Quotient.mk (Ideal.span {gW}) ⟨w.p, 0⟩ +
      Ideal.Quotient.mk (Ideal.span {gW}) (WeierstrassCoordRing.yGen A B) *
        Ideal.Quotient.mk (Ideal.span {gW}) ⟨w.q, 0⟩ =
      Ideal.Quotient.mk (Ideal.span {gW}) w
    rw [← map_mul, ← map_add]
    congr 1
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
  have _ : Module.Finite K (Polynomial K ⧸ Ideal.span {g}) := poly_quotient_finite hg
  have hfin : Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    Module.Finite.of_surjective pairMap hsurj
  have hdim : Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) ≤
      2 * g.natDegree := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_prod] at h1
    have h2 := poly_quotient_finrank_le hg
    omega
  exact ⟨hfin, hdim⟩

/-- **Elliptic-Slice Degree Bound (exact norm-degree form):**
For any field `K` and any nonzero `f ∈ WeierstrassCoordRing K A B`, the quotient
`WeierstrassCoordRing K A B ⧸ Ideal.span {f}` is finite-dimensional over `K` with
`finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) ≤ (weierstrassNorm f).natDegree`. -/
theorem elliptic_slice_dim_le_norm_deg {K : Type*} [Field K] {A B : K}
    {f : WeierstrassCoordRing K A B} (hf : f ≠ 0) :
    Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) ∧
    Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) ≤
      (weierstrassNorm f).natDegree := by
  -- Extract `g = gcd(f.p, f.q)` and opaque-bind it so `simp`/`whnf` never unfolds `gcd`.
  obtain ⟨g, p₁, q₁, u, v, hg, hp₁, hq₁, huv⟩ :
      ∃ (g p₁ q₁ u v : Polynomial K),
        g ≠ 0 ∧ f.p = g * p₁ ∧ f.q = g * q₁ ∧ u * p₁ + v * q₁ = 1 := by
    have hg0 : EuclideanDomain.gcd f.p f.q ≠ 0 := by
      intro h0
      have hp0 : f.p = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f.p f.q)
      have hq0 : f.q = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f.p f.q)
      exact hf (WeierstrassCoordRing.ext hp0 hq0)
    obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left f.p f.q
    obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right f.p f.q
    refine ⟨EuclideanDomain.gcd f.p f.q, p₁, q₁,
      EuclideanDomain.gcdA f.p f.q, EuclideanDomain.gcdB f.p f.q,
      hg0, hp₁, hq₁, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f.p f.q
    have hmul : EuclideanDomain.gcd f.p f.q *
        (EuclideanDomain.gcdA f.p f.q * p₁ + EuclideanDomain.gcdB f.p f.q * q₁) =
        EuclideanDomain.gcd f.p f.q * 1 := by
      calc EuclideanDomain.gcd f.p f.q *
            (EuclideanDomain.gcdA f.p f.q * p₁ + EuclideanDomain.gcdB f.p f.q * q₁)
          = (EuclideanDomain.gcd f.p f.q * p₁) * EuclideanDomain.gcdA f.p f.q +
            (EuclideanDomain.gcd f.p f.q * q₁) * EuclideanDomain.gcdB f.p f.q := by ring
        _ = f.p * EuclideanDomain.gcdA f.p f.q + f.q * EuclideanDomain.gcdB f.p f.q := by
            rw [← hp₁, ← hq₁]
        _ = EuclideanDomain.gcd f.p f.q := hbez.symm
        _ = EuclideanDomain.gcd f.p f.q * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hg0 hmul
  let f₁ : WeierstrassCoordRing K A B := ⟨p₁, q₁⟩
  let gW : WeierstrassCoordRing K A B := ⟨g, 0⟩
  have hf_fac : f = gW * f₁ := by
    apply WeierstrassCoordRing.ext
    · rw [WeierstrassCoordRing.mul_p]
      simp only [gW, f₁, mul_zero, zero_mul, add_zero]
      exact hp₁
    · rw [WeierstrassCoordRing.mul_q]
      simp only [gW, f₁, zero_mul, add_zero]
      exact hq₁
  have hf₁ : f₁ ≠ 0 := by
    intro h0; apply hf; rw [hf_fac, h0, mul_zero]
  -- Norm factorization `N(f) = g^2 * N(f₁)`.
  have hnorm_fac : weierstrassNorm f = g ^ 2 * weierstrassNorm f₁ := by
    unfold weierstrassNorm
    rw [hp₁, hq₁]
    change (g * p₁) ^ 2 - weierstrassCubic A B * (g * q₁) ^ 2 =
      g ^ 2 * (p₁ ^ 2 - weierstrassCubic A B * q₁ ^ 2)
    ring
  have hnorm_deg : (weierstrassNorm f).natDegree =
      2 * g.natDegree + (weierstrassNorm f₁).natDegree := by
    rw [hnorm_fac, natDegree_mul (pow_ne_zero 2 hg) (weierstrassNorm_ne_zero hf₁), natDegree_pow]
  obtain ⟨hfin_f₁, hdim_f₁⟩ := elliptic_slice_coprime_dim_le hf₁ u v huv
  obtain ⟨hfin_g, hdim_g⟩ := elliptic_slice_base_dim_le (A := A) (B := B) hg
  have _ : Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) := hfin_f₁
  have _ : Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) := hfin_g
  -- Exact sequence `R ⧸ (f₁) --(· gW)--> R ⧸ (f) --π--> R ⧸ (gW) --> 0`.
  have hle : Ideal.span {f} ≤ Ideal.span {gW} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨f₁, hf_fac⟩
  let πAlg : (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) →ₐ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) :=
    Ideal.Quotient.factorₐ K hle
  let π : (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) := πAlg.toLinearMap
  have hπ_surj : Function.Surjective π := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk (Ideal.span {f}) w, rfl⟩
  let mulG : WeierstrassCoordRing K A B →ₗ[K] (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.mkₐ K (Ideal.span {f})).toLinearMap.comp (LinearMap.mulLeft K gW)
  have hmulG_ker : (Ideal.span {f₁}).restrictScalars K ≤ LinearMap.ker mulG := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk (Ideal.span {f}) (gW * (f₁ * r)) = 0
    rw [← mul_assoc, ← hf_fac, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨r, rfl⟩
  let ι : (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) →ₗ[K]
      (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) :=
    Submodule.liftQ ((Ideal.span {f₁}).restrictScalars K) mulG hmulG_ker
  have hker_eq_range : LinearMap.ker π = LinearMap.range ι := by
    ext z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hw
      have hmem : w ∈ Ideal.span {gW} := by
        have h0 : Ideal.Quotient.mk (Ideal.span {gW}) w = 0 := hw
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨Ideal.Quotient.mk (Ideal.span {f₁}) r, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {f}) (gW * r) = Ideal.Quotient.mk (Ideal.span {f}) w
      rw [hr]
    · rintro ⟨u, hu⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
      have h1 : Ideal.Quotient.mk (Ideal.span {f}) (gW * r) = Ideal.Quotient.mk (Ideal.span {f}) w := hu
      rw [← h1]
      change Ideal.Quotient.mk (Ideal.span {gW}) (gW * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩
  -- Deduce finiteness and `finrank (R ⧸ (f)) ≤ finrank (R ⧸ (gW)) + finrank (R ⧸ (f₁))`.
  have _ : Module.Finite K (LinearMap.range ι) := Module.Finite.range ι
  have _ : Module.Finite K (LinearMap.ker π) := by rwa [hker_eq_range]
  have _ : Module.Finite K ((WeierstrassCoordRing K A B ⧸ Ideal.span {f}) ⧸ LinearMap.ker π) :=
    Module.Finite.equiv (π.quotKerEquivOfSurjective hπ_surj).symm
  have _ : Module.Finite K (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker π)
  have hrn : Module.finrank K (LinearMap.range π) + Module.finrank K (LinearMap.ker π) =
      Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f}) :=
    LinearMap.finrank_range_add_finrank_ker π
  have hrange_π : Module.finrank K (LinearMap.range π) =
      Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) := by
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top]
  have hker_le : Module.finrank K (LinearMap.ker π) ≤
      Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {f₁}) := by
    rw [hker_eq_range]
    exact LinearMap.finrank_range_le ι
  change Module.finrank K (WeierstrassCoordRing K A B ⧸ Ideal.span {gW}) ≤ 2 * g.natDegree at hdim_g
  refine ⟨inferInstance, ?_⟩
  omega

/-- **Elliptic-Slice Degree Bound (`k = 1` elliptic Bézout bound on `E°`):**
For any nonzero `f ∈ WeierstrassCoordRing ℂ A B` of polar weight `≤ D`,
1. `weierstrassNorm f ≠ 0` and `(weierstrassNorm f).natDegree ≤ D`,
2. `WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}` is finite-dimensional over `ℂ`, and
3. `Module.finrank ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) ≤ D`. -/
theorem elliptic_slice_dim_le {A B : ℂ} {f : WeierstrassCoordRing ℂ A B} {D : ℕ}
    (hf : f ≠ 0) (hwt : WeierstrassCoordRing.polarWeight f ≤ D) :
    weierstrassNorm f ≠ 0 ∧
    (weierstrassNorm f).natDegree ≤ D ∧
    Module.Finite ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) ∧
    Module.finrank ℂ (WeierstrassCoordRing ℂ A B ⧸ Ideal.span {f}) ≤ D := by
  obtain ⟨hfin, hdim⟩ := elliptic_slice_dim_le_norm_deg hf
  have hnorm_ne := weierstrassNorm_ne_zero hf
  have hnorm_le := natDegree_weierstrassNorm_le hwt
  exact ⟨hnorm_ne, hnorm_le, hfin, hdim.trans hnorm_le⟩

end EllipticSliceBound

end EllipticLog.WeightedBezout
