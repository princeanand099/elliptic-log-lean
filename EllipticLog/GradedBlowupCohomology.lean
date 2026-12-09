import EllipticLog.CechSerreVanishing
import EllipticLog.CechSurjectivityBridge
import EllipticLog.ReesBlowup
import EllipticLog.NefAmpleCore

/-!
# Segre Embedding & Graded Blow-up Cohomology (Theorem 4.6 Steps 3–4)

This file formalizes the Segre embedding, the weighted `O(k₀, 1)` Segre embedding, and the
graded blow-up cohomology surjectivity layer for Theorem 4.6 Steps 3–4 strictly on top of
Mathlib, `EllipticLog.CechSerreVanishing`, `EllipticLog.CechSurjectivityBridge`,
`EllipticLog.ReesBlowup`, and `EllipticLog.NefAmpleCore`:

## Main definitions
- `xDeg`, `yDeg`, `IsBihomogeneous`: bidegree decomposition and bihomogeneity on
  `K[X_0, ..., X_N, Y_0, ..., Y_M] = MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K`.
- `segreHom`: the Segre `K`-algebra homomorphism
  `MvPolynomial (Fin (N + 1) × Fin (M + 1)) K →ₐ[K] MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K`
  sending `Z_{i, j} ↦ X_i * Y_j`.
- `DegIndex N k₀`, `xMonomial`, `weightedSegreHom`: the weighted Segre / `O(k₀, 1)`-embedding
  `MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K →ₐ[K] MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K`
  sending `Z_{α, j} ↦ X^α * Y_j` for `|α| = k₀`.
- `gradedIdealPow`, `gradedQuotientPow`: graded `S`-module structures on `I ^ n` and `S ⧸ I ^ n`.
- `crtGradedHom`, `crtGradedHomInv`: homogeneous CRT isomorphism between
  `S ⧸ (⨅ i, I i ^ n)` and `∏ i, S ⧸ (I i ^ n)` for pairwise coprime homogeneous ideals.

## Main theorems
1. `segreHom_isBihomogeneous`: `segreHom` maps homogeneous polynomials of degree `d` to
   bihomogeneous polynomials of bidegree `(d, d)`.
2. `weightedSegreHom_isBihomogeneous`, `exists_weightedSegreHom_eq_monomial`, and
   `exists_weightedSegreHom_eq_of_isBihomogeneous`: `weightedSegreHom` maps degree-`n`
   homogeneous polynomials to bidegree `(n * k₀, n)` bihomogeneous polynomials, and every
   monomial (hence every bihomogeneous polynomial) of bidegree `(n * k₀, n)` lies in the
   image of degree-`n` homogeneous polynomials.
3. `surjective_deg_onto_quotient_of_H1_zero`: for any homogeneous ideal `I ⊆ S` and `n, d : ℕ`,
   if `H^1(ℙ^N, \widetilde{I^n}(d)) = 0`, then homogeneous degree-`d` polynomials `S_d` surject
   onto `CechH0 ((S ⧸ I^n)(d))`.
4. `surjective_poly_onto_finite_quotient`: combining (3), `CechSerreVanishing.serre_vanishing`,
   and `WeightedBlowupCore.piQuotient_pow_surjective`, for any finite family of pairwise coprime
   homogeneous ideals `I : Fin r → Ideal S` and `n : ℕ`, there exists `d₀ : ℕ` such that for all
   `d ≥ d₀`, homogeneous degree-`d` polynomials `S_d` surject simultaneously onto
   `∀ i : Fin r, CechH0 ((S ⧸ I_i^n)(d))`.
-/

noncomputable section

open scoped BigOperators
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.WeightedBlowupCore

namespace EllipticLog.GradedBlowupCohomology

universe u

/-! ### Section 1: Bihomogeneous Polynomials & Segre Ring Homomorphism (`segreHom`) -/

/-- The `X`-degree of a monomial exponent `e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ`. -/
def xDeg {N M : ℕ} (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) : ℕ :=
  ∑ i : Fin (N + 1), e (Sum.inl i)

/-- The `Y`-degree of a monomial exponent `e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ`. -/
def yDeg {N M : ℕ} (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) : ℕ :=
  ∑ j : Fin (M + 1), e (Sum.inr j)

@[simp]
lemma xDeg_zero {N M : ℕ} : xDeg (0 : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) = 0 := by
  simp [xDeg]

@[simp]
lemma yDeg_zero {N M : ℕ} : yDeg (0 : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) = 0 := by
  simp [yDeg]

@[simp]
lemma xDeg_add {N M : ℕ} (e₁ e₂ : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    xDeg (e₁ + e₂) = xDeg e₁ + xDeg e₂ := by
  simp [xDeg, Finset.sum_add_distrib]

@[simp]
lemma yDeg_add {N M : ℕ} (e₁ e₂ : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    yDeg (e₁ + e₂) = yDeg e₁ + yDeg e₂ := by
  simp [yDeg, Finset.sum_add_distrib]

@[simp]
lemma xDeg_single_inl {N M : ℕ} (i : Fin (N + 1)) (k : ℕ) :
    xDeg (Finsupp.single (Sum.inl i : Fin (N + 1) ⊕ Fin (M + 1)) k) = k := by
  unfold xDeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Finsupp.single_eq_of_ne (fun h => hi' (Sum.inl.inj h))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
lemma yDeg_single_inl {N M : ℕ} (i : Fin (N + 1)) (k : ℕ) :
    yDeg (Finsupp.single (Sum.inl i : Fin (N + 1) ⊕ Fin (M + 1)) k) = 0 := by
  unfold yDeg
  apply Finset.sum_eq_zero
  intro j _
  exact Finsupp.single_eq_of_ne (by simp)

@[simp]
lemma xDeg_single_inr {N M : ℕ} (j : Fin (M + 1)) (k : ℕ) :
    xDeg (Finsupp.single (Sum.inr j : Fin (N + 1) ⊕ Fin (M + 1)) k) = 0 := by
  unfold xDeg
  apply Finset.sum_eq_zero
  intro i _
  exact Finsupp.single_eq_of_ne (by simp)

@[simp]
lemma yDeg_single_inr {N M : ℕ} (j : Fin (M + 1)) (k : ℕ) :
    yDeg (Finsupp.single (Sum.inr j : Fin (N + 1) ⊕ Fin (M + 1)) k) = k := by
  unfold yDeg
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact Finsupp.single_eq_of_ne (fun h => hj' (Sum.inr.inj h))
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
lemma mapDomain_inl_apply_inl {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) (i : Fin (N + 1)) :
    (α.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1))) (Sum.inl i) = α i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Finsupp.single_eq_of_ne (fun h => hi' (Sum.inl.inj h).symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
lemma mapDomain_inl_apply_inr {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) (j : Fin (M + 1)) :
    (α.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1))) (Sum.inr j) = 0 := by
  exact Finsupp.mapDomain_of_notMem_range α (Sum.inr j) (by simp)

@[simp]
lemma mapDomain_inr_apply_inl {N M : ℕ} (β : Fin (M + 1) →₀ ℕ) (i : Fin (N + 1)) :
    (β.mapDomain (Sum.inr : Fin (M + 1) → Fin (N + 1) ⊕ Fin (M + 1))) (Sum.inl i) = 0 := by
  exact Finsupp.mapDomain_of_notMem_range β (Sum.inl i) (by simp)

@[simp]
lemma mapDomain_inr_apply_inr {N M : ℕ} (β : Fin (M + 1) →₀ ℕ) (j : Fin (M + 1)) :
    (β.mapDomain (Sum.inr : Fin (M + 1) → Fin (N + 1) ⊕ Fin (M + 1))) (Sum.inr j) = β j := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    exact Finsupp.single_eq_of_ne (fun h => hj' (Sum.inr.inj h).symm)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
lemma xDeg_mapDomain_inl {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) :
    xDeg (α.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1))) = α.degree := by
  unfold xDeg
  rw [Finsupp.degree_eq_sum]
  refine Finset.sum_congr rfl fun i _ => mapDomain_inl_apply_inl α i

@[simp]
lemma yDeg_mapDomain_inl {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) :
    yDeg (α.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1))) = 0 := by
  unfold yDeg
  apply Finset.sum_eq_zero
  intro j _
  exact mapDomain_inl_apply_inr α j

@[simp]
lemma xDeg_mapDomain_inr {N M : ℕ} (β : Fin (M + 1) →₀ ℕ) :
    xDeg (β.mapDomain (Sum.inr : Fin (M + 1) → Fin (N + 1) ⊕ Fin (M + 1))) = 0 := by
  unfold xDeg
  apply Finset.sum_eq_zero
  intro i _
  exact mapDomain_inr_apply_inl β i

@[simp]
lemma yDeg_mapDomain_inr {N M : ℕ} (β : Fin (M + 1) →₀ ℕ) :
    yDeg (β.mapDomain (Sum.inr : Fin (M + 1) → Fin (N + 1) ⊕ Fin (M + 1))) = β.degree := by
  unfold yDeg
  rw [Finsupp.degree_eq_sum]
  refine Finset.sum_congr rfl fun j _ => mapDomain_inr_apply_inr β j

lemma xDeg_add_yDeg {N M : ℕ} (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    xDeg e + yDeg e = e.degree := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  rfl

/-- A polynomial `F ∈ K[X_0, ..., X_N, Y_0, ..., Y_M]` is bihomogeneous of bidegree `(d₁, d₂)`
if every monomial with nonzero coefficient in `F` has `X`-degree `d₁` and `Y`-degree `d₂`. -/
def IsBihomogeneous {K : Type u} [Field K] {N M : ℕ}
    (F : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) (d₁ d₂ : ℕ) : Prop :=
  ∀ ⦃e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ⦄, F.coeff e ≠ 0 → xDeg e = d₁ ∧ yDeg e = d₂

namespace IsBihomogeneous

variable {K : Type u} [Field K] {N M : ℕ}

lemma zero (d₁ d₂ : ℕ) :
    IsBihomogeneous (0 : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) d₁ d₂ := by
  intro e he
  simp at he

lemma C (c : K) :
    IsBihomogeneous (MvPolynomial.C c : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) 0 0 := by
  intro e he
  rw [MvPolynomial.coeff_C] at he
  split_ifs at he with h0
  · subst h0; simp
  · exact absurd rfl he

lemma one :
    IsBihomogeneous (1 : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) 0 0 := by
  simpa using C (K := K) (N := N) (M := M) (1 : K)

lemma monomial {e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ} {c : K} {d₁ d₂ : ℕ}
    (hx : xDeg e = d₁) (hy : yDeg e = d₂) :
    IsBihomogeneous (MvPolynomial.monomial e c) d₁ d₂ := by
  intro e' he'
  rw [MvPolynomial.coeff_monomial] at he'
  split_ifs at he' with h
  · subst h; exact ⟨hx, hy⟩
  · exact absurd rfl he'

lemma X_inl (i : Fin (N + 1)) :
    IsBihomogeneous (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K)
      1 0 := by
  rw [MvPolynomial.X]
  exact monomial (xDeg_single_inl i 1) (yDeg_single_inl i 1)

lemma X_inr (j : Fin (M + 1)) :
    IsBihomogeneous (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K)
      0 1 := by
  rw [MvPolynomial.X]
  exact monomial (xDeg_single_inr j 1) (yDeg_single_inr j 1)

lemma add {F G : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K} {d₁ d₂ : ℕ}
    (hF : IsBihomogeneous F d₁ d₂) (hG : IsBihomogeneous G d₁ d₂) :
    IsBihomogeneous (F + G) d₁ d₂ := by
  intro e he
  have hadd : (F + G).coeff e = F.coeff e + G.coeff e := rfl
  rw [hadd] at he
  by_cases h1 : F.coeff e = 0
  · rw [h1, zero_add] at he
    exact hG he
  · exact hF h1

lemma mul {F G : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K} {d₁ d₂ d₁' d₂' : ℕ}
    (hF : IsBihomogeneous F d₁ d₂) (hG : IsBihomogeneous G d₁' d₂') :
    IsBihomogeneous (F * G) (d₁ + d₁') (d₂ + d₂') := by
  intro e he
  rw [MvPolynomial.coeff_mul] at he
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hadd : p.1 + p.2 = e := Finset.mem_antidiagonal.mp hp
  have h1 : F.coeff p.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : G.coeff p.2 ≠ 0 := right_ne_zero_of_mul hne
  rcases hF h1 with ⟨hx1, hy1⟩
  rcases hG h2 with ⟨hx2, hy2⟩
  rw [← hadd, xDeg_add, yDeg_add, hx1, hx2, hy1, hy2]
  exact ⟨rfl, rfl⟩

lemma C_mul (c : K) {F : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K} {d₁ d₂ : ℕ}
    (hF : IsBihomogeneous F d₁ d₂) :
    IsBihomogeneous (MvPolynomial.C c * F) d₁ d₂ := by
  simpa using (C (K := K) (N := N) (M := M) c).mul hF

lemma sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K)
    {d₁ d₂ : ℕ} (hf : ∀ i ∈ s, IsBihomogeneous (f i) d₁ d₂) :
    IsBihomogeneous (∑ i ∈ s, f i) d₁ d₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (K := K) (N := N) (M := M) d₁ d₂
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K)
    (d₁ d₂ : ι → ℕ) (hf : ∀ i ∈ s, IsBihomogeneous (f i) (d₁ i) (d₂ i)) :
    IsBihomogeneous (∏ i ∈ s, f i) (∑ i ∈ s, d₁ i) (∑ i ∈ s, d₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (K := K) (N := N) (M := M)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma pow {F : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K} {d₁ d₂ : ℕ}
    (hF : IsBihomogeneous F d₁ d₂) (k : ℕ) :
    IsBihomogeneous (F ^ k) (k * d₁) (k * d₂) := by
  induction k with
  | zero => simpa using one (K := K) (N := N) (M := M)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hF

lemma isHomogeneous {F : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K} {d₁ d₂ : ℕ}
    (hF : IsBihomogeneous F d₁ d₂) :
    F.IsHomogeneous (d₁ + d₂) := by
  intro e he
  rcases hF he with ⟨hx, hy⟩
  rw [Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  change e.degree = d₁ + d₂
  rw [← xDeg_add_yDeg, hx, hy]

end IsBihomogeneous

/-- **Required Definition 1 (Segre Ring Homomorphism):**
The Segre `K`-algebra homomorphism `K[Z_{i,j}] →ₐ[K] K[X_0, ..., X_N, Y_0, ..., Y_M]`
sending `Z_{i, j} ↦ X_i * Y_j`. -/
def segreHom (K : Type u) [Field K] (N M : ℕ) :
    MvPolynomial (Fin (N + 1) × Fin (M + 1)) K →ₐ[K]
      MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K :=
  MvPolynomial.aeval fun p : Fin (N + 1) × Fin (M + 1) =>
    (MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) *
      MvPolynomial.X (Sum.inr p.2)

@[simp]
lemma segreHom_X (K : Type u) [Field K] {N M : ℕ} (i : Fin (N + 1)) (j : Fin (M + 1)) :
    segreHom K N M (MvPolynomial.X (i, j)) =
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) := by
  simp [segreHom]

/-- **Required Theorem 1 (`segreHom_isBihomogeneous`):**
The Segre homomorphism maps homogeneous polynomials of degree `d` to bihomogeneous
polynomials of bidegree `(d, d)`. -/
theorem segreHom_isBihomogeneous {K : Type u} [Field K] {N M d : ℕ}
    {P : MvPolynomial (Fin (N + 1) × Fin (M + 1)) K}
    (hP : P.IsHomogeneous d) :
    IsBihomogeneous (segreHom K N M P) d d := by
  rw [P.as_sum, map_sum]
  apply IsBihomogeneous.sum
  intro α hα
  have hdeg : ∑ p ∈ α.support, α p = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  have hC : segreHom K N M (MvPolynomial.C (P.coeff α)) = MvPolynomial.C (P.coeff α) := by
    simp [MvPolynomial.algebraMap_eq]
  rw [hC]
  apply IsBihomogeneous.C_mul
  have hprod : IsBihomogeneous
      (∏ p ∈ α.support, segreHom K N M (MvPolynomial.X p ^ α p))
      (∑ p ∈ α.support, α p) (∑ p ∈ α.support, α p) := by
    apply IsBihomogeneous.prod
    intro p _
    rw [map_pow, segreHom_X]
    have h11 : IsBihomogeneous
        ((MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K) *
          MvPolynomial.X (Sum.inr p.2)) 1 1 := by
      simpa using (IsBihomogeneous.X_inl (K := K) (M := M) p.1).mul
        (IsBihomogeneous.X_inr (K := K) (N := N) p.2)
    simpa using h11.pow (α p)
  rwa [hdeg] at hprod

/-! ### Section 2: Weighted Segre / `O(k₀, 1)` Embedding (`weightedSegreHom`) -/

/-- Multi-indices `α : Fin (N + 1) →₀ ℕ` of total degree `|α| = k₀`. -/
abbrev DegIndex (N k₀ : ℕ) := { α : Fin (N + 1) →₀ ℕ // α.degree = k₀ }

/-- The `X`-monomial `X^α` in `K[X_0, ..., X_N, Y_0, ..., Y_M]`. -/
def xMonomial (K : Type u) [Field K] {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) :
    MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K :=
  MvPolynomial.monomial (α.mapDomain Sum.inl) (1 : K)

lemma xMonomial_isBihomogeneous (K : Type u) [Field K] {N M : ℕ} (α : Fin (N + 1) →₀ ℕ) :
    IsBihomogeneous (xMonomial (M := M) K α) α.degree 0 :=
  IsBihomogeneous.monomial (xDeg_mapDomain_inl α) (yDeg_mapDomain_inl α)

/-- **Required Definition 2 (Weighted Segre / `O(k₀, 1)` Embedding):**
For any `k₀ : ℕ`, the `O(k₀, 1)`-embedding `K[Z_{α, j}] →ₐ[K] K[X_0, ..., X_N, Y_0, ..., Y_M]`
sending `Z_{α, j} ↦ X^α * Y_j` where `|α| = k₀`. -/
def weightedSegreHom (K : Type u) [Field K] (N M k₀ : ℕ) :
    MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K →ₐ[K]
      MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K :=
  MvPolynomial.aeval fun p : DegIndex N k₀ × Fin (M + 1) =>
    xMonomial K p.1.1 * MvPolynomial.X (Sum.inr p.2)

@[simp]
lemma weightedSegreHom_X (K : Type u) [Field K] {N M k₀ : ℕ}
    (α : DegIndex N k₀) (j : Fin (M + 1)) :
    weightedSegreHom K N M k₀ (MvPolynomial.X (α, j)) =
      xMonomial K α.1 * MvPolynomial.X (Sum.inr j) := by
  simp [weightedSegreHom]

/-- `weightedSegreHom` maps homogeneous polynomials of degree `n` to bihomogeneous polynomials
of bidegree `(n * k₀, n)`. -/
theorem weightedSegreHom_isBihomogeneous {K : Type u} [Field K] {N M k₀ n : ℕ}
    {P : MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K}
    (hP : P.IsHomogeneous n) :
    IsBihomogeneous (weightedSegreHom K N M k₀ P) (n * k₀) n := by
  rw [P.as_sum, map_sum]
  apply IsBihomogeneous.sum
  intro γ hγ
  have hdeg : ∑ p ∈ γ.support, γ p = n := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hγ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  have hC : weightedSegreHom K N M k₀ (MvPolynomial.C (P.coeff γ)) = MvPolynomial.C (P.coeff γ) := by
    simp [MvPolynomial.algebraMap_eq]
  rw [hC]
  apply IsBihomogeneous.C_mul
  have hprod : IsBihomogeneous
      (∏ p ∈ γ.support, weightedSegreHom K N M k₀ (MvPolynomial.X p ^ γ p))
      (∑ p ∈ γ.support, γ p * k₀) (∑ p ∈ γ.support, γ p) := by
    apply IsBihomogeneous.prod
    intro p _
    rw [map_pow, weightedSegreHom_X]
    have hgen : IsBihomogeneous
        (xMonomial (M := M) K p.1.1 * MvPolynomial.X (Sum.inr p.2)) k₀ 1 := by
      have hx := xMonomial_isBihomogeneous (M := M) K p.1.1
      rw [p.1.2] at hx
      simpa using hx.mul (IsBihomogeneous.X_inr (K := K) (N := N) p.2)
    simpa using hgen.pow (γ p)
  rw [← Finset.sum_mul, hdeg] at hprod
  exact hprod

/-- Splitting a multi-index of degree `a + b` into a sum of multi-indices of degrees `a` and `b`. -/
lemma exists_add_of_degree_eq {N a b : ℕ} (α : Fin (N + 1) →₀ ℕ) (h : α.degree = a + b) :
    ∃ α₁ α₂ : Fin (N + 1) →₀ ℕ, α₁.degree = a ∧ α₂.degree = b ∧ α₁ + α₂ = α := by
  induction a generalizing α with
  | zero =>
    exact ⟨0, α, by simp, by simpa using h, zero_add α⟩
  | succ a ih =>
    have hpos : 0 < ∑ i : Fin (N + 1), α i := by
      rw [← Finsupp.degree_eq_sum, h]
      omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    let α' : Fin (N + 1) →₀ ℕ := α - Finsupp.single i 1
    have hsplit : α' + Finsupp.single i 1 = α := by
      ext j
      simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hji]
        omega
    have hsingle : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = 1 := by
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact Finsupp.single_eq_of_ne hji
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    have hdeg' : α'.degree = a + b := by
      have hsum : α'.degree + (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = α.degree := by
        rw [← hsplit, map_add]
      omega
    rcases ih α' hdeg' with ⟨α₁', α₂, h1, h2, hadd⟩
    refine ⟨α₁' + Finsupp.single i 1, α₂, ?_, h2, ?_⟩
    · rw [map_add, h1, hsingle]
    · rw [add_right_comm, hadd, hsplit]

/-- **Required Theorem 2a (`exists_weightedSegreHom_eq_monomial`):**
For any `k₀ : ℕ` (in particular `1 ≤ k₀`), any `n : ℕ`, and any monomial `c * X^α * Y^β` of
bidegree `(n * k₀, n)`, there exists a homogeneous polynomial `P` of degree `n` in
`K[Z_{α, j}]` whose image under `weightedSegreHom` is that monomial. -/
theorem exists_weightedSegreHom_eq_monomial {K : Type u} [Field K] {N M k₀ : ℕ}
    (_hk₀ : 1 ≤ k₀) (n : ℕ) (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) (c : K)
    (hx : xDeg e = n * k₀) (hy : yDeg e = n) :
    ∃ P : MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K,
      P.IsHomogeneous n ∧ weightedSegreHom K N M k₀ P = MvPolynomial.monomial e c := by
  induction n generalizing e with
  | zero =>
    have he : e = 0 := by
      ext v
      cases v with
      | inl i =>
        have hsum : ∑ i' : Fin (N + 1), e (Sum.inl i') = 0 := by simpa [xDeg] using hx
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      | inr j =>
        have hsum : ∑ j' : Fin (M + 1), e (Sum.inr j') = 0 := by simpa [yDeg] using hy
        exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    subst he
    refine ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, ?_⟩
    rw [MvPolynomial.monomial_zero']
    simp [MvPolynomial.algebraMap_eq]
  | succ n ih =>
    have hy_pos : 0 < ∑ j : Fin (M + 1), e (Sum.inr j) := by
      change 0 < yDeg e
      omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hy_pos)
    let αx : Fin (N + 1) →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun i => e (Sum.inl i)) (fun _ _ => Finset.mem_univ _)
    have hαx_deg : αx.degree = k₀ + n * k₀ := by
      rw [Finsupp.degree_eq_sum]
      have h1 : ∑ i : Fin (N + 1), αx i = xDeg e := by
        simp [αx, xDeg]
      rw [h1, hx, Nat.succ_mul]
      ring
    rcases exists_add_of_degree_eq αx hαx_deg with ⟨α₁, α₂, hα₁, hα₂, hα_add⟩
    let βy : Fin (M + 1) →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun j' => e (Sum.inr j')) (fun _ _ => Finset.mem_univ _)
    let β₂ : Fin (M + 1) →₀ ℕ := βy - Finsupp.single j 1
    let e' : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ :=
      α₂.mapDomain Sum.inl + β₂.mapDomain Sum.inr
    have he_split : α₁.mapDomain Sum.inl + Finsupp.single (Sum.inr j) 1 + e' = e := by
      ext v
      cases v with
      | inl i =>
        have hsin : (Finsupp.single (Sum.inr j : Fin (N + 1) ⊕ Fin (M + 1)) 1) (Sum.inl i) = 0 :=
          Finsupp.single_eq_of_ne (by simp)
        simp only [e', Finsupp.coe_add, Pi.add_apply, mapDomain_inl_apply_inl,
          mapDomain_inr_apply_inl, hsin, add_zero]
        have hi := congrFun (congrArg DFunLike.coe hα_add) i
        simpa [αx] using hi
      | inr j' =>
        simp only [e', Finsupp.coe_add, Pi.add_apply, mapDomain_inl_apply_inr,
          mapDomain_inr_apply_inr, zero_add]
        have hβ : β₂ j' = e (Sum.inr j') - (Finsupp.single j 1) j' := rfl
        rw [hβ]
        by_cases hjj : j' = j
        · subst hjj
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne (fun h => hjj (Sum.inr.inj h)),
            Finsupp.single_eq_of_ne hjj]
          omega
    have hx' : xDeg e' = n * k₀ := by
      simp [e', hα₂]
    have hy' : yDeg e' = n := by
      have htot := congrArg yDeg he_split
      simp only [yDeg_add, yDeg_mapDomain_inl, yDeg_single_inr, zero_add] at htot
      omega
    rcases ih e' hx' hy' with ⟨P', hP'_hom, hP'_eq⟩
    let v : DegIndex N k₀ × Fin (M + 1) := (⟨α₁, hα₁⟩, j)
    have hXhom : (MvPolynomial.X v : MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X K v
    have hmul_hom : (MvPolynomial.X v * P').IsHomogeneous (n + 1) := by
      have h1 := hXhom.mul hP'_hom
      rwa [Nat.add_comm 1 n] at h1
    refine ⟨MvPolynomial.X v * P', hmul_hom, ?_⟩
    calc
      weightedSegreHom K N M k₀ (MvPolynomial.X v * P')
          = (xMonomial (M := M) K α₁ * MvPolynomial.X (Sum.inr j)) *
              MvPolynomial.monomial e' c := by
            rw [map_mul, weightedSegreHom_X, hP'_eq]
      _ = MvPolynomial.monomial (α₁.mapDomain Sum.inl + Finsupp.single (Sum.inr j) 1) (1 : K) *
            MvPolynomial.monomial e' c := by
            rw [xMonomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      _ = MvPolynomial.monomial e c := by
            rw [MvPolynomial.monomial_mul_monomial, one_mul, he_split]

/-- **Required Theorem 2b (`exists_weightedSegreHom_eq_of_isBihomogeneous`):**
Every bihomogeneous polynomial of bidegree `(n * k₀, n)` lies in the image of degree-`n`
homogeneous polynomials under `weightedSegreHom K N M k₀`. -/
theorem exists_weightedSegreHom_eq_of_isBihomogeneous {K : Type u} [Field K] {N M k₀ n : ℕ}
    (hk₀ : 1 ≤ k₀) {F : MvPolynomial (Fin (N + 1) ⊕ Fin (M + 1)) K}
    (hF : IsBihomogeneous F (n * k₀) n) :
    ∃ P : MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K,
      P.IsHomogeneous n ∧ weightedSegreHom K N M k₀ P = F := by
  classical
  have hterm : ∀ e ∈ F.support,
      ∃ P : MvPolynomial (DegIndex N k₀ × Fin (M + 1)) K,
        P.IsHomogeneous n ∧ weightedSegreHom K N M k₀ P = MvPolynomial.monomial e (F.coeff e) := by
    intro e he
    rcases hF (MvPolynomial.mem_support_iff.mp he) with ⟨hx, hy⟩
    exact exists_weightedSegreHom_eq_monomial hk₀ n e (F.coeff e) hx hy
  choose P hP_hom hP_eq using hterm
  refine ⟨∑ e ∈ F.support.attach, P e.1 e.2, ?_, ?_⟩
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun e _ => hP_hom e.1 e.2)
  · rw [map_sum]
    conv_rhs => rw [F.as_sum, ← Finset.sum_attach F.support]
    refine Finset.sum_congr rfl fun e _ => hP_eq e.1 e.2

/-- Every monomial of bidegree `(d, d)` lies in the image of degree-`d` homogeneous polynomials
under `segreHom K N M`. -/
theorem exists_segreHom_eq_monomial {K : Type u} [Field K] {N M : ℕ} (d : ℕ)
    (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) (c : K)
    (hx : xDeg e = d) (hy : yDeg e = d) :
    ∃ P : MvPolynomial (Fin (N + 1) × Fin (M + 1)) K,
      P.IsHomogeneous d ∧ segreHom K N M P = MvPolynomial.monomial e c := by
  have hx1 : xDeg e = d * 1 := by simpa using hx
  rcases exists_weightedSegreHom_eq_monomial (K := K) (N := N) (M := M) (k₀ := 1)
    le_rfl d e c hx1 hy with ⟨Q, hQ_hom, hQ_eq⟩
  have hsingle : ∀ α : DegIndex N 1, ∃ i : Fin (N + 1), α.1 = Finsupp.single i 1 := by
    intro α
    have hpos : 0 < ∑ i : Fin (N + 1), α.1 i := by
      rw [← Finsupp.degree_eq_sum, α.2]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    refine ⟨i, ?_⟩
    have hsum : ∑ i' : Fin (N + 1), α.1 i' = 1 := by rw [← Finsupp.degree_eq_sum, α.2]
    have hle : α.1 i ≤ 1 := by
      have := Finset.single_le_sum (f := fun i' => α.1 i') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    have hi1 : α.1 i = 1 := by omega
    ext i'
    by_cases h : i' = i
    · subst h; simp [hi1]
    · rw [Finsupp.single_eq_of_ne h]
      have hpair : α.1 i + α.1 i' ≤ ∑ k : Fin (N + 1), α.1 k := by
        have hsub : ({i, i'} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => α.1 k) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm h)] at hsum_le
        exact hsum_le
      omega
  choose idx hidx using hsingle
  let f : DegIndex N 1 × Fin (M + 1) → Fin (N + 1) × Fin (M + 1) := fun p => (idx p.1, p.2)
  let φ : MvPolynomial (DegIndex N 1 × Fin (M + 1)) K →ₐ[K]
      MvPolynomial (Fin (N + 1) × Fin (M + 1)) K :=
    MvPolynomial.rename f
  refine ⟨φ Q, ?_, ?_⟩
  · rw [Q.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro γ hγ
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hγd : (γ.sum fun _ k => k) = d := by
      have h1 := hQ_hom (MvPolynomial.mem_support_iff.mp hγ)
      simpa [Finsupp.weight_apply] using h1
    change ((Finsupp.mapDomain f γ).sum fun _ k => k) = d
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hγd
  · rw [← hQ_eq]
    have hcomp : (segreHom K N M).comp φ = weightedSegreHom K N M 1 := by
      apply MvPolynomial.algHom_ext
      rintro ⟨α, j⟩
      simp only [AlgHom.comp_apply, φ, f, MvPolynomial.rename_X, segreHom_X, weightedSegreHom_X]
      congr 1
      rw [xMonomial, hidx α, Finsupp.mapDomain_single]
      rfl
    exact AlgHom.congr_fun hcomp Q

/-! ### Section 3: Graded Ideal Twist & `H^1 = 0 → H^0` Surjectivity onto `S ⧸ I^n` -/

/-- The graded `S`-module structure on `I ^ n` for a homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]`. -/
abbrev gradedIdealPow {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    GradedSModule K N :=
  gradedSubmodule (GradedSModule.polyModule K N) (I ^ n) (isGradedSubmodule_pow I hI n)

/-- The graded `S`-module structure on `S ⧸ (I ^ n)` for a homogeneous ideal `I`. -/
abbrev gradedQuotientPow {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    GradedSModule K N :=
  gradedQuotient (GradedSModule.polyModule K N) (I ^ n) (isGradedSubmodule_pow I hI n)

/-- General `H^1 = 0 → H^0` surjectivity onto `S ⧸ J` for any homogeneous ideal `J ⊆ S`:
if `H^1(ℙ^N, \widetilde{J}(d)) = 0`, then homogeneous degree-`d` polynomials `S_d` surject onto
`CechH0 ((S ⧸ J)(d))`. -/
theorem surjective_deg_onto_ideal_quotient_of_H1_zero {K : Type u} [Field K] {N : ℕ}
    (J : Ideal (PolyRing K N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule K N) J)
    (d : ℕ)
    (hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule K N) J hJ) (d : ℤ)))) :
    Function.Surjective
      ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) J hJ).twist (d : ℤ))).comp
        (polyDegToCechH0 K N d)) := by
  have hH0 : Function.Surjective
      (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) J hJ).twist (d : ℤ))) :=
    cechH0_surjective_of_cechH1_subsingleton
      ((gradedSubmoduleIncl (GradedSModule.polyModule K N) J hJ).twist (d : ℤ))
      ((gradedQuotientMk (GradedSModule.polyModule K N) J hJ).twist (d : ℤ))
      Subtype.val_injective
      (Submodule.Quotient.mk_surjective J)
      (fun p => by
        constructor
        · intro hp
          have hp' : p ∈ J := (Submodule.Quotient.mk_eq_zero J).mp hp
          exact ⟨⟨p, hp'⟩, rfl⟩
        · rintro ⟨⟨p', hp'⟩, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero J).mpr hp')
      hH1
  exact hH0.comp (poly_deg_surjects_cechH0 K N d)

/-- **Required Theorem 3 (`surjective_deg_onto_quotient_of_H1_zero`):**
For any homogeneous ideal `I` of `S = MvPolynomial (Fin (N + 1)) K` and any `n, d : ℕ`,
if `Subsingleton (CechH 1 (GradedSModule.twist (gradedIdealPow I hI n) (d : ℤ)))`
(i.e. `H^1(ℙ^N, \widetilde{I^n}(d)) = 0`), then the canonical map from homogeneous degree-`d`
polynomials `S_d` to `CechH0 ((S ⧸ (I ^ n))(d))` is surjective. -/
theorem surjective_deg_onto_quotient_of_H1_zero {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (n d : ℕ)
    (hH1 : Subsingleton (CechH 1 (GradedSModule.twist (gradedIdealPow I hI n) (d : ℤ)))) :
    Function.Surjective
      ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (I ^ n)
        (isGradedSubmodule_pow I hI n)).twist (d : ℤ))).comp
        (polyDegToCechH0 K N d)) :=
  surjective_deg_onto_ideal_quotient_of_H1_zero (I ^ n) (isGradedSubmodule_pow I hI n) d hH1

/-! ### Section 4: Eventual Surjectivity onto Finite-Length Quotients -/

/-- The `i`-th homogeneous coordinate projection `∏ j, M_j → M_i` of a finite product of
graded `S`-modules. -/
def piProj {K : Type u} [Field K] {N r : ℕ} (Ms : Fin r → GradedSModule K N) (i : Fin r) :
    GradedSHom (GradedSModule.pi Ms) (Ms i) where
  toLinearMap := LinearMap.proj i
  map_piece _ {_} hm := hm i

/-- Coordinate projections are jointly injective on degree-0 localizations of a finite product
of graded `S`-modules. -/
lemma locDegZero_pi_eq_zero_of_proj {K : Type u} [Field K] {N r q : ℕ}
    (Ms : Fin r → GradedSModule K N) (d : ℤ) (σ : Simplex N q)
    (x : LocDegZero ((GradedSModule.pi Ms).twist d) σ)
    (h : ∀ i : Fin r, LocDegZero.map ((piProj Ms i).twist d) σ x = 0) :
    x = 0 := by
  ext
  rcases x.prop with ⟨k, m, _, hx⟩
  rw [hx]
  have hzero_i : ∀ i : Fin r, ∃ t : ℕ, (simplexProd K σ ^ t) • (m i) = 0 := by
    intro i
    have hi : LocDegZero.mapLoc ((piProj Ms i).twist d) σ
        (LocalizedModule.mk m (simplexPow K σ k)) = 0 := by
      have := congrArg LocDegZero.val (h i)
      simpa [LocDegZero.map, hx] using this
    rw [LocDegZero.mapLoc_mk, ← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd K σ))] at hi
    rw [LocalizedModule.mk_eq] at hi
    rcases hi with ⟨⟨_, t, rfl⟩, ht⟩
    refine ⟨t, ?_⟩
    have ht' : (simplexProd K σ ^ t) • ((piProj Ms i).twist d m) = 0 := by
      simpa [Submonoid.smul_def, smul_zero] using ht
    exact ht'
  choose t ht using hzero_i
  let T : ℕ := Finset.univ.sup t
  rw [LocDegZero.val_zero, ← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd K σ))]
  rw [LocalizedModule.mk_eq]
  refine ⟨simplexPow K σ T, ?_⟩
  simp only [Submonoid.smul_def, coe_simplexPow, one_smul, smul_zero]
  funext i
  have hle : t i ≤ T := Finset.le_sup (Finset.mem_univ i)
  have hpow : simplexProd K σ ^ T = simplexProd K σ ^ (T - t i) * simplexProd K σ ^ (t i) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  change (simplexProd K σ ^ T) • (m i) = 0
  rw [hpow, mul_smul, ht i, smul_zero]

/-- Global sections of a twisted finite product `CechH0 ((∏ i, M_i)(d))` surject onto the
product of global sections `∀ i, CechH0 (M_i(d))`. -/
theorem cechH0_pi_twist_surjective {K : Type u} [Field K] {N r : ℕ}
    (Ms : Fin r → GradedSModule K N) (d : ℤ) :
    Function.Surjective
      (fun c : CechH0 ((GradedSModule.pi Ms).twist d) =>
        fun i : Fin r => cechH0Map ((piProj Ms i).twist d) c) := by
  intro g
  have hrep : ∀ (σ : Simplex N 0) (i : Fin r),
      ∃ (k : ℕ) (m : ((Ms i).twist d).carrier),
        m ∈ ((Ms i).twist d).piece ((k : ℤ) * (0 + 1)) ∧
        ((g i).1 σ).val = LocalizedModule.mk m (simplexPow K σ k) :=
    fun σ i => ((g i).1 σ).prop
  choose k_rep m_rep hm_rep hval_rep using hrep
  let Kmax : Simplex N 0 → ℕ := fun σ => Finset.univ.sup (k_rep σ)
  let num : Simplex N 0 → ((GradedSModule.pi Ms).twist d).carrier := fun σ i =>
    (simplexProd K σ ^ (Kmax σ - k_rep σ i)) • m_rep σ i
  have hnum : ∀ σ : Simplex N 0,
      num σ ∈ ((GradedSModule.pi Ms).twist d).piece ((Kmax σ : ℤ) * (0 + 1)) := by
    intro σ i
    have hle : k_rep σ i ≤ Kmax σ := Finset.le_sup (Finset.mem_univ i)
    have h1 := LocDegZero.smul_simplexProd_pow (M := (Ms i).twist d) (σ := σ)
      (Kmax σ - k_rep σ i) ((k_rep σ i : ℤ) * (0 + 1)) (hm_rep σ i)
    have heq : (k_rep σ i : ℤ) * (0 + 1) + ((Kmax σ - k_rep σ i : ℕ) : ℤ) * ((0 : ℕ) + 1) =
        (Kmax σ : ℤ) * (0 + 1) := by
      push_cast
      have : (k_rep σ i : ℤ) + ((Kmax σ - k_rep σ i : ℕ) : ℤ) = (Kmax σ : ℤ) := by omega
      linarith
    rw [heq] at h1
    exact h1
  let c : CechCochain ((GradedSModule.pi Ms).twist d) 0 :=
    fun σ => LocDegZero.mkFrac (M := (GradedSModule.pi Ms).twist d) (Kmax σ) (num σ) (hnum σ)
  have hproj_c : ∀ (i : Fin r) (σ : Simplex N 0),
      LocDegZero.map ((piProj Ms i).twist d) σ (c σ) = (g i).1 σ := by
    intro i σ
    ext
    change LocDegZero.mapLoc ((piProj Ms i).twist d) σ
        (LocalizedModule.mk (num σ) (simplexPow K σ (Kmax σ))) = ((g i).1 σ).val
    rw [LocDegZero.mapLoc_mk, hval_rep σ i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
    change (simplexProd K σ ^ k_rep σ i) •
        ((simplexProd K σ ^ (Kmax σ - k_rep σ i)) • m_rep σ i) =
      (simplexProd K σ ^ Kmax σ) • m_rep σ i
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))]
  have hcocycle : cechDiff ((GradedSModule.pi Ms).twist d) 0 c = 0 := by
    funext τ
    apply locDegZero_pi_eq_zero_of_proj Ms d τ
    intro i
    have hcomm := congrFun (cechMap_cechDiff ((piProj Ms i).twist d) 0 c) τ
    change LocDegZero.map ((piProj Ms i).twist d) τ
        (cechDiff ((GradedSModule.pi Ms).twist d) 0 c τ) =
      cechDiff ((Ms i).twist d) 0 (cechMap ((piProj Ms i).twist d) 0 c) τ at hcomm
    rw [hcomm]
    have hceq : cechMap ((piProj Ms i).twist d) 0 c = (g i).1 := funext (hproj_c i)
    rw [hceq]
    exact congrFun (g i).2 τ
  refine ⟨⟨c, hcocycle⟩, ?_⟩
  funext i
  apply Subtype.ext
  funext σ
  exact hproj_c i σ

/-- The canonical homogeneous Chinese Remainder morphism
`S ⧸ (⨅ i, I i ^ n) → ∏ i, S ⧸ (I i ^ n)` for a finite family of homogeneous ideals. -/
def crtGradedHom {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i)) (n : ℕ) :
    GradedSHom
      (gradedQuotient (GradedSModule.polyModule K N) (⨅ i : Fin r, I i ^ n)
        (isGradedSubmodule_iInf (fun i => I i ^ n)
          (fun i => isGradedSubmodule_pow (I i) (hI i) n)))
      (GradedSModule.pi fun i : Fin r => gradedQuotientPow (I i) (hI i) n) where
  toLinearMap :=
    (⨅ i : Fin r, I i ^ n).liftQ
      (LinearMap.pi fun i : Fin r => (I i ^ n).mkQ)
      (fun p hp => by
        change (fun i : Fin r => (I i ^ n).mkQ p) = 0
        funext i
        exact (Submodule.Quotient.mk_eq_zero (I i ^ n)).mpr
          ((Submodule.mem_iInf (p := fun i => I i ^ n)).mp hp i))
  map_piece d {x} hx := by
    rcases hx with ⟨p, hp, rfl⟩
    intro i
    exact ⟨p, hp, rfl⟩

lemma crtGradedHom_injective {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i)) (n : ℕ) :
    Function.Injective (crtGradedHom I hI n) := by
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    induction y using Submodule.Quotient.induction_on with
    | H q =>
      let p' : PolyRing K N := p
      let q' : PolyRing K N := q
      change (Submodule.Quotient.mk p' : PolyRing K N ⧸ (⨅ i : Fin r, I i ^ n)) =
        Submodule.Quotient.mk q'
      rw [Submodule.Quotient.eq, Submodule.mem_iInf]
      intro i
      have hi : (Submodule.Quotient.mk p' : PolyRing K N ⧸ (I i ^ n)) =
          Submodule.Quotient.mk q' := congrFun hxy i
      exact (Submodule.Quotient.eq (I i ^ n)).mp hi

lemma crtGradedHom_surjective {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i))
    (hcop : Pairwise fun i j => IsCoprime (I i) (I j)) (n : ℕ) :
    Function.Surjective (crtGradedHom I hI n) := by
  intro y
  obtain ⟨p, hp⟩ := WeightedBlowupCore.piQuotient_pow_surjective I hcop n y
  refine ⟨Submodule.Quotient.mk p, ?_⟩
  funext i
  exact congrFun hp i

/-- The homogeneous inverse of `crtGradedHom` for pairwise coprime homogeneous ideals. -/
def crtGradedHomInv {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i))
    (hcop : Pairwise fun i j => IsCoprime (I i) (I j)) (n : ℕ) :
    GradedSHom
      (GradedSModule.pi fun i : Fin r => gradedQuotientPow (I i) (hI i) n)
      (gradedQuotient (GradedSModule.polyModule K N) (⨅ i : Fin r, I i ^ n)
        (isGradedSubmodule_iInf (fun i => I i ^ n)
          (fun i => isGradedSubmodule_pow (I i) (hI i) n))) :=
  let QJ := gradedQuotient (GradedSModule.polyModule K N) (⨅ i : Fin r, I i ^ n)
    (isGradedSubmodule_iInf (fun i => I i ^ n)
      (fun i => isGradedSubmodule_pow (I i) (hI i) n))
  let Qpi := GradedSModule.pi fun i : Fin r => gradedQuotientPow (I i) (hI i) n
  let φ : GradedSHom QJ Qpi := crtGradedHom I hI n
  let e : QJ.carrier ≃ₗ[PolyRing K N] Qpi.carrier :=
    LinearEquiv.ofBijective φ.toLinearMap
      ⟨crtGradedHom_injective I hI n, crtGradedHom_surjective I hI hcop n⟩
  { toLinearMap := e.symm.toLinearMap
    map_piece := fun d {y} hy => by
      have hφ_proj : φ (QJ.proj d (e.symm y)) = φ (e.symm y) := by
        rw [φ.map_proj]
        have hyeq : φ (e.symm y) = y := e.apply_symm_apply y
        rw [hyeq, Qpi.proj_of_mem hy]
        simp
      have heq : QJ.proj d (e.symm y) = e.symm y := crtGradedHom_injective I hI n hφ_proj
      change e.symm y ∈ QJ.piece d
      rw [← heq]
      exact QJ.proj_mem d (e.symm y) }

lemma cechH0Map_crtGradedHom_surjective {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i))
    (hcop : Pairwise fun i j => IsCoprime (I i) (I j)) (n : ℕ) (d : ℤ) :
    Function.Surjective (cechH0Map ((crtGradedHom I hI n).twist d)) := by
  intro y
  refine ⟨cechH0Map ((crtGradedHomInv I hI hcop n).twist d) y, ?_⟩
  apply Subtype.ext
  funext σ
  apply LocDegZero.ext
  rcases (y.1 σ).prop with ⟨k, m, _, hm⟩
  change LocDegZero.mapLoc ((crtGradedHom I hI n).twist d) σ
      (LocDegZero.mapLoc ((crtGradedHomInv I hI hcop n).twist d) σ (y.1 σ).val) = (y.1 σ).val
  rw [hm, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
  have hinv : (crtGradedHom I hI n) ((crtGradedHomInv I hI hcop n) m) = m :=
    (LinearEquiv.ofBijective (crtGradedHom I hI n).toLinearMap
      ⟨crtGradedHom_injective I hI n, crtGradedHom_surjective I hI hcop n⟩).apply_symm_apply m
  change LocalizedModule.mk ((crtGradedHom I hI n) ((crtGradedHomInv I hI hcop n) m))
      (simplexPow K σ k) = LocalizedModule.mk m (simplexPow K σ k)
  rw [hinv]
  rfl

/-- **Required Theorem 4 (`surjective_poly_onto_finite_quotient`):**
Combining `surjective_deg_onto_ideal_quotient_of_H1_zero`, `CechSerreVanishing.serre_vanishing`,
and `WeightedBlowupCore.piQuotient_pow_surjective`: for any finite family of pairwise coprime
homogeneous ideals `I : Fin r → Ideal (PolyRing K N)` and any `n : ℕ`, there exists `d₀ : ℕ`
such that for all `d ≥ d₀`, the simultaneous evaluation map from homogeneous degree-`d`
polynomials `S_d` to the product of global section spaces
`∀ i : Fin r, CechH0 ((S ⧸ (I i ^ n))(d))` is surjective. -/
theorem surjective_poly_onto_finite_quotient {K : Type u} [Field K] {N r : ℕ}
    (I : Fin r → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i))
    (hcop : Pairwise fun i j => IsCoprime (I i) (I j)) (n : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      Function.Surjective
        (fun p : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d =>
          fun i : Fin r =>
            cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (I i ^ n)
              (isGradedSubmodule_pow (I i) (hI i) n)).twist (d : ℤ))
              (polyDegToCechH0 K N d p)) := by
  let J : Ideal (PolyRing K N) := ⨅ i : Fin r, I i ^ n
  have hJ : IsGradedSubmodule (GradedSModule.polyModule K N) J :=
    isGradedSubmodule_iInf (fun i => I i ^ n) (fun i => isGradedSubmodule_pow (I i) (hI i) n)
  have hFinJ : Module.Finite (PolyRing K N) (J : Submodule (PolyRing K N) (PolyRing K N)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  have : Module.Finite (PolyRing K N)
      (gradedSubmodule (GradedSModule.polyModule K N) J hJ).carrier := hFinJ
  rcases serre_vanishing (gradedSubmodule (GradedSModule.polyModule K N) J hJ) with ⟨d₀, hd₀⟩
  refine ⟨d₀.toNat, fun d hd => ?_⟩
  have hdZ : d₀ ≤ (d : ℤ) := by omega
  have hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule K N) J hJ) (d : ℤ))) :=
    hd₀ (d : ℤ) hdZ 1 le_rfl
  have hsurj_J := surjective_deg_onto_ideal_quotient_of_H1_zero J hJ d hH1
  have hsurj_crt := cechH0Map_crtGradedHom_surjective I hI hcop n (d : ℤ)
  have hsurj_pi := cechH0_pi_twist_surjective
    (fun i : Fin r => gradedQuotientPow (I i) (hI i) n) (d : ℤ)
  intro g
  rcases hsurj_pi g with ⟨c_pi, hc_pi⟩
  rcases hsurj_crt c_pi with ⟨c_J, hc_J⟩
  rcases hsurj_J c_J with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  funext i
  rw [← congrFun hc_pi i, ← hc_J, ← hp]
  apply Subtype.ext
  funext σ
  apply LocDegZero.ext
  let pM : ((GradedSModule.polyModule K N).twist (d : ℤ)).carrier := p.1
  let mkI := (gradedQuotientMk (GradedSModule.polyModule K N) (I i ^ n)
    (isGradedSubmodule_pow (I i) (hI i) n)).twist (d : ℤ)
  let mkJ := (gradedQuotientMk (GradedSModule.polyModule K N) (⨅ j : Fin r, I j ^ n)
    (isGradedSubmodule_iInf (fun j => I j ^ n)
      (fun j => isGradedSubmodule_pow (I j) (hI j) n))).twist (d : ℤ)
  let crtT := (crtGradedHom I hI n).twist (d : ℤ)
  let projT := (piProj (fun j : Fin r => gradedQuotientPow (I j) (hI j) n) i).twist (d : ℤ)
  change LocDegZero.mapLoc mkI σ (LocalizedModule.mk pM (simplexPow K σ 0)) =
    LocDegZero.mapLoc projT σ
      (LocDegZero.mapLoc crtT σ
        (LocDegZero.mapLoc mkJ σ (LocalizedModule.mk pM (simplexPow K σ 0))))
  rw [LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
  rfl

end EllipticLog.GradedBlowupCohomology
