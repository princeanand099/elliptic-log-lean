import EllipticLog.CechSerreVanishing
import EllipticLog.WeightedBlowupCore
import EllipticLog.CechSurjectivityBridge
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Filtration

/-!
# Algebraic Rees Blow-up & Artin–Rees Eventual Recovery (Theorem 4.6 Steps 3–4)

This file formalizes the algebraic Rees blow-up and Artin–Rees eventual recovery layer of
Theorem 4.6 Steps 3–4 strictly on top of Mathlib, `EllipticLog.CechSerreVanishing`,
`EllipticLog.WeightedBlowupCore`, and `EllipticLog.CechSurjectivityBridge`:

## Main definitions
- `ReesAlgebra A I`: the Rees algebra `A[I·X] = ⨁_{d ≥ 0} I^d X^d` as an `A`-subalgebra of
  `Polynomial A`.
- `reesAlgebraPiece I d`: the `d`-th homogeneous piece `{p ∈ ReesAlgebra A I | ∃ a, p = C a * X^d}`
  as an `A`-submodule of `ReesAlgebra A I`.
- `reesAlgebraPieceEquiv I d`: the canonical `A`-linear isomorphism `reesAlgebraPiece I d ≃ₗ[A] I^d`.

## Main theorems
1. `reesAlgebra_eq_adjoin_mul_X`, `reesAlgebra_fg`, `reesAlgebra_isNoetherianRing`:
   for a finitely generated ideal `I = Ideal.span s`, `ReesAlgebra A I` is generated as an
   `A`-algebra by `{C g * X | g ∈ s}` and is Noetherian whenever `A` is Noetherian.
2. `reesAlgebraPieceEquiv`: the `d`-th degree piece of `ReesAlgebra A I` is isomorphic as an
   `A`-module to `I ^ d`.
3. `artin_rees_ideal_pow` & `artin_rees_ideal_inf`: the Artin–Rees lemma for finitely generated
   modules and ideals over a commutative Noetherian ring.
4. `isGradedSubmodule_mul`, `isGradedSubmodule_pow`, `isGradedSubmodule_iInf`: closure of
   homogeneous ideals of `S = K[X_0, ..., X_N]` under products, powers, and intersections.
5. `serre_ideal_pow_surjective` & `serre_iInf_ideal_pow_surjective`: combining
   `CechSurjectivityBridge.serre_global_sections_surjective` and
   `CechSurjectivityBridge.poly_deg_surjects_cechH0`, for any homogeneous ideal `I ⊆ S`
   (or finite family of homogeneous ideals `I_λ`) and any `n : ℕ`, there exists `d₀ : ℤ`
   such that for all `d : ℕ` with `d ≥ d₀`, homogeneous degree-`d` polynomials `S_d` surject
   onto `CechH0 ((S ⧸ I^n)(d))` (and `CechH0 ((S ⧸ (⨅ λ, I_λ^n))(d))`).
-/

noncomputable section

open scoped BigOperators
open Polynomial
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.WeightedBlowupCore

namespace EllipticLog.ReesBlowup

universe u v

/-! ### Section 1: The Rees Algebra `ReesAlgebra A I` -/

/-- The Rees algebra `A[I·X] = ⨁_{d ≥ 0} I^d X^d` of an ideal `I` in a commutative ring `A`,
realized as an `A`-subalgebra of `Polynomial A`. -/
abbrev ReesAlgebra (A : Type u) [CommRing A] (I : Ideal A) : Subalgebra A (Polynomial A) :=
  reesAlgebra I

lemma mem_reesAlgebra_iff' {A : Type u} [CommRing A] (I : Ideal A) (p : Polynomial A) :
    p ∈ ReesAlgebra A I ↔ ∀ d : ℕ, p.coeff d ∈ I ^ d :=
  mem_reesAlgebra_iff I p

lemma C_mul_X_pow_mem_reesAlgebra {A : Type u} [CommRing A] {I : Ideal A} {d : ℕ} {a : A}
    (ha : a ∈ I ^ d) :
    Polynomial.C a * Polynomial.X ^ d ∈ ReesAlgebra A I := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact reesAlgebra.monomial_mem.mpr ha

/-- If `I = Ideal.span s` for a finite set `s`, then `ReesAlgebra A I` is generated as an
`A`-algebra by `{C g * X | g ∈ s}`. -/
theorem reesAlgebra_eq_adjoin_mul_X {A : Type u} [CommRing A] (I : Ideal A)
    (s : Finset A) (hs : Ideal.span (s : Set A) = I) :
    ReesAlgebra A I =
      Algebra.adjoin A ((fun g : A => Polynomial.C g * Polynomial.X) '' (s : Set A)) := by
  have hmon1 : ∀ g : A, Polynomial.C g * Polynomial.X = Polynomial.monomial 1 g := fun g => by
    rw [← pow_one Polynomial.X, Polynomial.C_mul_X_pow_eq_monomial]
  have himg : ((fun g : A => Polynomial.C g * Polynomial.X) '' (s : Set A)) =
      ((Polynomial.monomial 1 : A → Polynomial A) '' (s : Set A)) := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, (hmon1 g).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, hmon1 g⟩
  rw [himg, ReesAlgebra, ← adjoin_monomial_eq_reesAlgebra I, ← hs]
  change Algebra.adjoin A
      (Submodule.map (Polynomial.monomial 1 : A →ₗ[A] Polynomial A) (Submodule.span A (s : Set A)) :
        Set (Polynomial A)) =
    Algebra.adjoin A ((Polynomial.monomial 1 : A → Polynomial A) '' (s : Set A))
  rw [Submodule.map_span, Algebra.adjoin_span]

/-- If `I` is finitely generated, then `ReesAlgebra A I` is finitely generated as an
`A`-subalgebra of `Polynomial A`. -/
theorem reesAlgebra_fg {A : Type u} [CommRing A] {I : Ideal A} (hI : I.FG) :
    (ReesAlgebra A I).FG := by
  classical
  rcases hI with ⟨s, hs⟩
  refine ⟨s.image (fun g => Polynomial.C g * Polynomial.X), ?_⟩
  rw [Finset.coe_image]
  exact (reesAlgebra_eq_adjoin_mul_X I s hs).symm

/-- Over a commutative Noetherian ring `A`, `ReesAlgebra A I` is of finite type over `A`. -/
theorem reesAlgebra_finiteType {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    Algebra.FiniteType A (ReesAlgebra A I) :=
  inferInstance

/-- Over a commutative Noetherian ring `A`, `ReesAlgebra A I` is a Noetherian ring. -/
theorem reesAlgebra_isNoetherianRing {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (ReesAlgebra A I) :=
  inferInstance

/-- The `d`-th homogeneous degree piece `{p ∈ ReesAlgebra A I | ∃ a, p = C a * X^d}` as an
`A`-submodule of `ReesAlgebra A I`. -/
def reesAlgebraPiece {A : Type u} [CommRing A] (I : Ideal A) (d : ℕ) :
    Submodule A (ReesAlgebra A I) where
  carrier := {p : ReesAlgebra A I | ∃ a : A, (p : Polynomial A) = Polynomial.C a * Polynomial.X ^ d}
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    change (p : Polynomial A) + (q : Polynomial A) = Polynomial.C (a + b) * Polynomial.X ^ d
    rw [ha, hb, map_add, add_mul]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c p ⟨a, ha⟩
    refine ⟨c * a, ?_⟩
    rw [SetLike.val_smul, Polynomial.smul_eq_C_mul, ha, map_mul, mul_assoc]

/-- The `d`-th degree piece of `ReesAlgebra A I` is isomorphic as an `A`-module to `I ^ d`. -/
def reesAlgebraPieceEquiv {A : Type u} [CommRing A] (I : Ideal A) (d : ℕ) :
    reesAlgebraPiece I d ≃ₗ[A] (I ^ d : Ideal A) where
  toFun p := ⟨(p.1 : Polynomial A).coeff d, p.1.2 d⟩
  map_add' p q := by
    ext
    exact Polynomial.coeff_add _ _ d
  map_smul' c p := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      smul_eq_mul]
  invFun a := ⟨⟨Polynomial.C a.1 * Polynomial.X ^ d, C_mul_X_pow_mem_reesAlgebra a.2⟩, ⟨a.1, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨a, ha⟩⟩
    change f = Polynomial.C a * Polynomial.X ^ d at ha
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.C (f.coeff d) * Polynomial.X ^ d = f
    have hcoeff : f.coeff d = a := by
      rw [ha]
      simp
    rw [hcoeff, ha]
  right_inv a := by
    ext
    change (Polynomial.C a.1 * Polynomial.X ^ d).coeff d = a.1
    simp

/-! ### Section 2: The Artin–Rees Lemma -/

/-- **Artin–Rees Lemma (`artin_rees_ideal_pow`):**
For a commutative Noetherian ring `A`, a finitely generated `A`-module `M`, a submodule `N ≤ M`,
and an ideal `I : Ideal A`, there exists `k₀ : ℕ` such that for all `n ≥ k₀`,
`I ^ n • M ⊓ N = I ^ (n - k₀) • (I ^ k₀ • M ⊓ N)`. -/
theorem artin_rees_ideal_pow {A : Type u} [CommRing A] [IsNoetherianRing A]
    {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A) (N : Submodule A M) :
    ∃ k₀ : ℕ, ∀ n ≥ k₀,
      I ^ n • (⊤ : Submodule A M) ⊓ N =
        I ^ (n - k₀) • (I ^ k₀ • (⊤ : Submodule A M) ⊓ N) :=
  Ideal.exists_pow_inf_eq_pow_smul I N

/-- **Ideal Specialization of Artin–Rees (`artin_rees_ideal_inf`):**
For ideals `I, J` in a commutative Noetherian ring `A`, there exists `k₀ : ℕ` such that
for all `n ≥ k₀`, `I ^ n ⊓ J = I ^ (n - k₀) * (I ^ k₀ ⊓ J)`. -/
theorem artin_rees_ideal_inf {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I J : Ideal A) :
    ∃ k₀ : ℕ, ∀ n ≥ k₀,
      I ^ n ⊓ J = I ^ (n - k₀) * (I ^ k₀ ⊓ J) := by
  rcases artin_rees_ideal_pow (M := A) I J with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun n hn => ?_⟩
  have h := hk₀ n hn
  simpa [smul_eq_mul, Ideal.mul_top] using h

/-! ### Section 3: Eventual Global-Section Surjectivity for `I^n` -/

/-- Product of two homogeneous ideals in `S = K[X_0, ..., X_N]` is homogeneous. -/
lemma isGradedSubmodule_mul {K : Type u} [Field K] {N : ℕ}
    (I J : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (hJ : IsGradedSubmodule (GradedSModule.polyModule K N) J) :
    IsGradedSubmodule (GradedSModule.polyModule K N) (I * J) := by
  have hnat : ∀ (m : ℕ) (p : PolyRing K N), p ∈ I * J →
      MvPolynomial.homogeneousComponent m p ∈ I * J := by
    intro m p hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [← MvPolynomial.sum_homogeneousComponent a, Finset.sum_mul, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [← MvPolynomial.sum_homogeneousComponent b, Finset.mul_sum, map_sum]
      apply Submodule.sum_mem
      intro j _
      have hhom :
          (MvPolynomial.homogeneousComponent i a *
            MvPolynomial.homogeneousComponent j b).IsHomogeneous (i + j) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j b)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      by_cases hij : m = i + j
      · simp only [hij, ↓reduceIte]
        have hai : MvPolynomial.homogeneousComponent i a ∈ I := by
          have h1 := hI (i : ℤ) ha
          change (if 0 ≤ (i : ℤ) then MvPolynomial.homogeneousComponent (i : ℤ).toNat else 0) a ∈ I at h1
          simpa only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1
        have hbj : MvPolynomial.homogeneousComponent j b ∈ J := by
          have h1 := hJ (j : ℤ) hb
          change (if 0 ≤ (j : ℤ) then MvPolynomial.homogeneousComponent (j : ℤ).toNat else 0) b ∈ J at h1
          simpa only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1
        exact Ideal.mul_mem_mul hai hbj
      · simp only [hij, ↓reduceIte]
        exact (I * J).zero_mem
    | add x _ y _ ihx ihy =>
      rw [map_add]
      exact (I * J).add_mem ihx ihy
  intro d p hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈ I * J
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    exact hnat d.toNat p hp
  · simp only [hd, ↓reduceIte]
    exact (I * J).zero_mem

/-- Any power `I ^ n` of a homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]` is homogeneous. -/
lemma isGradedSubmodule_pow {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    IsGradedSubmodule (GradedSModule.polyModule K N) (I ^ n) := by
  induction n with
  | zero =>
    intro d p _
    change ((GradedSModule.polyModule K N).proj d p : PolyRing K N) ∈ (I ^ 0 : Ideal (PolyRing K N))
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ k ih =>
    rw [pow_succ]
    exact isGradedSubmodule_mul (I ^ k) I ih hI

/-- Any intersection `⨅ i, I i` of homogeneous ideals is homogeneous. -/
lemma isGradedSubmodule_iInf {K : Type u} [Field K] {N : ℕ} {ι : Sort*}
    (I : ι → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i)) :
    IsGradedSubmodule (GradedSModule.polyModule K N) (⨅ i, I i) := by
  intro d p hp
  exact (Submodule.mem_iInf (p := I)).mpr fun i =>
    hI i d ((Submodule.mem_iInf (p := I)).mp hp i)

/-- **Eventual Global-Section Surjectivity for `I^n` (Sheaf Level):**
For any homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]` and any `n : ℕ`, there exists `d₀ : ℤ`
such that for all `d ≥ d₀`, `CechH0 (O(d)) → CechH0 ((S ⧸ I^n)(d))` is surjective. -/
theorem serre_ideal_pow_global_sections_surjective {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    ∃ d₀ : ℤ, ∀ d ≥ d₀,
      Function.Surjective
        (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (I ^ n)
          (isGradedSubmodule_pow I hI n)).twist d)) :=
  serre_global_sections_surjective (I ^ n) (isGradedSubmodule_pow I hI n)

/-- **Eventual Global-Section Surjectivity for `I^n` (`serre_ideal_pow_surjective`):**
Combining `CechSurjectivityBridge.serre_global_sections_surjective` and
`CechSurjectivityBridge.poly_deg_surjects_cechH0`: for any homogeneous ideal `I` of
`S = MvPolynomial (Fin (N + 1)) K` and any `n : ℕ`, there exists `d₀ : ℤ` such that for all
`d : ℕ` with `d ≥ d₀`, the homogeneous degree-`d` polynomials `S_d` surject onto
`CechH0 ((S ⧸ (I ^ n))(d))`. -/
theorem serre_ideal_pow_surjective {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    ∃ d₀ : ℤ, ∀ d : ℕ, d₀ ≤ (d : ℤ) →
      Function.Surjective
        ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (I ^ n)
          (isGradedSubmodule_pow I hI n)).twist (d : ℤ))).comp
          (polyDegToCechH0 K N d)) := by
  rcases serre_global_sections_surjective (I ^ n) (isGradedSubmodule_pow I hI n) with ⟨d₀, hd₀⟩
  exact ⟨d₀, fun d hd => (hd₀ (d : ℤ) hd).comp (poly_deg_surjects_cechH0 K N d)⟩

/-- **Multi-Centre Eventual Surjectivity (`serre_iInf_ideal_pow_surjective`):**
For any family of homogeneous ideals `I : ι → Ideal S` and any `n : ℕ`, there exists `d₀ : ℤ`
such that for all `d : ℕ` with `d ≥ d₀`, homogeneous degree-`d` polynomials `S_d` surject onto
`CechH0 ((S ⧸ (⨅ λ, I λ ^ n))(d))`. -/
theorem serre_iInf_ideal_pow_surjective {K : Type u} [Field K] {N : ℕ} {ι : Sort*}
    (I : ι → Ideal (PolyRing K N))
    (hI : ∀ i, IsGradedSubmodule (GradedSModule.polyModule K N) (I i)) (n : ℕ) :
    ∃ d₀ : ℤ, ∀ d : ℕ, d₀ ≤ (d : ℤ) →
      Function.Surjective
        ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (⨅ i, I i ^ n)
          (isGradedSubmodule_iInf (fun i => I i ^ n)
            (fun i => isGradedSubmodule_pow (I i) (hI i) n))).twist (d : ℤ))).comp
          (polyDegToCechH0 K N d)) := by
  have hInf : IsGradedSubmodule (GradedSModule.polyModule K N) (⨅ i, I i ^ n) :=
    isGradedSubmodule_iInf (fun i => I i ^ n) (fun i => isGradedSubmodule_pow (I i) (hI i) n)
  rcases serre_global_sections_surjective (⨅ i, I i ^ n) hInf with ⟨d₀, hd₀⟩
  exact ⟨d₀, fun d hd => (hd₀ (d : ℤ) hd).comp (poly_deg_surjects_cechH0 K N d)⟩

end EllipticLog.ReesBlowup
