import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Čech Cohomology on `ℙ^N_K` and Serre's Vanishing Theorem (Hartshorne III.5.2)

This file gives a self-contained algebraic formalization of Čech cohomology on projective
space `ℙ^N_K` and Serre's Vanishing Theorem strictly on top of Mathlib's commutative algebra
(`MvPolynomial`, `LocalizedModule`, `IsNoetherianRing`).

## Main definitions
- `PolyRing K N`: the homogeneous coordinate ring `S = K[X_0, ..., X_N]`.
- `GradedSModule K N`: a `ℤ`-graded `S`-module `M = ⨁_{d ∈ ℤ} M_d` with `X_i • M_d ⊆ M_{d+1}`.
- `GradedSModule.twist M n`: the twisted graded module `M(n)` with `M(n)_d = M_{d+n}`.
- `Simplex N q`: strictly increasing `q`-simplices `Fin (q + 1) ↪o Fin (N + 1)`.
- `LocDegZero M σ`: the degree-`0` piece `(M_{X_σ})_0` of the localization of `M` at `X_σ`.
- `CechCochain M q`, `cechDiff M q`, `CechH q M`: the standard Čech cochain complex and
  its cohomology groups on the standard affine open cover `{D_+(X_0), ..., D_+(X_N)}`.

## Main theorems
- `cechDiff_comp_cechDiff`: `d^{q+1} ∘ d^q = 0`.
- `cechH_subsingleton_of_gt`: Dimension vanishing `H^q(ℙ^N, M) = 0` for `q > N`.
- `cechH_subsingleton_of_ses`: Long exact sequence / connecting homomorphism vanishing criterion
  for a short exact sequence `0 → M' → M → M'' → 0` of graded `S`-modules.
- `cechH_poly_twist_subsingleton`: Base case `H^q(ℙ^N, O(n)) = 0` for all `q ≥ 1` and `n ≥ 0`,
  proved via an explicit contracting homotopy on Laurent monomials.
- `serre_vanishing`: Serre's Vanishing Theorem (Hartshorne III.5.2): for every finitely
  generated `ℤ`-graded `S`-module `M`, there exists `n₀ : ℤ` such that for all `n ≥ n₀`
  and all `q ≥ 1`, `Subsingleton (CechH q (M.twist n))`.
-/

noncomputable section

open scoped BigOperators

namespace EllipticLog.CechSerre

universe u

/-- The homogeneous coordinate ring `S = K[X_0, ..., X_N]` of `ℙ^N_K`. -/
abbrev PolyRing (K : Type u) [Field K] (N : ℕ) : Type u :=
  MvPolynomial (Fin (N + 1)) K

/-! ### Section 1: `ℤ`-Graded `S`-Modules -/

/-- A `ℤ`-graded `S`-module `M = ⨁_{d ∈ ℤ} M_d` where `S = K[X_0, ..., X_N]` acts with
`deg(X_i) = 1`. -/
structure GradedSModule (K : Type u) [Field K] (N : ℕ) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [moduleK : Module K carrier]
  [moduleS : Module (PolyRing K N) carrier]
  [isScalarTower : IsScalarTower K (PolyRing K N) carrier]
  piece : ℤ → Submodule K carrier
  proj : ℤ → carrier →ₗ[K] carrier
  proj_mem : ∀ d m, proj d m ∈ piece d
  proj_of_mem : ∀ {d d' m}, m ∈ piece d → proj d' m = if d' = d then m else 0
  proj_support : ∀ m, Set.Finite {d : ℤ | proj d m ≠ 0}
  sum_proj : ∀ m (s : Finset ℤ), {d : ℤ | proj d m ≠ 0} ⊆ (s : Set ℤ) → ∑ d ∈ s, proj d m = m
  smul_X : ∀ (i : Fin (N + 1)) (d : ℤ) {m : carrier},
    m ∈ piece d → (MvPolynomial.X i : PolyRing K N) • m ∈ piece (d + 1)

attribute [instance] GradedSModule.addCommGroup GradedSModule.moduleK
  GradedSModule.moduleS GradedSModule.isScalarTower

namespace GradedSModule

variable {K : Type u} [Field K] {N : ℕ}

lemma smul_X_pow (M : GradedSModule K N) (i : Fin (N + 1)) (k : ℕ) (d : ℤ) {m : M.carrier}
    (hm : m ∈ M.piece d) : ((MvPolynomial.X i : PolyRing K N) ^ k) • m ∈ M.piece (d + k) := by
  induction k generalizing d m with
  | zero =>
    simpa using hm
  | succ k ih =>
    rw [pow_succ', mul_smul]
    have h1 := ih d hm
    have h2 := M.smul_X i (d + k) h1
    simpa [Nat.cast_succ, add_assoc] using h2

lemma smul_monomial (M : GradedSModule K N) (e : Fin (N + 1) →₀ ℕ) (c : K) (d : ℤ)
    {m : M.carrier} (hm : m ∈ M.piece d) :
    (MvPolynomial.monomial e c : PolyRing K N) • m ∈
      M.piece (d + (e.sum fun _ k => k : ℕ)) := by
  have hmon : (MvPolynomial.monomial e c : PolyRing K N) =
      MvPolynomial.C c * ∏ i ∈ e.support, (MvPolynomial.X i : PolyRing K N) ^ (e i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmon, mul_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  apply Submodule.smul_mem
  have hprod : ∀ (s : Finset (Fin (N + 1))),
      (∏ i ∈ s, (MvPolynomial.X i : PolyRing K N) ^ (e i)) • m ∈
        M.piece (d + (∑ i ∈ s, e i : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, mul_smul]
      have h1 := M.smul_X_pow a (e a) (d + (∑ i ∈ s, e i : ℕ)) ih
      rw [Finset.sum_insert ha]
      have heq : d + (∑ i ∈ s, e i : ℕ) + (e a : ℤ) = d + ((e a + ∑ i ∈ s, e i : ℕ) : ℤ) := by
        push_cast; ring
      rwa [heq] at h1
  simpa [Finsupp.sum] using hprod e.support

lemma smul_homogeneous (M : GradedSModule K N) {p : PolyRing K N} {n : ℕ}
    (hp : p.IsHomogeneous n) (d : ℤ) {m : M.carrier} (hm : m ∈ M.piece d) :
    p • m ∈ M.piece (d + n) := by
  rw [p.as_sum, Finset.sum_smul]
  apply Submodule.sum_mem
  intro e he
  have hdeg : (e.sum fun _ k => k) = n := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  have hmem := M.smul_monomial e (p.coeff e) d hm
  rwa [hdeg] at hmem

lemma sum_proj_eq_self (M : GradedSModule K N) (m : M.carrier) :
    ∑ d ∈ (M.proj_support m).toFinset, M.proj d m = m :=
  M.sum_proj m _ (by intro d hd; exact (Set.Finite.mem_toFinset _).mpr hd)

/-- The polynomial ring `S = K[X_0, ..., X_N]` as a `ℤ`-graded `S`-module. -/
def polyModule (K : Type u) [Field K] (N : ℕ) : GradedSModule K N where
  carrier := PolyRing K N
  piece d :=
    if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d.toNat else ⊥
  proj d :=
    if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0
  proj_mem d p := by
    by_cases h : 0 ≤ d
    · simp only [h, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous d.toNat p
    · simp [h]
  proj_of_mem {d d' p} hp := by
    by_cases hd : 0 ≤ d
    · simp only [hd, ↓reduceIte] at hp
      by_cases hd' : 0 ≤ d'
      · simp only [hd', ↓reduceIte]
        rw [MvPolynomial.homogeneousComponent_of_mem hp]
        by_cases h : d' = d
        · subst h; simp
        · have hne : d'.toNat ≠ d.toNat := by omega
          simp [h, hne]
      · have hne : d' ≠ d := by omega
        simp [hd', hne]
    · simp only [hd, ↓reduceIte, Submodule.mem_bot] at hp
      subst hp
      by_cases hd' : 0 ≤ d' <;> simp [hd']
  proj_support p := by
    apply Set.Finite.subset ((Finset.range (p.totalDegree + 1)).image (Int.ofNat)).finite_toSet
    intro d hd
    change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ≠ 0 at hd
    by_cases h0 : 0 ≤ d
    · simp only [h0, ↓reduceIte] at hd
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      refine ⟨d.toNat, ?_, Int.toNat_of_nonneg h0⟩
      by_contra hge
      have hzero : MvPolynomial.homogeneousComponent d.toNat p = 0 := by
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split_ifs with hdeg
        · by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hsum : (e.sum fun _ k => k) = d.toNat := hdeg
          omega
        · rfl
      exact hd hzero
    · simp [h0] at hd
  sum_proj p s hs := by
    let R : Finset ℤ := (Finset.range (p.totalDegree + 1)).image (Int.ofNat)
    have hzero_outside : ∀ d : ℤ, d ∉ R →
        (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p = 0 := by
      intro d hdR
      by_cases h0 : 0 ≤ d
      · simp only [h0, ↓reduceIte]
        ext e
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split_ifs with hdeg
        · by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          have hsum : (e.sum fun _ k => k) = d.toNat := hdeg
          apply hdR
          exact Finset.mem_image.mpr ⟨d.toNat, Finset.mem_range.mpr (by omega),
            Int.toNat_of_nonneg h0⟩
        · rfl
      · simp [h0]
    have hsum_union_s : ∑ d ∈ s, (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p =
        ∑ d ∈ s ∪ R, (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p := by
      apply Finset.sum_subset Finset.subset_union_left
      intro d _ hds
      by_contra hne
      exact hds (hs hne)
    have hsum_union_R : ∑ d ∈ R, (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p =
        ∑ d ∈ s ∪ R, (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p := by
      apply Finset.sum_subset Finset.subset_union_right
      intro d _ hdR
      exact hzero_outside d hdR
    rw [hsum_union_s, ← hsum_union_R]
    simp only [R]
    rw [Finset.sum_image (fun a _ b _ h => Int.ofNat.inj h)]
    have hterm : ∀ i ∈ Finset.range (p.totalDegree + 1),
        (if 0 ≤ Int.ofNat i then MvPolynomial.homogeneousComponent (Int.ofNat i).toNat else 0) p =
          MvPolynomial.homogeneousComponent i p := by
      intro i _
      simp
    rw [Finset.sum_congr rfl hterm]
    exact MvPolynomial.sum_homogeneousComponent p
  smul_X i d {p} hp := by
    by_cases hd : 0 ≤ d
    · simp only [hd, ↓reduceIte] at hp
      have hd1 : 0 ≤ d + 1 := by omega
      simp only [hd1, ↓reduceIte]
      have htoNat : (d + 1).toNat = 1 + d.toNat := by omega
      change (MvPolynomial.X i * p).IsHomogeneous (d + 1).toNat
      rw [htoNat]
      exact (MvPolynomial.isHomogeneous_X K i).mul hp
    · simp only [hd, ↓reduceIte, Submodule.mem_bot] at hp
      subst hp
      simp

/-- The twisted graded module `M(n)` with `M(n)_d = M_{d + n}`. -/
def twist (M : GradedSModule K N) (n : ℤ) : GradedSModule K N where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  moduleK := M.moduleK
  moduleS := M.moduleS
  isScalarTower := M.isScalarTower
  piece d := M.piece (d + n)
  proj d := M.proj (d + n)
  proj_mem d m := M.proj_mem (d + n) m
  proj_of_mem {d d' m} hm := by
    rw [M.proj_of_mem hm]
    have : d' + n = d + n ↔ d' = d := add_left_inj n
    simp [this]
  proj_support m := by
    have hfin := M.proj_support m
    have himg : {d : ℤ | M.proj (d + n) m ≠ 0} = (fun k => k - n) '' {k : ℤ | M.proj k m ≠ 0} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hd; exact ⟨d + n, hd, by ring⟩
      · rintro ⟨k, hk, rfl⟩; simpa using hk
    rw [himg]
    exact hfin.image _
  sum_proj m s hs := by
    have hshift : ∑ d ∈ s, M.proj (d + n) m = ∑ k ∈ s.image (· + n), M.proj k m := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact add_right_cancel hab
    rw [hshift]
    apply M.sum_proj
    intro k hk
    simp only [Finset.coe_image, Set.mem_image]
    refine ⟨k - n, ?_, by ring⟩
    apply hs
    simpa using hk
  smul_X i d {m} hm := by
    have h := M.smul_X i (d + n) hm
    have heq : d + n + 1 = d + 1 + n := by ring
    rwa [heq] at h

/-- Finite product `∏ j : Fin r, M j` of `ℤ`-graded `S`-modules. -/
def pi {r : ℕ} (Ms : Fin r → GradedSModule K N) : GradedSModule K N where
  carrier := ∀ j : Fin r, (Ms j).carrier
  piece d := {
    carrier := { x | ∀ j, x j ∈ (Ms j).piece d }
    zero_mem' := fun j => ((Ms j).piece d).zero_mem
    add_mem' := fun hx hy j => ((Ms j).piece d).add_mem (hx j) (hy j)
    smul_mem' := fun c _ hx j => ((Ms j).piece d).smul_mem c (hx j)
  }
  proj d := {
    toFun := fun x j => (Ms j).proj d (x j)
    map_add' := fun x y => by ext j; exact map_add ((Ms j).proj d) (x j) (y j)
    map_smul' := fun c x => by ext j; exact map_smul ((Ms j).proj d) c (x j)
  }
  proj_mem d x j := (Ms j).proj_mem d (x j)
  proj_of_mem {d d' x} hx := by
    ext j
    change (Ms j).proj d' (x j) = (if d' = d then x else 0) j
    rw [(Ms j).proj_of_mem (hx j)]
    split_ifs <;> rfl
  proj_support x := by
    have hsub : {d : ℤ | (fun j => (Ms j).proj d (x j)) ≠ 0} ⊆
        ⋃ j : Fin r, {d : ℤ | (Ms j).proj d (x j) ≠ 0} := by
      intro d hd
      simp only [Set.mem_ofPred_eq, ne_eq, funext_iff, Pi.zero_apply, not_forall] at hd
      rcases hd with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    exact (Set.finite_iUnion (fun j => (Ms j).proj_support (x j))).subset hsub
  sum_proj x s hs := by
    ext j
    rw [Finset.sum_apply]
    apply (Ms j).sum_proj
    intro d hd
    apply hs
    intro hzero
    exact hd (congrFun hzero j)
  smul_X i d {x} hx j := (Ms j).smul_X i d (hx j)

end GradedSModule

/-- A degree-0 homogeneous `S`-linear morphism between `ℤ`-graded `S`-modules. -/
structure GradedSHom {K : Type u} [Field K] {N : ℕ}
    (M₁ M₂ : GradedSModule K N) where
  toLinearMap : M₁.carrier →ₗ[PolyRing K N] M₂.carrier
  map_piece : ∀ d {m}, m ∈ M₁.piece d → toLinearMap m ∈ M₂.piece d

namespace GradedSHom

variable {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}

instance : CoeFun (GradedSHom M₁ M₂) (fun _ => M₁.carrier → M₂.carrier) :=
  ⟨fun f => f.toLinearMap⟩

lemma map_proj (f : GradedSHom M₁ M₂) (d : ℤ) (m : M₁.carrier) :
    f (M₁.proj d m) = M₂.proj d (f m) := by
  let s : Finset ℤ := insert d (M₁.proj_support m).toFinset
  have hm : ∑ e ∈ s, M₁.proj e m = m := by
    apply M₁.sum_proj
    intro e he
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr he))
  conv_rhs => rw [← hm, map_sum, map_sum]
  have hterm : ∀ e ∈ s, M₂.proj d (f (M₁.proj e m)) = if d = e then f (M₁.proj e m) else 0 := by
    intro e _
    exact M₂.proj_of_mem (f.map_piece e (M₁.proj_mem e m))
  rw [Finset.sum_congr rfl hterm]
  simp [s]

/-- Twist a homogeneous morphism `f : M₁ → M₂` to `f(n) : M₁(n) → M₂(n)`. -/
def twist (f : GradedSHom M₁ M₂) (n : ℤ) : GradedSHom (M₁.twist n) (M₂.twist n) where
  toLinearMap := f.toLinearMap
  map_piece d {_} hm := f.map_piece (d + n) hm

/-- The graded kernel `ker f` of a homogeneous morphism `f : M₁ → M₂`. -/
def kerGraded (f : GradedSHom M₁ M₂) : GradedSModule K N where
  carrier := LinearMap.ker f.toLinearMap
  piece d := (M₁.piece d).comap ((LinearMap.ker f.toLinearMap).subtype.restrictScalars K)
  proj d := {
    toFun := fun x => ⟨M₁.proj d x.1, by
      change f (M₁.proj d x.1) = 0
      rw [f.map_proj, show f x.1 = 0 from x.2, map_zero]⟩
    map_add' := fun x y => by ext; exact map_add (M₁.proj d) x.1 y.1
    map_smul' := fun c x => by ext; exact map_smul (M₁.proj d) c x.1
  }
  proj_mem d x := M₁.proj_mem d x.1
  proj_of_mem {d d' x} hx := by
    ext
    have hx' : x.1 ∈ M₁.piece d := hx
    change M₁.proj d' x.1 = (if d' = d then x else 0).1
    rw [M₁.proj_of_mem hx']
    split_ifs <;> rfl
  proj_support x := by
    apply (M₁.proj_support x.1).subset
    intro d hd h0
    exact hd (Subtype.ext h0)
  sum_proj x s hs := by
    ext
    rw [AddSubmonoidClass.coe_finsetSum]
    apply M₁.sum_proj
    intro d hd
    apply hs
    intro h0
    exact hd (congrArg Subtype.val h0)
  smul_X i d {x} hx := M₁.smul_X i d hx

/-- The canonical homogeneous inclusion `ker f ↪ M₁`. -/
def kerIncl (f : GradedSHom M₁ M₂) : GradedSHom (kerGraded f) M₁ where
  toLinearMap := (LinearMap.ker f.toLinearMap).subtype
  map_piece _ {_} hm := hm

end GradedSHom

/-! ### Section 2: Simplices `Fin (q + 1) ↪o Fin (N + 1)` and Monomials `X_σ` -/

/-- A `q`-simplex in `{0, ..., N}` is a strictly increasing map `Fin (q + 1) ↪o Fin (N + 1)`. -/
abbrev Simplex (N q : ℕ) := Fin (q + 1) ↪o Fin (N + 1)

/-- The `j`-th face of a `(q + 1)`-simplex `σ`, deleting the `j`-th vertex `σ j`. -/
def face {N q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) : Simplex N q :=
  (Fin.succAboveOrderEmb j).trans σ

@[simp]
lemma face_apply {N q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) (i : Fin (q + 1)) :
    face σ j i = σ (j.succAbove i) := rfl

/-- Two order embeddings `Fin k ↪o Fin (N + 1)` with the same range are equal. -/
lemma simplex_eq_of_range_eq {N k : ℕ} {σ₁ σ₂ : Fin k ↪o Fin (N + 1)}
    (h : Set.range σ₁ = Set.range σ₂) : σ₁ = σ₂ := by
  have hfin : Finset.univ.image σ₁ = Finset.univ.image σ₂ := by
    ext x
    simpa using Set.ext_iff.mp h x
  have hc₁ : (Finset.univ.image σ₁).card = k := by
    rw [Finset.card_image_of_injective _ σ₁.injective, Finset.card_fin]
  have hc₂ : (Finset.univ.image σ₂).card = k := by
    rw [Finset.card_image_of_injective _ σ₂.injective, Finset.card_fin]
  have h1 : ∀ i, σ₁ i = (Finset.univ.image σ₁).orderEmbOfFin hc₁ i :=
    congrFun (Finset.orderEmbOfFin_unique hc₁
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) σ₁.strictMono)
  have h2 : ∀ i, σ₂ i = (Finset.univ.image σ₂).orderEmbOfFin hc₂ i :=
    congrFun (Finset.orderEmbOfFin_unique hc₂
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) σ₂.strictMono)
  have heq_emb : ∀ (s₁ s₂ : Finset (Fin (N + 1))) (hs : s₁ = s₂)
      (h₁ : s₁.card = k) (h₂ : s₂.card = k) (i : Fin k),
      s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ i := by
    rintro s _ rfl h₁ h₂ i; rfl
  ext i
  rw [h1 i, h2 i]
  exact congrArg Fin.val (heq_emb _ _ hfin hc₁ hc₂ i)

lemma range_face {N q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) :
    Set.range (face σ j) = Set.range σ \ {σ j} := by
  ext x
  simp only [Set.mem_range, face_apply, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨j.succAbove i, rfl⟩, fun h => Fin.succAbove_ne j i (σ.injective h)⟩
  · rintro ⟨⟨k, rfl⟩, hne⟩
    have hkj : k ≠ j := fun h => hne (congrArg σ h)
    rcases Fin.exists_succAbove_eq hkj with ⟨i, hi⟩
    exact ⟨i, by rw [hi]⟩

/-- Simplicial face identity: for `i : Fin (q + 2)` and `j : Fin (q + 3)` with `i.castSucc < j`,
`face (face σ j) i = face (face σ i.castSucc) (j.pred _)`. -/
lemma face_face_of_lt {N q : ℕ} (σ : Simplex N (q + 2))
    (i : Fin (q + 2)) (j : Fin (q + 3)) (hij : i.castSucc < j) :
    face (face σ j) i = face (face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt hij)) := by
  ext k
  simp only [face_apply]
  congr 1
  apply Fin.ext
  have hij_val : i.val < j.val := hij
  by_cases hki : k.castSucc < i
  · have h1 : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k hki
    have hkj : k.castSucc.castSucc < j := by
      simp only [Fin.lt_def, Fin.val_castSucc] at hki ⊢; omega
    have h2 : j.succAbove (i.succAbove k) = k.castSucc.castSucc := by
      rw [h1]; exact Fin.succAbove_of_castSucc_lt j k.castSucc hkj
    have hkjp : k.castSucc < j.pred (Fin.ne_zero_of_lt hij) := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at hki ⊢; omega
    have h3 : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt _ k hkjp
    have h4 : i.castSucc.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove k) =
        k.castSucc.castSucc := by
      rw [h3]; apply Fin.succAbove_of_castSucc_lt
      simp only [Fin.lt_def, Fin.val_castSucc] at hki ⊢; omega
    rw [h2, h4]
  · have h1 : i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k (not_lt.mp hki)
    by_cases hkj : k.succ.castSucc < j
    · have h2 : j.succAbove (i.succAbove k) = k.succ.castSucc := by
        rw [h1]; exact Fin.succAbove_of_castSucc_lt j k.succ hkj
      have hkjp : k.castSucc < j.pred (Fin.ne_zero_of_lt hij) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at hkj ⊢; omega
      have h3 : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ k hkjp
      have h4 : i.castSucc.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove k) =
          k.castSucc.succ := by
        rw [h3]; apply Fin.succAbove_of_le_castSucc
        simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at hki ⊢; omega
      rw [h2, h4]; simp
    · have h2 : j.succAbove (i.succAbove k) = k.succ.succ := by
        rw [h1]; exact Fin.succAbove_of_le_castSucc j k.succ (not_lt.mp hkj)
      have hkjp : j.pred (Fin.ne_zero_of_lt hij) ≤ k.castSucc := by
        simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at hkj ⊢
        omega
      have h3 : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.succ :=
        Fin.succAbove_of_le_castSucc _ k hkjp
      have h4 : i.castSucc.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove k) =
          k.succ.succ := by
        rw [h3]; apply Fin.succAbove_of_le_castSucc
        simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hki ⊢; omega
      rw [h2, h4]

/-- The monomial `X_σ = ∏ i, X_{σ i}` associated to a `q`-simplex `σ`. -/
def simplexProd (K : Type u) [Field K] {N q : ℕ} (σ : Simplex N q) : PolyRing K N :=
  ∏ i : Fin (q + 1), MvPolynomial.X (σ i)

/-- The element `X_σ^k` inside `Submonoid.powers (simplexProd K σ)`. -/
def simplexPow (K : Type u) [Field K] {N q : ℕ} (σ : Simplex N q) (k : ℕ) :
    Submonoid.powers (simplexProd K σ) :=
  ⟨simplexProd K σ ^ k, ⟨k, rfl⟩⟩

@[simp]
lemma coe_simplexPow (K : Type u) [Field K] {N q : ℕ} (σ : Simplex N q) (k : ℕ) :
    (simplexPow K σ k : PolyRing K N) = simplexProd K σ ^ k := rfl

lemma simplexProd_eq_X_mul_face (K : Type u) [Field K] {N q : ℕ}
    (σ : Simplex N (q + 1)) (j : Fin (q + 2)) :
    simplexProd K σ = MvPolynomial.X (σ j) * simplexProd K (face σ j) :=
  Fin.prod_univ_succAbove (fun i => (MvPolynomial.X (σ i) : PolyRing K N)) j

lemma simplexProd_isHomogeneous (K : Type u) [Field K] {N q : ℕ} (σ : Simplex N q) :
    (simplexProd K σ).IsHomogeneous (q + 1) := by
  have h : (∏ i ∈ (Finset.univ : Finset (Fin (q + 1))),
      (MvPolynomial.X (σ i) : PolyRing K N)).IsHomogeneous
      (∑ _i ∈ (Finset.univ : Finset (Fin (q + 1))), 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => MvPolynomial.isHomogeneous_X K (σ i))
  simpa [simplexProd] using h

lemma simplexProd_ne_zero (K : Type u) [Field K] {N q : ℕ} (σ : Simplex N q) :
    simplexProd K σ ≠ 0 := by
  unfold simplexProd
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero (σ i))

/-! ### Section 3: Degree-0 Localizations and the Standard Čech Complex -/

/-- The degree-`0` piece `(M_{X_σ})_0` of the localization of `M` at `X_σ`. -/
structure LocDegZero {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) {q : ℕ} (σ : Simplex N q) where
  val : LocalizedModule (Submonoid.powers (simplexProd K σ)) M.carrier
  prop : ∃ (k : ℕ) (m : M.carrier),
    m ∈ M.piece ((k : ℤ) * (q + 1)) ∧
    val = LocalizedModule.mk m (simplexPow K σ k)

namespace LocDegZero

variable {K : Type u} [Field K] {N : ℕ} {M M₁ M₂ : GradedSModule K N} {q : ℕ} {σ : Simplex N q}

@[ext]
lemma ext {x y : LocDegZero M σ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Constructor for `m / X_σ^k ∈ (M_{X_σ})_0`. -/
def mkFrac (k : ℕ) (m : M.carrier) (hm : m ∈ M.piece ((k : ℤ) * (q + 1))) :
    LocDegZero M σ :=
  ⟨LocalizedModule.mk m (simplexPow K σ k), ⟨k, m, hm, rfl⟩⟩

lemma smul_simplexProd_pow (k : ℕ) (d : ℤ) {m : M.carrier} (hm : m ∈ M.piece d) :
    (simplexProd K σ ^ k) • m ∈ M.piece (d + (k : ℤ) * (q + 1)) := by
  have hhom : (simplexProd K σ ^ k).IsHomogeneous (k * (q + 1)) := by
    simpa [Nat.mul_comm] using (simplexProd_isHomogeneous K σ).pow k
  have h := M.smul_homogeneous hhom d hm
  simpa [Nat.cast_mul, Nat.cast_add] using h

instance : Zero (LocDegZero M σ) where
  zero := ⟨0, ⟨0, 0, by simp, by
    change (0 : LocalizedModule _ _) = LocalizedModule.mk 0 1
    exact (LocalizedModule.zero_mk 1).symm⟩⟩

instance : Add (LocDegZero M σ) where
  add x y := ⟨x.val + y.val, by
    rcases x.prop with ⟨k₁, m₁, hm₁, hx⟩
    rcases y.prop with ⟨k₂, m₂, hm₂, hy⟩
    refine ⟨k₁ + k₂, (simplexProd K σ ^ k₂) • m₁ + (simplexProd K σ ^ k₁) • m₂, ?_, ?_⟩
    · have h1 := smul_simplexProd_pow (σ := σ) k₂ ((k₁ : ℤ) * (q + 1)) hm₁
      have h2 := smul_simplexProd_pow (σ := σ) k₁ ((k₂ : ℤ) * (q + 1)) hm₂
      have heq1 : (k₁ : ℤ) * (q + 1) + (k₂ : ℤ) * (q + 1) = ((k₁ + k₂ : ℕ) : ℤ) * (q + 1) := by
        push_cast; ring
      have heq2 : (k₂ : ℤ) * (q + 1) + (k₁ : ℤ) * (q + 1) = ((k₁ + k₂ : ℕ) : ℤ) * (q + 1) := by
        push_cast; ring
      rw [heq1] at h1; rw [heq2] at h2
      exact (M.piece _).add_mem h1 h2
    · rw [hx, hy, LocalizedModule.mk_add_mk]
      congr 1
      ext
      simp [pow_add]⟩

instance : Neg (LocDegZero M σ) where
  neg x := ⟨-x.val, by
    rcases x.prop with ⟨k, m, hm, hx⟩
    refine ⟨k, -m, (M.piece _).neg_mem hm, ?_⟩
    rw [hx, LocalizedModule.mk_neg]⟩

instance : Sub (LocDegZero M σ) where
  sub x y := x + -y

instance : SMul K (LocDegZero M σ) where
  smul c x := ⟨(MvPolynomial.C c : PolyRing K N) • x.val, by
    rcases x.prop with ⟨k, m, hm, hx⟩
    refine ⟨k, c • m, (M.piece _).smul_mem c hm, ?_⟩
    rw [hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]⟩

@[simp] lemma val_zero : (0 : LocDegZero M σ).val = 0 := rfl
@[simp] lemma val_add (x y : LocDegZero M σ) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_neg (x : LocDegZero M σ) : (-x).val = -x.val := rfl
@[simp] lemma val_sub (x y : LocDegZero M σ) : (x - y).val = x.val - y.val := by
  change x.val + -y.val = x.val - y.val
  rw [sub_eq_add_neg]
@[simp] lemma val_smul (c : K) (x : LocDegZero M σ) :
    (c • x).val = (MvPolynomial.C c : PolyRing K N) • x.val := rfl

instance : AddCommGroup (LocDegZero M σ) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm a.val b.val

instance : Module K (LocDegZero M σ) where
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [map_mul, mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp [smul_add]
  add_smul a b x := by ext; simp [map_add, add_smul]
  zero_smul x := by ext; simp

/-- Helper: `simplexProd K (face σ j) ^ k` acts as a unit on `M_{X_σ}`. -/
lemma isUnit_face_pow (M : GradedSModule K N) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2))
    (k : ℕ) :
    IsUnit ((algebraMap (PolyRing K N)
      (Module.End (PolyRing K N)
        (LocalizedModule (Submonoid.powers (simplexProd K σ)) M.carrier)))
      (simplexProd K (face σ j) ^ k)) := by
  let φ := algebraMap (PolyRing K N)
    (Module.End (PolyRing K N)
      (LocalizedModule (Submonoid.powers (simplexProd K σ)) M.carrier))
  have hunit : IsUnit (φ (simplexProd K σ ^ k)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ)) M.carrier)
      (simplexPow K σ k)
  rcases hunit with ⟨u, hu⟩
  have hdiv : simplexProd K (face σ j) ^ k * (MvPolynomial.X (σ j) : PolyRing K N) ^ k =
      simplexProd K σ ^ k := by
    rw [← mul_pow, mul_comm, ← simplexProd_eq_X_mul_face]
  have hmul : φ (simplexProd K (face σ j) ^ k) * φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k) =
      (u : Module.End _ _) := by
    rw [← map_mul, hdiv, hu]
  have hcomm : Commute (φ (simplexProd K (face σ j) ^ k)) (u : Module.End _ _) := by
    rw [hu]; exact Commute.map (Commute.all _ _) φ
  refine ⟨⟨φ (simplexProd K (face σ j) ^ k),
    φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k) * (u⁻¹ : _), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hmul, Units.mul_inv]
  · have hcomm_inv : Commute (φ (simplexProd K (face σ j) ^ k)) (u⁻¹ : _) :=
      hcomm.units_inv_right
    have hcomm_ab : Commute (φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k))
        (φ (simplexProd K (face σ j) ^ k)) := Commute.map (Commute.all _ _) φ
    calc φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k) * (u⁻¹ : _) *
          φ (simplexProd K (face σ j) ^ k)
        = φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k) *
          (φ (simplexProd K (face σ j) ^ k) * (u⁻¹ : _)) := by
            rw [mul_assoc, hcomm_inv.eq]
      _ = (φ (simplexProd K (face σ j) ^ k) *
          φ ((MvPolynomial.X (σ j) : PolyRing K N) ^ k)) * (u⁻¹ : _) := by
            rw [← mul_assoc, hcomm_ab.eq]
      _ = 1 := by rw [hmul, Units.mul_inv]

/-- The localization restriction map `M_{X_{face σ j}} →ₗ[S] M_{X_σ}`. -/
def resLoc (M : GradedSModule K N) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) :
    LocalizedModule (Submonoid.powers (simplexProd K (face σ j))) M.carrier →ₗ[PolyRing K N]
      LocalizedModule (Submonoid.powers (simplexProd K σ)) M.carrier :=
  IsLocalizedModule.lift (Submonoid.powers (simplexProd K (face σ j)))
    (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K (face σ j))) M.carrier)
    (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ)) M.carrier)
    (by
      rintro ⟨_, k, rfl⟩
      exact isUnit_face_pow M σ j k)

lemma resLoc_mk (M : GradedSModule K N) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2))
    (k : ℕ) (m : M.carrier) :
    resLoc M σ j (LocalizedModule.mk m (simplexPow K (face σ j) k)) =
      LocalizedModule.mk (((MvPolynomial.X (σ j) : PolyRing K N) ^ k) • m) (simplexPow K σ k) := by
  rcases isUnit_face_pow M σ j k with ⟨u, hu⟩
  have hact : u.1
      (resLoc M σ j (LocalizedModule.mk m (simplexPow K (face σ j) k))) =
      u.1
      (LocalizedModule.mk (((MvPolynomial.X (σ j) : PolyRing K N) ^ k) • m) (simplexPow K σ k)) := by
    rw [hu]
    change (simplexProd K (face σ j) ^ k) •
        resLoc M σ j (LocalizedModule.mk m (simplexPow K (face σ j) k)) =
      (simplexProd K (face σ j) ^ k) •
        LocalizedModule.mk (((MvPolynomial.X (σ j) : PolyRing K N) ^ k) • m) (simplexPow K σ k)
    rw [← map_smul, LocalizedModule.smul'_mk]
    have hcancel : LocalizedModule.mk ((simplexProd K (face σ j) ^ k) • m)
        (simplexPow K (face σ j) k) = LocalizedModule.mk m 1 := by
      rw [LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hcancel]
    have hbase : resLoc M σ j (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
      change ((resLoc M σ j).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K (face σ j))) M.carrier)) m =
        LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ)) M.carrier m
      rw [resLoc, IsLocalizedModule.lift_comp]
    rw [hbase, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, one_smul, coe_simplexPow, ← mul_smul]
    have hdiv : simplexProd K (face σ j) ^ k * (MvPolynomial.X (σ j) : PolyRing K N) ^ k =
        simplexProd K σ ^ k := by
      rw [← mul_pow, mul_comm, ← simplexProd_eq_X_mul_face]
    rw [hdiv]
  have hinv := congrArg u.inv hact
  change (u.inv * u.val) (resLoc M σ j (LocalizedModule.mk m (simplexPow K (face σ j) k))) =
    (u.inv * u.val) (LocalizedModule.mk (((MvPolynomial.X (σ j) : PolyRing K N) ^ k) • m)
      (simplexPow K σ k)) at hinv
  simpa [u.inv_val] using hinv

/-- The degree-0 restriction map `(M_{X_{face σ j}})_0 →ₗ[K] (M_{X_σ})_0`. -/
def resMap (M : GradedSModule K N) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) :
    LocDegZero M (face σ j) →ₗ[K] LocDegZero M σ where
  toFun x := ⟨resLoc M σ j x.val, by
    rcases x.prop with ⟨k, m, hm, hx⟩
    refine ⟨k, ((MvPolynomial.X (σ j) : PolyRing K N) ^ k) • m, ?_, ?_⟩
    · have h1 := M.smul_X_pow (σ j) k ((k : ℤ) * (q + 1)) hm
      have heq : (k : ℤ) * (q + 1) + (k : ℤ) = (k : ℤ) * ((q + 1 : ℕ) + 1) := by push_cast; ring
      rwa [heq] at h1
    · rw [hx, resLoc_mk]⟩
  map_add' x y := by ext; exact map_add (resLoc M σ j) x.val y.val
  map_smul' c x := by ext; exact map_smul (resLoc M σ j) (MvPolynomial.C c) x.val

lemma cast_val {σ₁ σ₂ : Simplex N q} (h : σ₁ = σ₂) (x : LocDegZero M σ₁)
    (k : ℕ) (m : M.carrier) (hx : x.val = LocalizedModule.mk m (simplexPow K σ₁ k)) :
    (cast (congrArg (LocDegZero M) h) x).val = LocalizedModule.mk m (simplexPow K σ₂ k) := by
  subst h; exact hx

/-- Functoriality of restriction maps on double faces `face (face σ j) i`. -/
lemma resMap_resMap_of_lt (M : GradedSModule K N) {q : ℕ} (σ : Simplex N (q + 2))
    (i : Fin (q + 2)) (j : Fin (q + 3)) (hij : i.castSucc < j)
    (x : LocDegZero M (face (face σ j) i)) :
    resMap M σ j (resMap M (face σ j) i x) =
      resMap M σ i.castSucc (resMap M (face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt hij))
        (cast (congrArg (LocDegZero M) (face_face_of_lt σ i j hij)) x)) := by
  ext
  rcases x.prop with ⟨k, m, hm, hx⟩
  change resLoc M σ j (resLoc M (face σ j) i x.val) =
    resLoc M σ i.castSucc (resLoc M (face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt hij))
      (cast (congrArg (LocDegZero M) (face_face_of_lt σ i j hij)) x).val)
  have hcast := cast_val (face_face_of_lt σ i j hij) x k m hx
  rw [hx, hcast, resLoc_mk, resLoc_mk, resLoc_mk, resLoc_mk]
  have h1 : face σ j i = σ i.castSucc := by
    simp only [face_apply, Fin.succAbove, hij, ↓reduceIte]
  have h2 : face σ i.castSucc (j.pred (Fin.ne_zero_of_lt hij)) = σ j := by
    simp only [face_apply, Fin.succAbove]
    have hnot : ¬ (j.pred (Fin.ne_zero_of_lt hij)).castSucc < i.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
      have : i.val < j.val := hij
      omega
    simp only [hnot, ↓reduceIte, Fin.succ_pred]
  rw [h1, h2, ← mul_smul, ← mul_smul, mul_comm]

/-- Functoriality of `LocDegZero` under homogeneous morphisms `f : M₁ → M₂`. -/
def mapLoc (f : GradedSHom M₁ M₂) {q : ℕ} (σ : Simplex N q) :
    LocalizedModule (Submonoid.powers (simplexProd K σ)) M₁.carrier →ₗ[PolyRing K N]
      LocalizedModule (Submonoid.powers (simplexProd K σ)) M₂.carrier :=
  IsLocalizedModule.map (Submonoid.powers (simplexProd K σ))
    (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ)) M₁.carrier)
    (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ)) M₂.carrier)
    f.toLinearMap

lemma mapLoc_mk (f : GradedSHom M₁ M₂) {q : ℕ} (σ : Simplex N q)
    (m : M₁.carrier) (s : Submonoid.powers (simplexProd K σ)) :
    mapLoc f σ (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := by
  have h1 : LocalizedModule.mk m s =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ))
        M₁.carrier) m s := by
    symm
    exact (IsLocalizedModule.mk'_eq_iff (f := LocalizedModule.mkLinearMap _ M₁.carrier)).mpr
      (by
        change LocalizedModule.mk m 1 = (s : PolyRing K N) • LocalizedModule.mk m s
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩)
  have h2 : LocalizedModule.mk (f m) s =
      IsLocalizedModule.mk' (LocalizedModule.mkLinearMap (Submonoid.powers (simplexProd K σ))
        M₂.carrier) (f m) s := by
    symm
    exact (IsLocalizedModule.mk'_eq_iff (f := LocalizedModule.mkLinearMap _ M₂.carrier)).mpr
      (by
        change LocalizedModule.mk (f m) 1 = (s : PolyRing K N) • LocalizedModule.mk (f m) s
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩)
  rw [h1, h2]
  exact IsLocalizedModule.map_mk' _ _ _ _ _ _

/-- Induced `K`-linear map `(M₁,_{X_σ})_0 →ₗ[K] (M₂,_{X_σ})_0`. -/
def map (f : GradedSHom M₁ M₂) {q : ℕ} (σ : Simplex N q) :
    LocDegZero M₁ σ →ₗ[K] LocDegZero M₂ σ where
  toFun x := ⟨mapLoc f σ x.val, by
    rcases x.prop with ⟨k, m, hm, hx⟩
    exact ⟨k, f m, f.map_piece _ hm, by rw [hx, mapLoc_mk]⟩⟩
  map_add' x y := by ext; exact map_add (mapLoc f σ) x.val y.val
  map_smul' c x := by ext; exact map_smul (mapLoc f σ) (MvPolynomial.C c) x.val

lemma map_resMap (f : GradedSHom M₁ M₂) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2))
    (x : LocDegZero M₁ (face σ j)) :
    map f σ (resMap M₁ σ j x) = resMap M₂ σ j (map f (face σ j) x) := by
  ext
  rcases x.prop with ⟨k, m, hm, hx⟩
  change mapLoc f σ (resLoc M₁ σ j x.val) = resLoc M₂ σ j (mapLoc f (face σ j) x.val)
  rw [hx, resLoc_mk, mapLoc_mk, mapLoc_mk, resLoc_mk, f.toLinearMap.map_smul]

end LocDegZero

/-- The `q`-th Čech cochain group `C^q(M) = ∏_{σ : Simplex N q} (M_{X_σ})_0`. -/
abbrev CechCochain {K : Type u} [Field K] {N : ℕ} (M : GradedSModule K N) (q : ℕ) :=
  ∀ σ : Simplex N q, LocDegZero M σ

lemma cast_cochain {K : Type u} [Field K] {N : ℕ} {M : GradedSModule K N} {q : ℕ}
    (c : CechCochain M q) {σ₁ σ₂ : Simplex N q} (h : σ₁ = σ₂) :
    cast (congrArg (LocDegZero M) h) (c σ₁) = c σ₂ := by
  subst h; rfl

/-- The Čech differential `d^q : C^q(M) →ₗ[K] C^{q+1}(M)` with alternating signs `(-1)^j`. -/
def cechDiff {K : Type u} [Field K] {N : ℕ} (M : GradedSModule K N) (q : ℕ) :
    CechCochain M q →ₗ[K] CechCochain M (q + 1) where
  toFun c σ := ∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) • LocDegZero.resMap M σ j (c (face σ j))
  map_add' c₁ c₂ := by
    ext σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext σ
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_comm a, Finset.smul_sum]

/-- The fundamental cochain complex identity `d^{q+1} ∘ d^q = 0`. -/
theorem cechDiff_comp_cechDiff {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (q : ℕ) :
    (cechDiff M (q + 1)).comp (cechDiff M q) = 0 := by
  ext c σ
  change (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) •
    LocDegZero.resMap M σ j
      (∑ i : Fin (q + 2), ((-1 : K) ^ (i : ℕ)) •
        LocDegZero.resMap M (face σ j) i (c (face (face σ j) i)))).val = 0
  have hsum : (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) •
      LocDegZero.resMap M σ j
        (∑ i : Fin (q + 2), ((-1 : K) ^ (i : ℕ)) •
          LocDegZero.resMap M (face σ j) i (c (face (face σ j) i)))) = 0 := by
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add]
    let f : Fin (q + 3) × Fin (q + 2) → LocDegZero M σ := fun p =>
      ((-1 : K) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
        LocDegZero.resMap M σ p.1 (LocDegZero.resMap M (face σ p.1) p.2 (c (face (face σ p.1) p.2)))
    change ∑ j : Fin (q + 3), ∑ i : Fin (q + 2), f (j, i) = 0
    rw [← Fintype.sum_prod_type']
    let S₁ : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter (fun p => p.2.castSucc < p.1)
    let S₂ : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter (fun p => ¬ p.2.castSucc < p.1)
    have hsplit : ∑ p : Fin (q + 3) × Fin (q + 2), f p =
        (∑ p ∈ S₁, f p) + (∑ p ∈ S₂, f p) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hbij : ∑ p ∈ S₁, f p = ∑ p ∈ S₂, (-f p) := by
      refine Finset.sum_nbij'
        (fun p => if h : p.2.castSucc < p.1 then (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h))
          else p)
        (fun p => if h : p.1 ≤ p.2.castSucc then (p.2.succ, p.1.castPred (by
          intro hlast
          have h1 : p.1.val ≤ p.2.val := h
          have h2 : p.1.val = q + 2 := congrArg Fin.val hlast
          omega)) else p)
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨j, i⟩ hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
        simp only [hp, ↓reduceDIte, Fin.le_def, Fin.val_castSucc, Fin.val_pred]
        have : i.val < j.val := hp
        omega
      · intro ⟨j, i⟩ hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
        simp only [hp, ↓reduceDIte, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
        have : j.val ≤ i.val := hp
        omega
      · intro ⟨j, i⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [hp, ↓reduceDIte]
        have hle : i.castSucc ≤ (j.pred (Fin.ne_zero_of_lt hp)).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
          have : i.val < j.val := hp
          omega
        simp only [hle, ↓reduceDIte]
        ext <;> simp
      · intro ⟨j, i⟩ hp
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
        simp only [hp, ↓reduceDIte]
        have hlt : (j.castPred (by intro hlast; have : j.val ≤ i.val := hp; have h2 := congrArg Fin.val hlast; simp at h2; omega)).castSucc < i.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
          have : j.val ≤ i.val := hp
          omega
        simp only [hlt, ↓reduceDIte]
        ext <;> simp
      · intro ⟨j, i⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [hp, ↓reduceDIte, f]
        have hres := LocDegZero.resMap_resMap_of_lt M σ i j hp (c (face (face σ j) i))
        rw [cast_cochain c (face_face_of_lt σ i j hp)] at hres
        rw [hres, ← neg_smul]
        congr 1
        have hpos : 0 < j.val := Nat.zero_lt_of_lt hp
        have hpow : (j : ℕ) + (i : ℕ) = (i.castSucc : ℕ) + (j.pred (Fin.ne_zero_of_lt hp) : ℕ) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_pred]; omega
        rw [hpow, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  rw [hsum]; rfl

/-- The `q`-th Čech cohomology group `H^q(ℙ^N, M)` on the standard affine cover.
For `q ≥ 1`, this is `ker(d^q) ⧸ im(d^{q-1})`. -/
def CechH {K : Type u} [Field K] {N : ℕ} (q : ℕ) (M : GradedSModule K N) : Type u :=
  match q with
  | 0 => LinearMap.ker (cechDiff M 0)
  | q' + 1 =>
      LinearMap.ker (cechDiff M (q' + 1)) ⧸
        (LinearMap.range (cechDiff M q')).comap (LinearMap.ker (cechDiff M (q' + 1))).subtype

/-- Characterization of `H^{q+1}(ℙ^N, M) = 0`: every `(q+1)`-cocycle is a coboundary. -/
lemma cechH_succ_subsingleton_iff {K : Type u} [Field K] {N : ℕ}
    (q : ℕ) (M : GradedSModule K N) :
    Subsingleton (CechH (q + 1) M) ↔
      ∀ c : CechCochain M (q + 1), cechDiff M (q + 1) c = 0 →
        ∃ b : CechCochain M q, cechDiff M q b = c := by
  unfold CechH
  constructor
  · intro hsub c hc
    have heq : (Submodule.Quotient.mk ⟨c, hc⟩ :
        LinearMap.ker (cechDiff M (q + 1)) ⧸
          (LinearMap.range (cechDiff M q)).comap
            (LinearMap.ker (cechDiff M (q + 1))).subtype) = 0 :=
      Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at heq
    exact heq
  · intro h
    refine ⟨fun x y => ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [Submodule.Quotient.eq]
        have hxy : cechDiff M (q + 1) (x.1 - y.1) = 0 := by
          rw [map_sub, x.2, y.2, sub_self]
        exact h (x.1 - y.1) hxy

/-! ### Section 4: Core Theorem 1 (Dimension Vanishing) and Core Theorem 2 (Exactness) -/

/-- **Core Theorem 1 (Dimension Vanishing):** For `q > N`, `H^q(ℙ^N, M) = 0`, because
there are no strictly increasing maps `Fin (q + 1) ↪o Fin (N + 1)`. -/
theorem cechH_subsingleton_of_gt {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) {q : ℕ} (hq : N < q) :
    Subsingleton (CechH q M) := by
  have hempty : IsEmpty (Simplex N q) := by
    refine ⟨fun σ => ?_⟩
    have hcard := Fintype.card_le_of_injective σ σ.injective
    simp only [Fintype.card_fin] at hcard
    omega
  cases q with
  | zero => omega
  | succ q' =>
    rw [cechH_succ_subsingleton_iff]
    intro c _
    refine ⟨0, ?_⟩
    ext σ
    exact hempty.elim σ

/-- Induced cochain map `C^q(M₁) →ₗ[K] C^q(M₂)` for a homogeneous morphism `f : M₁ → M₂`. -/
def cechMap {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}
    (f : GradedSHom M₁ M₂) (q : ℕ) :
    CechCochain M₁ q →ₗ[K] CechCochain M₂ q where
  toFun c σ := LocDegZero.map f σ (c σ)
  map_add' c₁ c₂ := funext fun σ => map_add (LocDegZero.map f σ) (c₁ σ) (c₂ σ)
  map_smul' a c := funext fun σ => map_smul (LocDegZero.map f σ) a (c σ)

lemma cechMap_cechDiff {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}
    (f : GradedSHom M₁ M₂) (q : ℕ) (c : CechCochain M₁ q) :
    cechMap f (q + 1) (cechDiff M₁ q c) = cechDiff M₂ q (cechMap f q c) := by
  ext σ
  change (LocDegZero.map f σ (∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) •
    LocDegZero.resMap M₁ σ j (c (face σ j)))).val = _
  rw [map_sum]
  simp_rw [map_smul, LocDegZero.map_resMap]
  rfl

lemma locDegZero_map_injective {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}
    (f : GradedSHom M₁ M₂) (hf : Function.Injective f) {q : ℕ} (σ : Simplex N q) :
    Function.Injective (LocDegZero.map f σ) := by
  intro x y hxy
  ext
  rcases x.prop with ⟨k₁, m₁, hm₁, hx⟩
  rcases y.prop with ⟨k₂, m₂, hm₂, hy⟩
  have hval : LocDegZero.mapLoc f σ x.val = LocDegZero.mapLoc f σ y.val := congrArg LocDegZero.val hxy
  rw [hx, hy, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocalizedModule.mk_eq] at hval
  rcases hval with ⟨u, hu⟩
  rw [hx, hy, LocalizedModule.mk_eq]
  refine ⟨u, ?_⟩
  apply hf
  simpa only [Submonoid.smul_def, f.toLinearMap.map_smul] using hu

lemma locDegZero_map_surjective {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}
    (g : GradedSHom M₁ M₂) (hg : Function.Surjective g) {q : ℕ} (σ : Simplex N q) :
    Function.Surjective (LocDegZero.map g σ) := by
  intro y
  rcases y.prop with ⟨k, m₂, hm₂, hy⟩
  rcases hg m₂ with ⟨m₁, hm₁⟩
  refine ⟨LocDegZero.mkFrac k (M₁.proj ((k : ℤ) * (q + 1)) m₁) (M₁.proj_mem _ _), ?_⟩
  ext
  change LocDegZero.mapLoc g σ (LocalizedModule.mk (M₁.proj ((k : ℤ) * (q + 1)) m₁) _) = y.val
  rw [LocDegZero.mapLoc_mk, g.map_proj, hm₁, M₂.proj_of_mem hm₂]
  simp only [↓reduceIte, hy]

lemma locDegZero_exact {K : Type u} [Field K] {N : ℕ} {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    {q : ℕ} (σ : Simplex N q) (x : LocDegZero M σ) (hx : LocDegZero.map g σ x = 0) :
    ∃ x' : LocDegZero M' σ, LocDegZero.map f σ x' = x := by
  rcases x.prop with ⟨k, m, hm, hxv⟩
  have h0 : LocDegZero.mapLoc g σ x.val = 0 := congrArg LocDegZero.val hx
  rw [hxv, LocDegZero.mapLoc_mk] at h0
  have h0' : LocalizedModule.mk (g m) (simplexPow K σ k) =
      LocalizedModule.mk (0 : M''.carrier) (1 : Submonoid.powers (simplexProd K σ)) :=
    h0.trans (LocalizedModule.zero_mk 1).symm
  rw [LocalizedModule.mk_eq] at h0'
  rcases h0' with ⟨⟨_, r, rfl⟩, hu⟩
  simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
  have hgm : g ((simplexProd K σ ^ r) • m) = 0 := by
    rw [g.toLinearMap.map_smul]; exact hu
  rcases (hexact _).mp hgm with ⟨m', hm'⟩
  let d : ℤ := ((k + r : ℕ) : ℤ) * (q + 1)
  have hdeg : (simplexProd K σ ^ r) • m ∈ M.piece d := by
    have h1 := LocDegZero.smul_simplexProd_pow (σ := σ) r ((k : ℤ) * (q + 1)) hm
    have heq : (k : ℤ) * (q + 1) + (r : ℤ) * (q + 1) = d := by
      simp only [d]; push_cast; ring
    rwa [heq] at h1
  refine ⟨LocDegZero.mkFrac (k + r) (M'.proj d m') (M'.proj_mem d m'), ?_⟩
  ext
  change LocDegZero.mapLoc f σ (LocalizedModule.mk (M'.proj d m') _) = x.val
  rw [LocDegZero.mapLoc_mk, f.map_proj, hm', M.proj_of_mem hdeg]
  simp only [↓reduceIte]
  rw [hxv, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, coe_simplexPow, pow_add, mul_smul]

/-- **Core Theorem 2 (Exactness / Connecting Homomorphism):** For any short exact sequence
`0 → M' --f--> M --g--> M'' → 0` of `ℤ`-graded `S`-modules and any `q ≥ 1`, if
`H^q(ℙ^N, M) = 0` and `H^{q+1}(ℙ^N, M') = 0`, then `H^q(ℙ^N, M'') = 0`. -/
theorem cechH_subsingleton_of_ses {K : Type u} [Field K] {N : ℕ}
    {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    {q : ℕ} (hq : 1 ≤ q)
    (hM : Subsingleton (CechH q M))
    (hM' : Subsingleton (CechH (q + 1) M')) :
    Subsingleton (CechH q M'') := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [cechH_succ_subsingleton_iff] at hM hM' ⊢
    intro c'' hc''
    have hlift : ∀ σ, ∃ x : LocDegZero M σ, LocDegZero.map g σ x = c'' σ :=
      fun σ => locDegZero_map_surjective g hg σ (c'' σ)
    choose c hc using hlift
    have hgc : cechMap g (q' + 1) c = c'' := funext hc
    have hgdc : cechMap g (q' + 2) (cechDiff M (q' + 1) c) = 0 := by
      rw [cechMap_cechDiff, hgc, hc'']
    have hpull : ∀ σ, ∃ a : LocDegZero M' σ,
        LocDegZero.map f σ a = cechDiff M (q' + 1) c σ :=
      fun σ => locDegZero_exact f g hexact σ _ (congrFun hgdc σ)
    choose a' ha' using hpull
    have hfa' : cechMap f (q' + 2) a' = cechDiff M (q' + 1) c := funext ha'
    have hda' : cechDiff M' (q' + 2) a' = 0 := by
      ext σ
      apply congrArg LocDegZero.val
      apply locDegZero_map_injective f hf σ
      have h1 : cechMap f (q' + 3) (cechDiff M' (q' + 2) a') = 0 := by
        rw [cechMap_cechDiff, hfa']
        have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M (q' + 1)) c
        simpa [LinearMap.comp_apply] using hdd
      exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
    rcases hM' a' hda' with ⟨b', hb'⟩
    let c₁ : CechCochain M (q' + 1) := c - cechMap f (q' + 1) b'
    have hdc₁ : cechDiff M (q' + 1) c₁ = 0 := by
      simp only [c₁, map_sub, ← cechMap_cechDiff, hb', hfa', sub_self]
    rcases hM c₁ hdc₁ with ⟨b, hb⟩
    refine ⟨cechMap g q' b, ?_⟩
    rw [← cechMap_cechDiff, hb]
    ext σ
    have hgf : LocDegZero.map g σ (LocDegZero.map f σ (b' σ)) = 0 := by
      ext
      rcases (b' σ).prop with ⟨k, m', _, hbm'⟩
      change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (b' σ).val) = 0
      rw [hbm', LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
      have hgm' : g (f m') = 0 := (hexact (f m')).mpr ⟨m', rfl⟩
      rw [hgm', LocalizedModule.zero_mk]
    change (LocDegZero.map g σ (c σ - LocDegZero.map f σ (b' σ))).val = (c'' σ).val
    rw [map_sub, hgf, sub_zero, hc σ]

/-! ### Section 5: Core Theorem 3 — Base Case `H^q(ℙ^N, O(n)) = 0` (`q ≥ 1, n ≥ 0`) -/

section BaseCase

variable {K : Type u} [Field K] {N : ℕ}

/-- Laurent exponent vectors `e : Fin (N + 1) → ℤ` of total degree `n`. -/
abbrev LaurentExp (N : ℕ) (n : ℤ) := { e : Fin (N + 1) → ℤ // ∑ i, e i = n }

/-- An exponent vector `e` is valid on `D_+(X_σ)` iff `e i ≥ 0` for all `i ∉ range σ`. -/
def ValidExp {q : ℕ} (σ : Simplex N q) (e : Fin (N + 1) → ℤ) : Prop :=
  ∀ i : Fin (N + 1), i ∉ Set.range σ → 0 ≤ e i

/-- Shift a polynomial exponent vector `m : Fin (N + 1) →₀ ℕ` by dividing by `X_σ^k`. -/
def shiftExp {q : ℕ} (σ : Simplex N q) (k : ℕ) (m : Fin (N + 1) →₀ ℕ) : Fin (N + 1) → ℤ :=
  fun i => (m i : ℤ) - if i ∈ Set.range σ then (k : ℤ) else 0

lemma sum_ite_range_simplex {q : ℕ} (σ : Simplex N q) (k : ℕ) :
    ∑ i : Fin (N + 1), (if i ∈ Set.range σ then (k : ℤ) else 0) = (k : ℤ) * (q + 1) := by
  classical
  have hcard : (Finset.univ.filter (fun i : Fin (N + 1) => i ∈ Set.range σ)).card = q + 1 := by
    have heq : Finset.univ.filter (fun i : Fin (N + 1) => i ∈ Set.range σ) =
        Finset.univ.image σ := by
      ext i; simp
    rw [heq, Finset.card_image_of_injective _ σ.injective, Finset.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast; ring

lemma sum_shiftExp {q : ℕ} {n : ℤ} (σ : Simplex N q) (k : ℕ) (m : Fin (N + 1) →₀ ℕ)
    (hm : ((m.sum fun _ a => a : ℕ) : ℤ) = (k : ℤ) * (q + 1) + n) :
    ∑ i : Fin (N + 1), shiftExp σ k m i = n := by
  unfold shiftExp
  rw [Finset.sum_sub_distrib, sum_ite_range_simplex]
  have hmsum : ∑ i : Fin (N + 1), (m i : ℤ) = ((m.sum fun _ a => a : ℕ) : ℤ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    push_cast; rfl
  rw [hmsum, hm]; ring

/-- Exponent vector of `X_σ^k` as a `Fin (N + 1) →₀ ℕ`. -/
def simplexExp {q : ℕ} (σ : Simplex N q) (k : ℕ) : Fin (N + 1) →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun i => if i ∈ Set.range σ then k else 0)
    (fun _ _ => Finset.mem_univ _)

lemma simplexProd_pow_eq_monomial {q : ℕ} (σ : Simplex N q) (k : ℕ) :
    (simplexProd K σ) ^ k = MvPolynomial.monomial (simplexExp σ k) (1 : K) := by
  unfold simplexProd
  rw [← Finset.prod_pow, MvPolynomial.monomial_eq, map_one, one_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hsplit : ∏ i : Fin (N + 1), (MvPolynomial.X i : PolyRing K N) ^ (simplexExp σ k i) =
      ∏ i ∈ Finset.univ.image σ, (MvPolynomial.X i : PolyRing K N) ^ k := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image σ))]
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
      simp [simplexExp, hi]
    · intro i _ hi
      have hnot : i ∉ Set.range σ := by simpa using hi
      simp only [simplexExp, Finsupp.onFinset_apply, hnot, ↓reduceIte, pow_zero]
  rw [hsplit, Finset.prod_image (fun a _ b _ h => σ.injective h)]

/-- Coefficient of Laurent monomial `e` in a specific representative `p / X_σ^k`. -/
def laurentCoeffRep {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    (k : ℕ) (p : PolyRing K N) : K :=
  if ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 then
    p.coeff
      (Finsupp.onFinset Finset.univ
        (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _))
  else 0

/-- Extract the coefficient of Laurent monomial `e` in `p / X_σ^k`. -/
def laurentCoeffAt {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ) : K :=
  laurentCoeffRep σ e x.prop.choose x.prop.choose_spec.choose

/-- Well-definedness of `laurentCoeffRep` on equal fractions `p₀ / X_σ^{k₀} = p / X_σ^k`. -/
lemma laurentCoeffRep_eq_of_mk_eq {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    {k₀ k : ℕ} {p₀ p : PolyRing K N}
    (heq : LocalizedModule.mk (M := PolyRing K N) p₀ (simplexPow K σ k₀) =
      LocalizedModule.mk (M := PolyRing K N) p (simplexPow K σ k)) :
    laurentCoeffRep σ e k₀ p₀ = laurentCoeffRep σ e k p := by
  unfold laurentCoeffRep
  rw [LocalizedModule.mk_eq] at heq
  rcases heq with ⟨⟨_, r, rfl⟩, hu⟩
  change simplexProd K σ ^ r * (simplexProd K σ ^ k * p₀) =
      simplexProd K σ ^ r * (simplexProd K σ ^ k₀ * p) at hu
  have hcancel : simplexProd K σ ^ k * p₀ = simplexProd K σ ^ k₀ * p :=
    mul_left_cancel₀ (pow_ne_zero r (simplexProd_ne_zero K σ)) hu
  have hcoeff_mul : ∀ (k₂ : ℕ) (q₁ : PolyRing K N) (m : Fin (N + 1) →₀ ℕ),
      (simplexProd K σ ^ k₂ * q₁).coeff (m + simplexExp σ k₂) = q₁.coeff m := by
    intro k₂ q₁ m
    rw [simplexProd_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    simp
  by_cases h₀ : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k₀ : ℤ) else 0
  · by_cases h₁ : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0
    · simp only [h₀, h₁, implies_true, ↓reduceIte]
      let m₀ : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ
        (fun i => (e.1 i + if i ∈ Set.range σ then (k₀ : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _)
      let m₁ : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ
        (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _)
      have hm_eq : m₀ + simplexExp σ k = m₁ + simplexExp σ k₀ := by
        ext i
        simp only [Finsupp.add_apply, m₀, m₁, simplexExp, Finsupp.onFinset_apply]
        have hi₀ := h₀ i
        have hi₁ := h₁ i
        split_ifs <;> omega
      rw [← hcoeff_mul k p₀ m₀, hm_eq, hcancel, hcoeff_mul k₀ p m₁]
    · simp only [h₀, h₁, implies_true, ↓reduceIte]
      push Not at h₁
      rcases h₁ with ⟨i, hi⟩
      let m₀ : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ
        (fun j => (e.1 j + if j ∈ Set.range σ then (k₀ : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _)
      rw [← hcoeff_mul k p₀ m₀, hcancel, simplexProd_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ simplexExp σ k₀ ≤ m₀ + simplexExp σ k := by
        intro hle
        have hlei : simplexExp σ k₀ i ≤ (m₀ + simplexExp σ k) i := hle i
        simp only [Finsupp.add_apply, m₀, simplexExp, Finsupp.onFinset_apply] at hlei
        have hi₀ := h₀ i
        split_ifs at hi hi₀ hlei <;> omega
      simp only [hnotle, ↓reduceIte]
  · by_cases h₁ : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0
    · simp only [h₀, h₁, implies_true, ↓reduceIte]
      push Not at h₀
      rcases h₀ with ⟨i, hi⟩
      let m₁ : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ
        (fun j => (e.1 j + if j ∈ Set.range σ then (k : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _)
      symm
      rw [← hcoeff_mul k₀ p m₁, ← hcancel, simplexProd_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ simplexExp σ k ≤ m₁ + simplexExp σ k₀ := by
        intro hle
        have hlei : simplexExp σ k i ≤ (m₁ + simplexExp σ k₀) i := hle i
        simp only [Finsupp.add_apply, m₁, simplexExp, Finsupp.onFinset_apply] at hlei
        have hi₁ := h₁ i
        split_ifs at hi hi₁ hlei <;> omega
      simp only [hnotle, ↓reduceIte]
    · simp only [h₀, h₁, ↓reduceIte]

/-- Key well-definedness lemma: `laurentCoeffAt σ e` does not depend on the representative
`p / X_σ^k` of `x`. -/
lemma laurentCoeffAt_eq_of_mk {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ)
    (k : ℕ) (p : PolyRing K N)
    (hx : (x.val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk p (simplexPow K σ k)) :
    laurentCoeffAt σ e x =
      if ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 then
        p.coeff
          (Finsupp.onFinset Finset.univ
            (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
            (fun _ _ => Finset.mem_univ _))
      else 0 :=
  laurentCoeffRep_eq_of_mk_eq σ e (x.prop.choose_spec.choose_spec.2.symm.trans hx)

lemma laurentCoeffAt_zero {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n) :
    laurentCoeffAt (K := K) σ e 0 = 0 := by
  rw [laurentCoeffAt_eq_of_mk σ e 0 0 (0 : PolyRing K N) (by
    change (0 : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk (0 : PolyRing K N) 1
    exact (LocalizedModule.zero_mk 1).symm)]
  simp

lemma laurentCoeffAt_add {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    (x y : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ) :
    laurentCoeffAt σ e (x + y) = laurentCoeffAt σ e x + laurentCoeffAt σ e y := by
  rcases x.prop with ⟨k₁, p₁, hp₁, hx⟩
  rcases y.prop with ⟨k₂, p₂, hp₂, hy⟩
  let q₁ : PolyRing K N := p₁
  let q₂ : PolyRing K N := p₂
  have hxy : ((x + y).val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk (simplexProd K σ ^ k₂ * q₁ + simplexProd K σ ^ k₁ * q₂)
        (simplexPow K σ (k₁ + k₂)) := by
    have h1 : (x + y).val = x.val + y.val := rfl
    rw [h1, hx, hy, LocalizedModule.mk_add_mk]
    have hpow : simplexPow K σ k₁ * simplexPow K σ k₂ = simplexPow K σ (k₁ + k₂) := by
      ext; simp [pow_add]
    rw [hpow]; rfl
  have hx' : (x.val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk (simplexProd K σ ^ k₂ * q₁) (simplexPow K σ (k₁ + k₂)) := by
    have h1 : LocalizedModule.mk q₁ (simplexPow K σ k₁) =
        LocalizedModule.mk (simplexProd K σ ^ k₂ * q₁) (simplexPow K σ (k₁ + k₂)) := by
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, coe_simplexPow, smul_eq_mul, pow_add]
      ring
    exact hx.trans h1
  have hy' : (y.val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk (simplexProd K σ ^ k₁ * q₂) (simplexPow K σ (k₁ + k₂)) := by
    have h1 : LocalizedModule.mk q₂ (simplexPow K σ k₂) =
        LocalizedModule.mk (simplexProd K σ ^ k₁ * q₂) (simplexPow K σ (k₁ + k₂)) := by
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, coe_simplexPow, smul_eq_mul, pow_add]
      ring
    exact hy.trans h1
  rw [laurentCoeffAt_eq_of_mk σ e (x + y) (k₁ + k₂) _ hxy,
    laurentCoeffAt_eq_of_mk σ e x (k₁ + k₂) _ hx',
    laurentCoeffAt_eq_of_mk σ e y (k₁ + k₂) _ hy']
  split_ifs <;> simp

lemma laurentCoeffAt_smul {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n) (c : K)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ) :
    laurentCoeffAt σ e (c • x) = c * laurentCoeffAt σ e x := by
  rcases x.prop with ⟨k, p, hp, hx⟩
  let q₀ : PolyRing K N := p
  have hcx : ((c • x).val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk (MvPolynomial.C c * q₀) (simplexPow K σ k) := by
    have h1 : (c • x).val = (MvPolynomial.C c : PolyRing K N) • x.val := rfl
    rw [h1, hx, LocalizedModule.smul'_mk]; rfl
  rw [laurentCoeffAt_eq_of_mk σ e (c • x) k _ hcx,
    laurentCoeffAt_eq_of_mk σ e x k q₀ hx]
  split_ifs
  · exact MvPolynomial.coeff_C_mul (a := c) (p := q₀) _
  · simp

lemma laurentCoeffAt_eq_zero_of_not_valid {q : ℕ} {n : ℤ} (σ : Simplex N q) (e : LaurentExp N n)
    (hnot : ¬ ValidExp σ e.1)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ) :
    laurentCoeffAt σ e x = 0 := by
  rcases x.prop with ⟨k, p, hp, hx⟩
  rw [laurentCoeffAt_eq_of_mk σ e x k p hx]
  have hneg : ¬ ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 := by
    intro h
    apply hnot
    intro i hi
    simpa [hi] using h i
  simp only [hneg, ↓reduceIte]

/-- `laurentCoeffAt` is invariant under restriction maps `resMap`! -/
lemma laurentCoeffAt_resMap {q : ℕ} {n : ℤ} (σ : Simplex N (q + 1)) (j : Fin (q + 2))
    (e : LaurentExp N n)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) (face σ j)) :
    laurentCoeffAt σ e (LocDegZero.resMap _ σ j x) = laurentCoeffAt (face σ j) e x := by
  rcases x.prop with ⟨k, p, hp, hx⟩
  let q₀ : PolyRing K N := p
  have hres : ((LocDegZero.resMap _ σ j x).val :
      LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk ((MvPolynomial.X (σ j) : PolyRing K N) ^ k * q₀)
        (simplexPow K σ k) := by
    change LocDegZero.resLoc _ σ j x.val = _
    rw [hx, LocDegZero.resLoc_mk]; rfl
  rw [laurentCoeffAt_eq_of_mk σ e _ k _ hres, laurentCoeffAt_eq_of_mk (face σ j) e x k q₀ hx]
  have hXpow : (MvPolynomial.X (σ j) : PolyRing K N) ^ k =
      MvPolynomial.monomial (Finsupp.single (σ j) k) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  by_cases h1 : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0
  · by_cases h2 : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range (face σ j) then (k : ℤ) else 0
    · simp only [h1, h2, implies_true, ↓reduceIte]
      rw [hXpow, MvPolynomial.coeff_monomial_mul']
      have hle : Finsupp.single (σ j) k ≤ Finsupp.onFinset Finset.univ
          (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
          (fun _ _ => Finset.mem_univ _) := by
        intro i
        by_cases hij : i = σ j
        · subst hij
          simp only [Finsupp.single_eq_same, Finsupp.onFinset_apply]
          have hnot : σ j ∉ Set.range (face σ j) := by rw [range_face]; simp
          have hmem : σ j ∈ Set.range σ := ⟨j, rfl⟩
          have he2 := h2 (σ j)
          simp only [hnot, ↓reduceIte, add_zero] at he2
          simp only [hmem, ↓reduceIte]
          omega
        · simp [Ne.symm hij]
      simp only [hle, ↓reduceIte, one_mul]
      congr 1
      ext i
      simp only [Finsupp.tsub_apply, Finsupp.onFinset_apply]
      by_cases hij : i = σ j
      · subst hij
        have hnot : σ j ∉ Set.range (face σ j) := by rw [range_face]; simp
        have hmem : σ j ∈ Set.range σ := ⟨j, rfl⟩
        have he2 := h2 (σ j)
        simp only [hnot, ↓reduceIte, add_zero] at he2
        simp only [hnot, hmem, ↓reduceIte, add_zero, Finsupp.single_eq_same]
        omega
      · have hiff : i ∈ Set.range (face σ j) ↔ i ∈ Set.range σ := by
          rw [range_face]; simp [hij]
        simp [Ne.symm hij, hiff]
    · simp only [h1, h2, implies_true, ↓reduceIte]
      rw [hXpow, MvPolynomial.coeff_monomial_mul']
      push Not at h2
      rcases h2 with ⟨i, hi⟩
      have hij : i = σ j := by
        by_contra hne
        have hiff : i ∈ Set.range (face σ j) ↔ i ∈ Set.range σ := by
          rw [range_face]; simp [hne]
        have h1i := h1 i
        simp only [hiff] at hi
        omega
      subst hij
      have hnot : σ j ∉ Set.range (face σ j) := by rw [range_face]; simp
      simp only [hnot, ↓reduceIte, add_zero] at hi
      have hnotle : ¬ Finsupp.single (σ j) k ≤ Finsupp.onFinset Finset.univ
          (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
          (fun _ _ => Finset.mem_univ _) := by
        intro hle
        have hlei := hle (σ j)
        have hmem : σ j ∈ Set.range σ := ⟨j, rfl⟩
        have h1j := h1 (σ j)
        simp only [hmem, ↓reduceIte] at h1j
        simp only [Finsupp.single_eq_same, Finsupp.onFinset_apply, hmem, ↓reduceIte] at hlei
        omega
      simp only [hnotle, ↓reduceIte]
  · have h2 : ¬ ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range (face σ j) then (k : ℤ) else 0 := by
      intro h2
      apply h1
      intro i
      by_cases hij : i = σ j
      · subst hij
        have hnot : σ j ∉ Set.range (face σ j) := by rw [range_face]; simp
        have hmem : σ j ∈ Set.range σ := ⟨j, rfl⟩
        have he2 := h2 (σ j)
        simp only [hnot, ↓reduceIte, add_zero] at he2
        simp only [hmem, ↓reduceIte]; omega
      · have hiff : i ∈ Set.range (face σ j) ↔ i ∈ Set.range σ := by
          rw [range_face]; simp [hij]
        have h2i := h2 i
        simp only [hiff] at h2i
        exact h2i
    simp only [h1, h2, ↓reduceIte]

/-- Injectivity of `laurentCoeffAt`: if all Laurent coefficients vanish, then `x = 0`. -/
lemma eq_zero_of_laurentCoeffAt_eq_zero {q : ℕ} {n : ℤ} (σ : Simplex N q)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ)
    (h : ∀ e : LaurentExp N n, laurentCoeffAt σ e x = 0) : x = 0 := by
  rcases x.prop with ⟨k, p, hp, hx⟩
  let q₀ : PolyRing K N := p
  ext
  change (x.val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) = 0
  have hxP : (x.val : LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N)) =
      LocalizedModule.mk q₀ (simplexPow K σ k) := hx
  rw [hxP]
  have hp0 : q₀ = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    change q₀ ∈ (if 0 ≤ (k : ℤ) * (q + 1) + n then
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((k : ℤ) * (q + 1) + n).toNat else ⊥) at hp
    split_ifs at hp with hnonneg
    · have hdeg : (m.sum fun _ a => a) = ((k : ℤ) * (q + 1) + n).toNat := by
        have h1 := hp hne
        simpa [Finsupp.weight_apply, Finsupp.sum] using h1
      have hdegZ : ((m.sum fun _ a => a : ℕ) : ℤ) = (k : ℤ) * (q + 1) + n := by
        rw [hdeg, Int.toNat_of_nonneg hnonneg]
      let e : LaurentExp N n := ⟨shiftExp σ k m, sum_shiftExp σ k m hdegZ⟩
      have he0 := h e
      rw [laurentCoeffAt_eq_of_mk σ e x k q₀ hxP] at he0
      have hge : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 := by
        intro i; simp [e, shiftExp]
      simp only [hge, implies_true, ↓reduceIte] at he0
      have hm_eq : Finsupp.onFinset Finset.univ
          (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
          (fun _ _ => Finset.mem_univ _) = m := by
        ext i; simp [e, shiftExp]
      rw [hm_eq] at he0
      exact hne he0
    · rw [Submodule.mem_bot] at hp
      rw [hp] at hne
      exact hne (by simp)
  simp [hp0]; rfl

/-- Finiteness of Laurent support for any `x ∈ LocDegZero (O(n)) σ`. -/
lemma finite_laurentSupport {q : ℕ} {n : ℤ} (σ : Simplex N q)
    (x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ) :
    Set.Finite { e : LaurentExp N n | laurentCoeffAt σ e x ≠ 0 } := by
  rcases x.prop with ⟨k, p, hp, hx⟩
  let q₀ : PolyRing K N := p
  have hpre : Set.Finite ((Subtype.val : LaurentExp N n → Fin (N + 1) → ℤ) ⁻¹'
      ↑(q₀.support.image (fun m => shiftExp σ k m))) :=
    (q₀.support.image (fun m => shiftExp σ k m)).finite_toSet.preimage
      (Subtype.val_injective.injOn)
  refine hpre.subset ?_
  intro e he
  change laurentCoeffAt σ e x ≠ 0 at he
  rw [laurentCoeffAt_eq_of_mk σ e x k q₀ hx] at he
  split_ifs at he with hge
  · let m : Fin (N + 1) →₀ ℕ := Finsupp.onFinset Finset.univ
      (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
      (fun _ _ => Finset.mem_univ _)
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨m, MvPolynomial.mem_support_iff.mpr he, ?_⟩
    ext i
    have hi := hge i
    simp only [shiftExp, m, Finsupp.onFinset_apply]
    omega
  · exact (he rfl).elim

/-- Construct an element of `LocDegZero (O(n)) σ` from a finitely supported valid Laurent
coefficient function `f : LaurentExp N n → K`. -/
lemma exists_of_laurentCoeff {q : ℕ} {n : ℤ} (σ : Simplex N q)
    (f : LaurentExp N n → K)
    (E : Finset (LaurentExp N n))
    (hsupp : ∀ e, f e ≠ 0 → e ∈ E)
    (hvalid : ∀ e ∈ E, ValidExp σ e.1) :
    ∃ x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ,
      ∀ e : LaurentExp N n, laurentCoeffAt σ e x = f e := by
  let k : ℕ := E.sup (fun e => Finset.univ.sup (fun i => (-e.1 i).toNat))
  have hk : ∀ e ∈ E, ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 := by
    intro e he i
    by_cases hi : i ∈ Set.range σ
    · simp only [hi, ↓reduceIte]
      have h1 : (-e.1 i).toNat ≤ Finset.univ.sup (fun j => (-e.1 j).toNat) :=
        Finset.le_sup (f := fun j => (-e.1 j).toNat) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j => (-e.1 j).toNat) ≤ k :=
        Finset.le_sup (f := fun e' => Finset.univ.sup (fun j => (-e'.1 j).toNat)) he
      omega
    · simp only [hi, ↓reduceIte, add_zero]
      exact hvalid e he i hi
  let toExp (e : LaurentExp N n) : Fin (N + 1) →₀ ℕ :=
    Finsupp.onFinset Finset.univ
      (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
      (fun _ _ => Finset.mem_univ _)
  let p : PolyRing K N := ∑ e ∈ E, MvPolynomial.monomial (toExp e) (f e)
  have hp_mem : (p : ((GradedSModule.polyModule K N).twist n).carrier) ∈
      ((GradedSModule.polyModule K N).twist n).piece ((k : ℤ) * (q + 1)) := by
    change p ∈ (if 0 ≤ (k : ℤ) * (q + 1) + n then
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((k : ℤ) * (q + 1) + n).toNat else ⊥)
    by_cases hE : E.Nonempty
    · rcases hE with ⟨e₀, he₀⟩
      have hnonneg : 0 ≤ (k : ℤ) * (q + 1) + n := by
        have hsum : ∑ i : Fin (N + 1), (e₀.1 i + if i ∈ Set.range σ then (k : ℤ) else 0) =
            n + (k : ℤ) * (q + 1) := by
          rw [Finset.sum_add_distrib, e₀.2, sum_ite_range_simplex]
        have h0 : 0 ≤ ∑ i : Fin (N + 1), (e₀.1 i + if i ∈ Set.range σ then (k : ℤ) else 0) :=
          Finset.sum_nonneg (fun i _ => hk e₀ he₀ i)
        omega
      simp only [hnonneg, ↓reduceIte]
      apply Submodule.sum_mem
      intro e he
      have hdeg : (toExp e).degree = ((k : ℤ) * (q + 1) + n).toNat := by
        have hZ : (((toExp e).degree : ℕ) : ℤ) = (k : ℤ) * (q + 1) + n := by
          rw [Finsupp.degree_eq_sum]
          push_cast
          have hterm : ∀ i : Fin (N + 1), ((toExp e i : ℕ) : ℤ) =
              e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0 := by
            intro i
            simp only [toExp, Finsupp.onFinset_apply]
            exact Int.toNat_of_nonneg (hk e he i)
          simp_rw [hterm, Finset.sum_add_distrib, e.2, sum_ite_range_simplex]
          ring
        rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnonneg]
        exact hZ
      exact MvPolynomial.isHomogeneous_monomial (f e) hdeg
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      simp [p]
  refine ⟨LocDegZero.mkFrac (M := (GradedSModule.polyModule K N).twist n) k p hp_mem, ?_⟩
  intro e
  rw [laurentCoeffAt_eq_of_mk σ e _ k p rfl]
  by_cases hge : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0
  · simp only [hge, implies_true, ↓reduceIte]
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases heE : e ∈ E
    · rw [Finset.sum_eq_single e]
      · simp [toExp]
      · intro e' he' hne
        have hneq : toExp e' ≠ Finsupp.onFinset Finset.univ
            (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
            (fun _ _ => Finset.mem_univ _) := by
          intro heq
          apply hne
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) i
          simp only [toExp, Finsupp.onFinset_apply] at hi
          have h1 := hk e' he' i
          have h2 := hge i
          omega
        simp only [hneq, ↓reduceIte]
      · intro hnot; exact (hnot heE).elim
    · have hfe0 : f e = 0 := by
        by_contra hne; exact heE (hsupp e hne)
      rw [hfe0]
      apply Finset.sum_eq_zero
      intro e' he'
      have hneq : toExp e' ≠ Finsupp.onFinset Finset.univ
          (fun i => (e.1 i + if i ∈ Set.range σ then (k : ℤ) else 0).toNat)
          (fun _ _ => Finset.mem_univ _) := by
        intro heq
        have heq' : e' = e := by
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) i
          simp only [toExp, Finsupp.onFinset_apply] at hi
          have h1 := hk e' he' i
          have h2 := hge i
          omega
        exact heE (heq' ▸ he')
      simp only [hneq, ↓reduceIte]
  · simp only [hge, ↓reduceIte]
    symm
    by_contra hne
    exact hge (hk e (hsupp e hne))

/-! #### Simplicial insertion `insertEmb` and `insertPos` for the contracting homotopy -/

/-- Insert `i₀ ∉ range ρ` into a `q`-simplex `ρ` to obtain a `(q + 1)`-simplex. -/
def insertEmb {q : ℕ} (i₀ : Fin (N + 1)) (ρ : Simplex N q) (hi₀ : i₀ ∉ Set.range ρ) :
    Simplex N (q + 1) :=
  (insert i₀ (Finset.univ.image ρ)).orderEmbOfFin (by
    rw [Finset.card_insert_of_notMem (by simpa using hi₀),
      Finset.card_image_of_injective _ ρ.injective, Finset.card_fin])

lemma range_insertEmb {q : ℕ} (i₀ : Fin (N + 1)) (ρ : Simplex N q) (hi₀ : i₀ ∉ Set.range ρ) :
    Set.range (insertEmb i₀ ρ hi₀) = insert i₀ (Set.range ρ) := by
  unfold insertEmb
  rw [Finset.range_orderEmbOfFin]
  simp

/-- The unique index `p : Fin (q + 2)` where `insertEmb i₀ ρ hi₀ p = i₀`. -/
def insertPos {q : ℕ} (i₀ : Fin (N + 1)) (ρ : Simplex N q) (hi₀ : i₀ ∉ Set.range ρ) :
    Fin (q + 2) :=
  (show i₀ ∈ Set.range (insertEmb i₀ ρ hi₀) by
    rw [range_insertEmb]; exact Set.mem_insert _ _).choose

lemma insertEmb_insertPos {q : ℕ} (i₀ : Fin (N + 1)) (ρ : Simplex N q) (hi₀ : i₀ ∉ Set.range ρ) :
    insertEmb i₀ ρ hi₀ (insertPos i₀ ρ hi₀) = i₀ :=
  (show i₀ ∈ Set.range (insertEmb i₀ ρ hi₀) by
    rw [range_insertEmb]; exact Set.mem_insert _ _).choose_spec

lemma face_insertEmb_insertPos {q : ℕ} (i₀ : Fin (N + 1)) (ρ : Simplex N q)
    (hi₀ : i₀ ∉ Set.range ρ) :
    face (insertEmb i₀ ρ hi₀) (insertPos i₀ ρ hi₀) = ρ := by
  apply simplex_eq_of_range_eq
  rw [range_face, insertEmb_insertPos, range_insertEmb]
  exact Set.insert_sdiff_self_of_notMem hi₀

lemma insertEmb_face_of_eq {q : ℕ} (σ : Simplex N (q + 1)) (k : Fin (q + 2))
    (hnot : σ k ∉ Set.range (face σ k)) :
    insertEmb (σ k) (face σ k) hnot = σ := by
  apply simplex_eq_of_range_eq
  rw [range_insertEmb, range_face, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (Set.mem_range_self k)]

lemma insertPos_face_of_eq {q : ℕ} (σ : Simplex N (q + 1)) (k : Fin (q + 2))
    (hnot : σ k ∉ Set.range (face σ k)) :
    insertPos (σ k) (face σ k) hnot = k := by
  apply σ.injective
  have h1 : insertEmb (σ k) (face σ k) hnot (insertPos (σ k) (face σ k) hnot) = σ k :=
    insertEmb_insertPos (σ k) (face σ k) hnot
  have h2 := congrArg (fun τ : Simplex N (q + 1) => τ (insertPos (σ k) (face σ k) hnot))
    (insertEmb_face_of_eq σ k hnot)
  exact h2.symm.trans h1

lemma insertEmb_face_of_notMem {q : ℕ} (i₀ : Fin (N + 1)) (σ : Simplex N (q + 1))
    (hi₀ : i₀ ∉ Set.range σ) (j : Fin (q + 2))
    (hnot : i₀ ∉ Set.range (face σ j)) :
    insertEmb i₀ (face σ j) hnot =
      face (insertEmb i₀ σ hi₀) ((insertPos i₀ σ hi₀).succAbove j) := by
  apply simplex_eq_of_range_eq
  rw [range_insertEmb, range_face, range_face, range_insertEmb]
  have hval : insertEmb i₀ σ hi₀ ((insertPos i₀ σ hi₀).succAbove j) = σ j := by
    change face (insertEmb i₀ σ hi₀) (insertPos i₀ σ hi₀) j = σ j
    rw [face_insertEmb_insertPos]
  rw [hval]
  have hne : i₀ ≠ σ j := fun h => hi₀ ⟨j, h.symm⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hx, hxj⟩)
    · exact ⟨Or.inl rfl, hne⟩
    · exact ⟨Or.inr hx, hxj⟩
  · rintro ⟨rfl | hx, hxj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hxj⟩

lemma sign_insertPos_face {q : ℕ} (i₀ : Fin (N + 1)) (σ : Simplex N (q + 1))
    (hi₀ : i₀ ∉ Set.range σ) (j : Fin (q + 2))
    (hnot : i₀ ∉ Set.range (face σ j)) :
    ((-1 : K) ^ (j : ℕ)) * ((-1 : K) ^ (insertPos i₀ (face σ j) hnot : ℕ)) =
      - (((-1 : K) ^ (insertPos i₀ σ hi₀ : ℕ)) *
        ((-1 : K) ^ ((insertPos i₀ σ hi₀).succAbove j : ℕ))) := by
  set p := insertPos i₀ σ hi₀
  set k := insertPos i₀ (face σ j) hnot
  have hτ : insertEmb i₀ σ hi₀ ((p.succAbove j).succAbove k) = insertEmb i₀ σ hi₀ p := by
    have h1 : face (insertEmb i₀ σ hi₀) (p.succAbove j) k = i₀ := by
      rw [← insertEmb_face_of_notMem i₀ σ hi₀ j hnot]
      exact insertEmb_insertPos i₀ (face σ j) hnot
    have h2 : insertEmb i₀ σ hi₀ p = i₀ := insertEmb_insertPos i₀ σ hi₀
    exact h1.trans h2.symm
  have hpk : (p.succAbove j).succAbove k = p := (insertEmb i₀ σ hi₀).injective hτ
  have hparity : (j : ℕ) + (k : ℕ) + 1 = (p : ℕ) + (p.succAbove j : ℕ) ∨
      (j : ℕ) + (k : ℕ) = (p : ℕ) + (p.succAbove j : ℕ) + 1 := by
    by_cases hj : j.castSucc < p
    · have hpj : p.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt p j hj
      rw [hpj] at hpk ⊢
      by_cases hk : k.castSucc < j.castSucc
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk] at hpk
        have hv := congrArg Fin.val hpk
        simp only [Fin.lt_def, Fin.val_castSucc] at hj hk hv
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hk)] at hpk
        have hv := congrArg Fin.val hpk
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj hk hv ⊢
        left; omega
    · have hpj : p.succAbove j = j.succ := Fin.succAbove_of_le_castSucc p j (not_lt.mp hj)
      rw [hpj] at hpk ⊢
      by_cases hk : k.castSucc < j.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk] at hpk
        have hv := congrArg Fin.val hpk
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj hk hv ⊢
        left; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hk)] at hpk
        have hv := congrArg Fin.val hpk
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj hk hv
        omega
  rw [← pow_add, ← pow_add]
  rcases hparity with h1 | h2
  · have : ((-1 : K) ^ ((p : ℕ) + (p.succAbove j : ℕ))) =
        ((-1 : K) ^ ((j : ℕ) + (k : ℕ) + 1)) := by rw [h1]
    rw [this, pow_succ]; ring
  · rw [h2, pow_succ]; ring

/-- **Core Theorem 3 (Base Case):** For all `q ≥ 1` and all `n ≥ 0`,
`H^q(ℙ^N, O(n)) = 0`. -/
theorem cechH_poly_twist_subsingleton {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : 0 ≤ n) :
    Subsingleton (CechH q (GradedSModule.twist (GradedSModule.polyModule K N) n)) := by
  classical
  cases q with
  | zero => omega
  | succ q' =>
    rw [cechH_succ_subsingleton_iff]
    intro c hc
    let E : Finset (LaurentExp N n) :=
      Finset.univ.biUnion (fun σ : Simplex N (q' + 1) =>
        (finite_laurentSupport σ (c σ)).toFinset)
    have hex_nonneg : ∀ e : LaurentExp N n, ∃ i₀ : Fin (N + 1), 0 ≤ e.1 i₀ := by
      intro e
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin (N + 1), e.1 i ≤ -((N + 1 : ℕ) : ℤ) := by
        have h1 : ∀ i : Fin (N + 1), e.1 i ≤ -1 := fun i => by linarith [hall i]
        calc ∑ i : Fin (N + 1), e.1 i ≤ ∑ _i : Fin (N + 1), (-1 : ℤ) :=
              Finset.sum_le_sum (fun i _ => h1 i)
          _ = -((N + 1 : ℕ) : ℤ) := by simp
      have hpos : (0 : ℤ) < ((N + 1 : ℕ) : ℤ) := by positivity
      linarith [e.2]
    choose i₀ hi₀_nonneg using hex_nonneg
    let β : Simplex N q' → LaurentExp N n → K := fun ρ e =>
      if h : i₀ e ∈ Set.range ρ then 0
      else ((-1 : K) ^ (insertPos (i₀ e) ρ h : ℕ)) *
        laurentCoeffAt (insertEmb (i₀ e) ρ h) e (c (insertEmb (i₀ e) ρ h))
    have hb_exists : ∀ ρ : Simplex N q',
        ∃ x : LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) ρ,
          ∀ e : LaurentExp N n, laurentCoeffAt ρ e x = β ρ e := by
      intro ρ
      refine exists_of_laurentCoeff ρ (β ρ) (E.filter (fun e => ValidExp ρ e.1)) ?_ ?_
      · intro e hne
        simp only [Finset.mem_filter]
        by_cases hmem : i₀ e ∈ Set.range ρ
        · exfalso
          simp only [β, hmem, ↓reduceDIte] at hne
          exact hne rfl
        · simp only [β, hmem, ↓reduceDIte] at hne
          have hcne : laurentCoeffAt (insertEmb (i₀ e) ρ hmem) e
              (c (insertEmb (i₀ e) ρ hmem)) ≠ 0 :=
            right_ne_zero_of_mul hne
          refine ⟨?_, ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨insertEmb (i₀ e) ρ hmem, Finset.mem_univ _,
              (Set.Finite.mem_toFinset _).mpr hcne⟩
          · intro i hi
            by_cases hie : i = i₀ e
            · subst hie; exact hi₀_nonneg e
            · by_contra hlt
              apply hcne
              apply laurentCoeffAt_eq_zero_of_not_valid
              intro hval
              have hnot : i ∉ Set.range (insertEmb (i₀ e) ρ hmem) := by
                rw [range_insertEmb]; simp [hie, hi]
              exact hlt (hval i hnot)
      · intro e he
        exact (Finset.mem_filter.mp he).2
    choose b hb using hb_exists
    refine ⟨b, ?_⟩
    ext σ
    apply congrArg LocDegZero.val
    apply sub_eq_zero.mp
    apply eq_zero_of_laurentCoeffAt_eq_zero σ
    intro e
    have hsub : laurentCoeffAt σ e (cechDiff _ q' b σ - c σ) =
        laurentCoeffAt σ e (cechDiff _ q' b σ) - laurentCoeffAt σ e (c σ) := by
      have hadd := laurentCoeffAt_add σ e (cechDiff _ q' b σ) (-c σ)
      have hneg : laurentCoeffAt σ e (-c σ) = -laurentCoeffAt σ e (c σ) := by
        have := laurentCoeffAt_smul σ e (-1 : K) (c σ)
        simpa using this
      change laurentCoeffAt σ e (cechDiff _ q' b σ + -c σ) = _
      rw [hadd, hneg]; ring
    rw [hsub, sub_eq_zero]
    have hdb : laurentCoeffAt σ e (cechDiff _ q' b σ) =
        ∑ j : Fin (q' + 2), ((-1 : K) ^ (j : ℕ)) * β (face σ j) e := by
      change laurentCoeffAt σ e
        (∑ j : Fin (q' + 2), ((-1 : K) ^ (j : ℕ)) •
          LocDegZero.resMap _ σ j (b (face σ j))) = _
      have hsum : ∀ (s : Finset (Fin (q' + 2)))
          (g : Fin (q' + 2) → LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) σ),
          laurentCoeffAt σ e (∑ j ∈ s, g j) = ∑ j ∈ s, laurentCoeffAt σ e (g j) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simpa using laurentCoeffAt_zero σ e
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, laurentCoeffAt_add, ih, Finset.sum_insert ha]
      rw [hsum]
      apply Finset.sum_congr rfl
      intro j _
      rw [laurentCoeffAt_smul, laurentCoeffAt_resMap, hb]
    rw [hdb]
    by_cases hmem : i₀ e ∈ Set.range σ
    · rcases hmem with ⟨k, hk⟩
      rw [Finset.sum_eq_single k]
      · have hnot : i₀ e ∉ Set.range (face σ k) := by
          rw [range_face, ← hk]; simp
        simp only [β, hnot, ↓reduceDIte]
        have hdiag : ∀ (v : Fin (N + 1)) (hv : σ k = v) (hn : v ∉ Set.range (face σ k)),
            ((-1 : K) ^ (k : ℕ)) * (((-1 : K) ^ (insertPos v (face σ k) hn : ℕ)) *
              laurentCoeffAt (insertEmb v (face σ k) hn) e (c (insertEmb v (face σ k) hn))) =
              laurentCoeffAt σ e (c σ) := by
          rintro _ rfl hn
          rw [insertPos_face_of_eq σ k hn, insertEmb_face_of_eq σ k hn, ← mul_assoc, ← pow_add]
          have : ((-1 : K) ^ ((k : ℕ) + (k : ℕ))) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [this, one_mul]
        exact hdiag (i₀ e) hk hnot
      · intro j _ hjk
        have hjmem : i₀ e ∈ Set.range (face σ j) := by
          rw [range_face, ← hk]
          exact ⟨⟨k, rfl⟩, fun h => hjk (σ.injective h).symm⟩
        simp only [β, hjmem, ↓reduceDIte, mul_zero]
      · intro hk'; exact (hk' (Finset.mem_univ k)).elim
    · let τ := insertEmb (i₀ e) σ hmem
      let p := insertPos (i₀ e) σ hmem
      have hdc : ∑ r : Fin (q' + 3), ((-1 : K) ^ (r : ℕ)) *
          laurentCoeffAt (face τ r) e (c (face τ r)) = 0 := by
        have h0 : laurentCoeffAt τ e (cechDiff _ (q' + 1) c τ) = laurentCoeffAt τ e 0 :=
          congrArg (laurentCoeffAt τ e) (congrFun hc τ)
        rw [laurentCoeffAt_zero] at h0
        have hsum : ∀ (s : Finset (Fin (q' + 3)))
            (g : Fin (q' + 3) → LocDegZero (GradedSModule.twist (GradedSModule.polyModule K N) n) τ),
            laurentCoeffAt τ e (∑ r ∈ s, g r) = ∑ r ∈ s, laurentCoeffAt τ e (g r) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simpa using laurentCoeffAt_zero τ e
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, laurentCoeffAt_add, ih, Finset.sum_insert ha]
        change laurentCoeffAt τ e
          (∑ r : Fin (q' + 3), ((-1 : K) ^ (r : ℕ)) •
            LocDegZero.resMap _ τ r (c (face τ r))) = 0 at h0
        rw [hsum] at h0
        simpa [laurentCoeffAt_smul, laurentCoeffAt_resMap] using h0
      rw [Fin.sum_univ_succAbove _ p] at hdc
      have hterm : ∀ j : Fin (q' + 2),
          ((-1 : K) ^ (j : ℕ)) * β (face σ j) e =
            - (((-1 : K) ^ (p : ℕ)) * (((-1 : K) ^ (p.succAbove j : ℕ)) *
              laurentCoeffAt (face τ (p.succAbove j)) e (c (face τ (p.succAbove j))))) := by
        intro j
        have hnot : i₀ e ∉ Set.range (face σ j) := by
          rw [range_face]; intro h; exact hmem h.1
        simp only [β, hnot, ↓reduceDIte]
        have hemb := insertEmb_face_of_notMem (i₀ e) σ hmem j hnot
        have hcoeff : laurentCoeffAt (insertEmb (i₀ e) (face σ j) hnot) e
            (c (insertEmb (i₀ e) (face σ j) hnot)) =
            laurentCoeffAt (face τ (p.succAbove j)) e (c (face τ (p.succAbove j))) := by
          change laurentCoeffAt (insertEmb (i₀ e) (face σ j) hnot) e
            (c (insertEmb (i₀ e) (face σ j) hnot)) =
            laurentCoeffAt (face (insertEmb (i₀ e) σ hmem) (p.succAbove j)) e
              (c (face (insertEmb (i₀ e) σ hmem) (p.succAbove j)))
          rw [hemb]
        rw [hcoeff, ← mul_assoc, sign_insertPos_face (i₀ e) σ hmem j hnot]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hsum_eq : ∑ j : Fin (q' + 2),
          ((-1 : K) ^ (p.succAbove j : ℕ)) *
            laurentCoeffAt (face τ (p.succAbove j)) e (c (face τ (p.succAbove j))) =
          - (((-1 : K) ^ (p : ℕ)) * laurentCoeffAt (face τ p) e (c (face τ p))) := by
        linear_combination hdc
      rw [hsum_eq]
      have hface_p : face τ p = σ := face_insertEmb_insertPos (i₀ e) σ hmem
      have hcp : laurentCoeffAt (face τ p) e (c (face τ p)) = laurentCoeffAt σ e (c σ) := by
        rw [hface_p]
      rw [hcp]
      have hsq : ((-1 : K) ^ (p : ℕ)) * ((-1 : K) ^ (p : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc - (((-1 : K) ^ (p : ℕ)) * -(((-1 : K) ^ (p : ℕ)) * laurentCoeffAt σ e (c σ)))
          = (((-1 : K) ^ (p : ℕ)) * ((-1 : K) ^ (p : ℕ))) * laurentCoeffAt σ e (c σ) := by ring
        _ = laurentCoeffAt σ e (c σ) := by rw [hsq, one_mul]

end BaseCase

/-! ### Section 6: Finite Products, Twists, and Core Theorem 4 (Serre's Vanishing Theorem) -/

/-- Vanishing of `H^q` is preserved under finite products `∏ j : Fin r, M j`. -/
lemma cechH_pi_subsingleton {K : Type u} [Field K] {N r : ℕ}
    (Ms : Fin r → GradedSModule K N) {q : ℕ} (hq : 1 ≤ q)
    (h : ∀ j : Fin r, Subsingleton (CechH q (Ms j))) :
    Subsingleton (CechH q (GradedSModule.pi Ms)) := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [cechH_succ_subsingleton_iff]
    intro c hc
    let projHom : ∀ j : Fin r, GradedSHom (GradedSModule.pi Ms) (Ms j) := fun j => {
      toLinearMap := LinearMap.proj j
      map_piece := fun d {_} hm => hm j
    }
    have hcoord : ∀ j : Fin r, ∃ b : CechCochain (Ms j) q',
        cechDiff (Ms j) q' b = cechMap (projHom j) (q' + 1) c := by
      intro j
      apply (cechH_succ_subsingleton_iff q' (Ms j)).mp (h j)
      rw [← cechMap_cechDiff, hc, map_zero]
    choose bs hbs using hcoord
    have hassemble : ∀ σ : Simplex N q',
        ∃ x : LocDegZero (GradedSModule.pi Ms) σ,
          ∀ j : Fin r, LocDegZero.map (projHom j) σ x = bs j σ := by
      intro σ
      have hreps : ∀ j : Fin r, ∃ (k : ℕ) (m : (Ms j).carrier),
          m ∈ (Ms j).piece ((k : ℤ) * (q' + 1)) ∧
          (bs j σ).val = LocalizedModule.mk m (simplexPow K σ k) :=
        fun j => (bs j σ).prop
      choose ks ms hms hvals using hreps
      let Kmax : ℕ := Finset.univ.sup ks
      let m_all : (GradedSModule.pi Ms).carrier := fun j =>
        (simplexProd K σ ^ (Kmax - ks j)) • ms j
      have hm_all : m_all ∈ (GradedSModule.pi Ms).piece ((Kmax : ℤ) * (q' + 1)) := by
        intro j
        have hle : ks j ≤ Kmax := Finset.le_sup (f := ks) (Finset.mem_univ j)
        have h1 := LocDegZero.smul_simplexProd_pow (M := Ms j) (σ := σ)
          (Kmax - ks j) ((ks j : ℤ) * (q' + 1)) (hms j)
        have heq : (ks j : ℤ) * (q' + 1) + ((Kmax - ks j : ℕ) : ℤ) * (q' + 1) =
            (Kmax : ℤ) * (q' + 1) := by
          have : (ks j : ℤ) + ((Kmax - ks j : ℕ) : ℤ) = (Kmax : ℤ) := by omega
          nlinarith
        rwa [heq] at h1
      refine ⟨LocDegZero.mkFrac Kmax m_all hm_all, ?_⟩
      intro j
      ext
      change LocDegZero.mapLoc (projHom j) σ (LocalizedModule.mk m_all _) = (bs j σ).val
      rw [LocDegZero.mapLoc_mk, hvals j, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      have hle : ks j ≤ Kmax := Finset.le_sup (f := ks) (Finset.mem_univ j)
      change (1 : PolyRing K N) • ((simplexProd K σ ^ ks j) •
          ((simplexProd K σ ^ (Kmax - ks j)) • ms j)) =
        (1 : PolyRing K N) • ((simplexProd K σ ^ Kmax) • ms j)
      rw [one_smul, one_smul, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hle]
    choose b hb using hassemble
    refine ⟨b, ?_⟩
    funext σ
    apply LocDegZero.ext
    have hcoord_eq : ∀ j : Fin r,
        LocDegZero.map (projHom j) σ (cechDiff (GradedSModule.pi Ms) q' b σ) =
          LocDegZero.map (projHom j) σ (c σ) := by
      intro j
      have h1 : cechMap (projHom j) (q' + 1) (cechDiff (GradedSModule.pi Ms) q' b) =
          cechMap (projHom j) (q' + 1) c := by
        rw [cechMap_cechDiff]
        have hpb : cechMap (projHom j) q' b = bs j := funext (fun ρ => hb ρ j)
        rw [hpb, hbs j]
      exact congrFun h1 σ
    rcases (cechDiff (GradedSModule.pi Ms) q' b σ).prop with ⟨k₁, m₁, _, h₁⟩
    rcases (c σ).prop with ⟨k₂, m₂, _, h₂⟩
    rw [h₁, h₂, LocalizedModule.mk_eq]
    have hex_r : ∀ j : Fin r, ∃ r : ℕ,
        (simplexProd K σ ^ r) • ((simplexProd K σ ^ k₂) • m₁ j) =
          (simplexProd K σ ^ r) • ((simplexProd K σ ^ k₁) • m₂ j) := by
      intro j
      have hj := congrArg LocDegZero.val (hcoord_eq j)
      change LocDegZero.mapLoc (projHom j) σ _ = LocDegZero.mapLoc (projHom j) σ _ at hj
      rw [h₁, h₂, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocalizedModule.mk_eq] at hj
      rcases hj with ⟨⟨_, r, rfl⟩, hr⟩
      exact ⟨r, hr⟩
    choose rs hrs using hex_r
    let R : ℕ := Finset.univ.sup rs
    refine ⟨simplexPow K σ R, ?_⟩
    funext j
    have hle : rs j ≤ R := Finset.le_sup (f := rs) (Finset.mem_univ j)
    have hpow : simplexProd K σ ^ R = simplexProd K σ ^ (R - rs j) * simplexProd K σ ^ (rs j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    change (simplexProd K σ ^ R) • ((simplexProd K σ ^ k₂) • m₁ j) =
      (simplexProd K σ ^ R) • ((simplexProd K σ ^ k₁) • m₂ j)
    rw [hpow, mul_smul, mul_smul, hrs j]

/-- Vanishing of `H^q` is preserved under graded isomorphisms (in particular, `M(a)(b) ≃ M(a+b)`). -/
lemma cechH_subsingleton_of_iso {K : Type u} [Field K] {N : ℕ}
    {M₁ M₂ : GradedSModule K N}
    (f : GradedSHom M₁ M₂) (g : GradedSHom M₂ M₁)
    (hfg : ∀ x, f (g x) = x)
    {q : ℕ} (hq : 1 ≤ q) (h₁ : Subsingleton (CechH q M₁)) :
    Subsingleton (CechH q M₂) := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [cechH_succ_subsingleton_iff] at h₁ ⊢
    intro c hc
    have hgc : cechDiff M₁ (q' + 1) (cechMap g (q' + 1) c) = 0 := by
      rw [← cechMap_cechDiff, hc, map_zero]
    rcases h₁ (cechMap g (q' + 1) c) hgc with ⟨b, hb⟩
    refine ⟨cechMap f q' b, ?_⟩
    rw [← cechMap_cechDiff, hb]
    ext σ
    rcases (c σ).prop with ⟨k, m, _, hx⟩
    change LocDegZero.mapLoc f σ (LocDegZero.mapLoc g σ (c σ).val) = (c σ).val
    rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, hfg]

/-- Twisting commutes with `twist`: `(O(a))(b) ≃ O(a + b)`. -/
lemma cechH_poly_twist_twist_subsingleton {K : Type u} [Field K] {N : ℕ}
    {a b : ℤ} (hab : 0 ≤ a + b) {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (CechH q ((GradedSModule.polyModule K N |>.twist a).twist b)) := by
  let f : GradedSHom ((GradedSModule.polyModule K N).twist (a + b))
      (((GradedSModule.polyModule K N).twist a).twist b) :=
    ⟨LinearMap.id, fun d {m} hm => by
      change m ∈ (GradedSModule.polyModule K N).piece (d + b + a)
      have heq : d + b + a = d + (a + b) := by ring
      rw [heq]; exact hm⟩
  let g : GradedSHom (((GradedSModule.polyModule K N).twist a).twist b)
      ((GradedSModule.polyModule K N).twist (a + b)) :=
    ⟨LinearMap.id, fun d {m} hm => by
      change m ∈ (GradedSModule.polyModule K N).piece (d + (a + b))
      have heq : d + (a + b) = d + b + a := by ring
      rw [heq]; exact hm⟩
  exact cechH_subsingleton_of_iso f g (fun _ => rfl) hq (cechH_poly_twist_subsingleton hq hab)

/-- Every finitely generated `ℤ`-graded `S`-module `M` has a finite set of homogeneous
generators. -/
lemma exists_homogeneous_generators {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier] :
    ∃ (r : ℕ) (deg : Fin r → ℤ) (gen : Fin r → M.carrier),
      (∀ j, gen j ∈ M.piece (deg j)) ∧
      Submodule.span (PolyRing K N) (Set.range gen) = ⊤ := by
  rcases Module.Finite.exists_fin (R := PolyRing K N) (M := M.carrier) with ⟨k, v, hv⟩
  let pairs : Finset (Fin k × ℤ) :=
    Finset.univ.biUnion (fun i : Fin k => (M.proj_support (v i)).toFinset.image (fun d => (i, d)))
  let e : Fin pairs.card ≃ pairs := (Fintype.equivFinOfCardEq (Fintype.card_coe pairs)).symm
  refine ⟨pairs.card, fun j => (e j).1.2, fun j => M.proj (e j).1.2 (v (e j).1.1),
    fun j => M.proj_mem _ _, ?_⟩
  rw [eq_top_iff, ← hv, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← M.sum_proj_eq_self (v i)]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.subset_span
  have hmem : (i, d) ∈ pairs :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  refine ⟨e.symm ⟨(i, d), hmem⟩, ?_⟩
  simp

/-- **Core Theorem 4 (Serre's Vanishing Theorem, Hartshorne III.5.2):**
For every finitely generated `ℤ`-graded `S`-module `M` over `S = K[X_0, ..., X_N]`,
there exists `n₀ : ℤ` such that for all `n ≥ n₀` and all `q ≥ 1`,
`H^q(ℙ^N_K, M(n)) = 0`. -/
theorem serre_vanishing {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier] :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ q ≥ 1, Subsingleton (CechH q (M.twist n)) := by
  have hdesc : ∀ d : ℕ, ∀ (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier],
      ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ q, N + 1 - d ≤ q → 1 ≤ q → Subsingleton (CechH q (M.twist n)) := by
    intro d
    induction d with
    | zero =>
      intro M _
      refine ⟨0, fun n _ q hq _ => cechH_subsingleton_of_gt (M.twist n) (by omega)⟩
    | succ d ih =>
      intro M _
      rcases exists_homogeneous_generators M with ⟨r, deg, gen, hgen, hspan⟩
      let F : GradedSModule K N :=
        GradedSModule.pi (fun j : Fin r => (GradedSModule.polyModule K N).twist (-deg j))
      let evalF : (Fin r → PolyRing K N) →ₗ[PolyRing K N] M.carrier := {
        toFun := fun p => ∑ j : Fin r, p j • gen j
        map_add' := fun p₁ p₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s p => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      }
      let φ : GradedSHom F M := {
        toLinearMap := evalF
        map_piece := fun k {p} hp => by
          let p' : Fin r → PolyRing K N := p
          change ∑ j : Fin r, p' j • gen j ∈ M.piece k
          apply Submodule.sum_mem
          intro j _
          have hpj : p' j ∈ (if 0 ≤ k + -deg j then
            MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (k + -deg j).toNat else ⊥) := hp j
          by_cases h0 : 0 ≤ k + -deg j
          · simp only [h0, ↓reduceIte] at hpj
            have h1 := M.smul_homogeneous hpj (deg j) (hgen j)
            have heq : deg j + ((k + -deg j).toNat : ℤ) = k := by omega
            rwa [heq] at h1
          · simp only [h0, ↓reduceIte, Submodule.mem_bot] at hpj
            rw [hpj, zero_smul]
            exact (M.piece k).zero_mem
      }
      have hφ_surj : Function.Surjective φ := by
        intro m
        have hm : m ∈ Submodule.span (PolyRing K N) (Set.range gen) := by rw [hspan]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hm
        rcases hm with ⟨p, hp⟩
        exact ⟨p, hp⟩
      let KM : GradedSModule K N := GradedSHom.kerGraded φ
      have hNoethF : IsNoetherian (PolyRing K N) F.carrier := by
        change IsNoetherian (PolyRing K N) (Fin r → PolyRing K N)
        infer_instance
      have hFinKM : Module.Finite (PolyRing K N) KM.carrier :=
        Module.Finite.iff_fg.mpr (hNoethF.noetherian _)
      rcases ih KM with ⟨n₁, hn₁⟩
      let n₂ : ℤ := ∑ j : Fin r, |deg j|
      have hn₂ : ∀ j : Fin r, deg j ≤ n₂ := fun j =>
        le_trans (le_abs_self (deg j))
          (Finset.single_le_sum (fun i _ => abs_nonneg (deg i)) (Finset.mem_univ j))
      refine ⟨max n₁ n₂, fun n hn q hq hq1 => ?_⟩
      have hFn : Subsingleton (CechH q (F.twist n)) := by
        refine cechH_subsingleton_of_iso
          (M₁ := GradedSModule.pi
            (fun j : Fin r => ((GradedSModule.polyModule K N).twist (-deg j)).twist n))
          ⟨LinearMap.id, fun _ {_} hm => hm⟩
          ⟨LinearMap.id, fun _ {_} hm => hm⟩
          (fun _ => rfl) hq1 ?_
        refine cechH_pi_subsingleton _ hq1 (fun j => ?_)
        apply cechH_poly_twist_twist_subsingleton _ hq1
        have h1 := hn₂ j
        have h2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
        omega
      have hKMn : Subsingleton (CechH (q + 1) (KM.twist n)) :=
        hn₁ n (le_trans (le_max_left _ _) hn) (q + 1) (by omega) (by omega)
      exact cechH_subsingleton_of_ses
        (GradedSHom.kerIncl φ |>.twist n) (φ.twist n)
        Subtype.val_injective hφ_surj
        (fun m => ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨⟨_, hm'⟩, heq⟩ => heq ▸ hm'⟩)
        hq1 hFn hKMn
  rcases hdesc N M with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn q hq => hn₀ n hn q (by omega) hq⟩

end EllipticLog.CechSerre
