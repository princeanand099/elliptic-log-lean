import EllipticLog.CechSerreVanishing
import EllipticLog.WeightedBlowupCore

/-!
# Exact Cohomological Surjectivity Bridge (Theorem 4.6 Step 4)

This file establishes the exact cohomological surjectivity bridge connecting
`EllipticLog.CechSerreVanishing` (Serre's Vanishing Theorem on `ℙ^N_K`) and
homogeneous polynomial global sections:

## Main definitions
- `CechH0 M`: global sections `H^0(ℙ^N_K, \widetilde{M}) := LinearMap.ker (cechDiff M 0)`.
- `cechH0Map g`: induced `K`-linear map `CechH0 M₁ →ₗ[K] CechH0 M₂` on global sections.
- `IsGradedSubmodule M N_sub`: a `PolyRing K N`-submodule preserved by all degree projections.
- `gradedSubmodule M N_sub hN`, `gradedQuotient M N_sub hN`: the graded `S`-module structures
  on a graded submodule and its quotient.
- `polyDegToCechH0 K N n`: canonical `K`-linear map from degree-`n` homogeneous polynomials
  `S_n` to global sections `CechH0 (O(n))`.

## Main theorems
1. `cechH0_surjective_of_cechH1_subsingleton`: for a short exact sequence
   `0 → M' → M → M'' → 0` of graded `S`-modules, if `H^1(ℙ^N, M') = 0`, then
   `H^0(ℙ^N, M) → H^0(ℙ^N, M'')` is surjective.
2. `serre_global_sections_surjective_module`: for any finitely generated graded `S`-module `M`
   and graded submodule `N_sub ≤ M`, there exists `n₀ : ℤ` such that for all `n ≥ n₀`,
   `H^0(ℙ^N, M(n)) → H^0(ℙ^N, (M ⧸ N_sub)(n))` is surjective.
3. `serre_global_sections_surjective`: for any homogeneous ideal `I ⊆ S`, there exists
   `n₀ : ℤ` such that for all `n ≥ n₀`, `H^0(ℙ^N, O(n)) → H^0(ℙ^N, (S ⧸ I)(n))` is surjective.
4. `poly_deg_surjects_cechH0` & `polyDegEquivCechH0`: for all `n : ℕ`, every global section in
   `H^0(ℙ^N, O(n))` comes from a unique homogeneous polynomial of degree `n` in `S`, giving
   `S_n ≃ₗ[K] H^0(ℙ^N, O(n))`.
5. `serre_poly_surjects_quotient_cechH0`: combining (3) and (4), for any homogeneous ideal
   `I ⊆ S`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`, homogeneous polynomials of
   degree `n` surject onto `H^0(ℙ^N, (S ⧸ I)(n))`.
-/

noncomputable section

open scoped BigOperators
open EllipticLog.CechSerre

namespace EllipticLog.CechSurjectivityBridge

universe u

/-! ### Section 1: Global Sections `CechH0` and Exactness from `H^1 = 0` -/

/-- Global sections `H^0(ℙ^N_K, \widetilde{M}) := ker(d^0 : C^0(M) → C^1(M))`. -/
abbrev CechH0 {K : Type u} [Field K] {N : ℕ} (M : GradedSModule K N) :
    Submodule K (CechCochain M 0) :=
  LinearMap.ker (cechDiff M 0)

/-- Induced `K`-linear map `CechH0 M₁ →ₗ[K] CechH0 M₂` on global sections for a homogeneous
morphism `g : M₁ → M₂`. -/
def cechH0Map {K : Type u} [Field K] {N : ℕ} {M₁ M₂ : GradedSModule K N}
    (g : GradedSHom M₁ M₂) : CechH0 M₁ →ₗ[K] CechH0 M₂ where
  toFun c := ⟨cechMap g 0 c.1, by
    change cechDiff M₂ 0 (cechMap g 0 c.1) = 0
    rw [← cechMap_cechDiff, show cechDiff M₁ 0 c.1 = 0 from c.2, map_zero]⟩
  map_add' c₁ c₂ := Subtype.ext (map_add (cechMap g 0) c₁.1 c₂.1)
  map_smul' a c := Subtype.ext (map_smul (cechMap g 0) a c.1)

/-- **Required Theorem 1 (Exactness of `H^0` from `H^1 = 0`):**
Given a short exact sequence `0 → M' --f--> M --g--> M'' → 0` of `ℤ`-graded `S`-modules,
if `H^1(ℙ^N, M') = 0`, then the induced map on global sections
`cechH0Map g : CechH0 M →ₗ[K] CechH0 M''` is surjective. -/
theorem cechH0_surjective_of_cechH1_subsingleton {K : Type u} [Field K] {N : ℕ}
    {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (hM' : Subsingleton (CechH 1 M')) :
    Function.Surjective (cechH0Map g) := by
  intro c''
  have hc'' : cechDiff M'' 0 c''.1 = 0 := c''.2
  have hlift : ∀ σ : Simplex N 0, ∃ x : LocDegZero M σ, LocDegZero.map g σ x = c''.1 σ :=
    fun σ => locDegZero_map_surjective g hg σ (c''.1 σ)
  choose c hc using hlift
  have hgc : cechMap g 0 c = c''.1 := funext hc
  have hgdc : cechMap g 1 (cechDiff M 0 c) = 0 := by
    rw [cechMap_cechDiff, hgc, hc'']
  have hpull : ∀ σ : Simplex N 1, ∃ a : LocDegZero M' σ,
      LocDegZero.map f σ a = cechDiff M 0 c σ :=
    fun σ => locDegZero_exact f g hexact σ _ (congrFun hgdc σ)
  choose a' ha' using hpull
  have hfa' : cechMap f 1 a' = cechDiff M 0 c := funext ha'
  have hda' : cechDiff M' 1 a' = 0 := by
    ext σ
    apply congrArg LocDegZero.val
    apply locDegZero_map_injective f hf σ
    have h1 : cechMap f 2 (cechDiff M' 1 a') = 0 := by
      rw [cechMap_cechDiff, hfa']
      have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M 0) c
      simpa [LinearMap.comp_apply] using hdd
    exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
  rcases (cechH_succ_subsingleton_iff 0 M').mp hM' a' hda' with ⟨b', hb'⟩
  let c₁ : CechCochain M 0 := c - cechMap f 0 b'
  have hdc₁ : cechDiff M 0 c₁ = 0 := by
    simp only [c₁, map_sub, ← cechMap_cechDiff, hb', hfa', sub_self]
  refine ⟨⟨c₁, hdc₁⟩, ?_⟩
  apply Subtype.ext
  funext σ
  apply LocDegZero.ext
  have hgf : LocDegZero.map g σ (LocDegZero.map f σ (b' σ)) = 0 := by
    ext
    rcases (b' σ).prop with ⟨k, m', _, hbm'⟩
    change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (b' σ).val) = 0
    rw [hbm', LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
    have hgm' : g (f m') = 0 := (hexact (f m')).mpr ⟨m', rfl⟩
    rw [hgm', LocalizedModule.zero_mk]
  change (LocDegZero.map g σ (c σ - LocDegZero.map f σ (b' σ))).val = (c''.1 σ).val
  rw [map_sub, hgf, sub_zero, hc σ]

/-! ### Section 2: Graded Submodules, Graded Quotients, and Eventual Surjectivity -/

/-- A `PolyRing K N`-submodule `N_sub` of a graded `S`-module `M` is graded (homogeneous) if it
is closed under every homogeneous degree projection `M.proj d`. -/
def IsGradedSubmodule {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier) : Prop :=
  ∀ (d : ℤ) {m : M.carrier}, m ∈ N_sub → M.proj d m ∈ N_sub

/-- Every ideal of `S = K[X_0, ..., X_N]` generated by homogeneous polynomials is a graded
submodule of `polyModule K N`. -/
lemma isGradedSubmodule_ideal_span_homogeneous {K : Type u} [Field K] {N : ℕ}
    (S_gens : Set (PolyRing K N)) (hgens : ∀ p ∈ S_gens, ∃ d : ℕ, p.IsHomogeneous d) :
    IsGradedSubmodule (GradedSModule.polyModule K N) (Ideal.span S_gens) := by
  have hnat : ∀ (n : ℕ) (p : PolyRing K N), p ∈ Ideal.span S_gens →
      MvPolynomial.homogeneousComponent n p ∈ Ideal.span S_gens := by
    intro n p hp
    induction hp using Submodule.span_induction generalizing n with
    | mem x hx =>
      rcases hgens x hx with ⟨k, hk⟩
      rw [MvPolynomial.homogeneousComponent_of_mem hk]
      by_cases hnk : n = k
      · simp only [hnk, ↓reduceIte]
        exact Ideal.subset_span hx
      · simp only [hnk, ↓reduceIte]
        exact (Ideal.span S_gens).zero_mem
    | zero =>
      rw [map_zero]
      exact (Ideal.span S_gens).zero_mem
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact (Ideal.span S_gens).add_mem (ihx n) (ihy n)
    | smul a x _ ihx =>
      change MvPolynomial.homogeneousComponent n (a * x) ∈ Ideal.span S_gens
      rw [← MvPolynomial.sum_homogeneousComponent a, Finset.sum_mul, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [← MvPolynomial.sum_homogeneousComponent x, Finset.mul_sum, map_sum]
      apply Submodule.sum_mem
      intro j _
      have hhom : (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j x).IsHomogeneous (i + j) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j x)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      by_cases hij : n = i + j
      · simp only [hij, ↓reduceIte]
        exact Ideal.mul_mem_left _ _ (ihx j)
      · simp only [hij, ↓reduceIte]
        exact (Ideal.span S_gens).zero_mem
  intro d p hp
  let q : PolyRing K N := p
  have hq : q ∈ Ideal.span S_gens := hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) q ∈ Ideal.span S_gens
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    exact hnat d.toNat q hq
  · simp only [hd, ↓reduceIte, LinearMap.zero_apply]
    exact (Ideal.span S_gens).zero_mem

/-- A graded submodule `N_sub ≤ M` inherits a `GradedSModule K N` structure. -/
def gradedSubmodule {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) : GradedSModule K N where
  carrier := N_sub
  piece d := (M.piece d).comap (N_sub.subtype.restrictScalars K)
  proj d := {
    toFun := fun x => ⟨M.proj d x.1, hN d x.2⟩
    map_add' := fun x y => by ext; exact map_add (M.proj d) x.1 y.1
    map_smul' := fun c x => by ext; exact map_smul (M.proj d) c x.1
  }
  proj_mem d x := M.proj_mem d x.1
  proj_of_mem {d d' x} hx := by
    ext
    have hx' : x.1 ∈ M.piece d := hx
    change M.proj d' x.1 = (if d' = d then x else 0).1
    rw [M.proj_of_mem hx']
    split_ifs <;> rfl
  proj_support x := by
    apply (M.proj_support x.1).subset
    intro d hd h0
    exact hd (Subtype.ext h0)
  sum_proj x s hs := by
    ext
    rw [AddSubmonoidClass.coe_finsetSum]
    apply M.sum_proj
    intro d hd
    apply hs
    intro h0
    exact hd (congrArg Subtype.val h0)
  smul_X i d {x} hx := M.smul_X i d hx

/-- The canonical homogeneous inclusion `N_sub ↪ M`. -/
def gradedSubmoduleIncl {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) :
    GradedSHom (gradedSubmodule M N_sub hN) M where
  toLinearMap := N_sub.subtype
  map_piece _ {_} hm := hm

/-- Degree-`d` projection on the quotient `M ⧸ N_sub` by a graded submodule. -/
def gradedQuotientProj {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) (d : ℤ) :
    letI : Module K (M.carrier ⧸ N_sub) := Submodule.Quotient.module' N_sub
    (M.carrier ⧸ N_sub) →ₗ[K] (M.carrier ⧸ N_sub) :=
  letI : Module K (M.carrier ⧸ N_sub) := Submodule.Quotient.module' N_sub
  (N_sub.restrictScalars K).liftQ
    ((N_sub.mkQ.restrictScalars K).comp (M.proj d))
    (fun m hm => by
      change (Submodule.Quotient.mk (M.proj d m) : M.carrier ⧸ N_sub) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hN d hm)

/-- The quotient `M ⧸ N_sub` of a graded `S`-module by a graded submodule inherits a
`GradedSModule K N` structure. -/
def gradedQuotient {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) : GradedSModule K N where
  carrier := M.carrier ⧸ N_sub
  addCommGroup := inferInstance
  moduleK := Submodule.Quotient.module' N_sub
  moduleS := inferInstance
  isScalarTower := {
    smul_assoc := fun c s x => by
      induction x using Submodule.Quotient.induction_on with
      | H m =>
        change Submodule.Quotient.mk ((c • s) • m) =
          Submodule.Quotient.mk (c • (s • m))
        rw [smul_assoc]
  }
  piece d := (M.piece d).map (N_sub.mkQ.restrictScalars K)
  proj d := gradedQuotientProj M N_sub hN d
  proj_mem d x := by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      exact ⟨M.proj d m, M.proj_mem d m, rfl⟩
  proj_of_mem {d d' x} hx := by
    rcases hx with ⟨m, hm, rfl⟩
    change Submodule.Quotient.mk (M.proj d' m) =
      if d' = d then Submodule.Quotient.mk m else 0
    rw [M.proj_of_mem hm]
    split_ifs <;> rfl
  proj_support x := by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      apply (M.proj_support m).subset
      intro d hd h0
      apply hd
      change (Submodule.Quotient.mk (M.proj d m) : M.carrier ⧸ N_sub) = 0
      rw [h0]
      rfl
  sum_proj x s hs := by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      let t : Finset ℤ := s ∪ (M.proj_support m).toFinset
      have hsub : ∑ d ∈ s, gradedQuotientProj M N_sub hN d (Submodule.Quotient.mk m) =
          ∑ d ∈ t, gradedQuotientProj M N_sub hN d (Submodule.Quotient.mk m) := by
        apply Finset.sum_subset Finset.subset_union_left
        intro d _ hds
        by_contra hne
        exact hds (hs hne)
      rw [hsub]
      have hterm : ∀ d ∈ t,
          gradedQuotientProj M N_sub hN d (Submodule.Quotient.mk m) =
          N_sub.mkQ (M.proj d m) := fun _ _ => rfl
      rw [Finset.sum_congr rfl hterm, ← map_sum N_sub.mkQ]
      change N_sub.mkQ (∑ d ∈ t, M.proj d m) = N_sub.mkQ m
      congr 1
      apply M.sum_proj
      intro d hd
      exact Finset.mem_coe.mpr (Finset.mem_union_right s ((Set.Finite.mem_toFinset _).mpr hd))
  smul_X i d {x} hx := by
    rcases hx with ⟨m, hm, rfl⟩
    exact ⟨(MvPolynomial.X i : PolyRing K N) • m, M.smul_X i d hm, rfl⟩

/-- The canonical homogeneous quotient map `M ↠ M ⧸ N_sub`. -/
def gradedQuotientMk {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) :
    GradedSHom M (gradedQuotient M N_sub hN) where
  toLinearMap := N_sub.mkQ
  map_piece _ {m} hm := ⟨m, hm, rfl⟩

/-- **Required Theorem 2 (General Graded Module Version):**
For any finitely generated `ℤ`-graded `S`-module `M` and graded submodule `N_sub ≤ M`,
there exists `n₀ : ℤ` such that for all `n ≥ n₀`, the quotient map on global sections
`CechH0 (M(n)) →ₗ[K] CechH0 ((M ⧸ N_sub)(n))` is surjective. -/
theorem serre_global_sections_surjective_module {K : Type u} [Field K] {N : ℕ}
    (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier]
    (N_sub : Submodule (PolyRing K N) M.carrier)
    (hN : IsGradedSubmodule M N_sub) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀,
      Function.Surjective (cechH0Map ((gradedQuotientMk M N_sub hN).twist n)) := by
  have hNoethM : IsNoetherian (PolyRing K N) M.carrier :=
    isNoetherian_of_isNoetherianRing_of_finite (PolyRing K N) M.carrier
  have hFinN : Module.Finite (PolyRing K N) (gradedSubmodule M N_sub hN).carrier :=
    Module.Finite.iff_fg.mpr (hNoethM.noetherian N_sub)
  rcases serre_vanishing (gradedSubmodule M N_sub hN) with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn => ?_⟩
  exact cechH0_surjective_of_cechH1_subsingleton
    ((gradedSubmoduleIncl M N_sub hN).twist n)
    ((gradedQuotientMk M N_sub hN).twist n)
    Subtype.val_injective
    (Submodule.Quotient.mk_surjective N_sub)
    (fun m => by
      constructor
      · intro hm
        have hm' : m ∈ N_sub := (Submodule.Quotient.mk_eq_zero N_sub).mp hm
        exact ⟨⟨m, hm'⟩, rfl⟩
      · rintro ⟨⟨m', hm'⟩, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero N_sub).mpr hm')
    (hn₀ n hn 1 le_rfl)

/-- **Required Theorem 2 (Homogeneous Ideal Version):**
For any homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]`, there exists `n₀ : ℤ` such that
for all `n ≥ n₀`, the restriction map on global sections
`CechH0 (O(n)) →ₗ[K] CechH0 ((S ⧸ I)(n))` is surjective. -/
theorem serre_global_sections_surjective {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀,
      Function.Surjective
        (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist n)) := by
  have : Module.Finite (PolyRing K N) (GradedSModule.polyModule K N).carrier :=
    Module.Finite.self (PolyRing K N)
  exact serre_global_sections_surjective_module (GradedSModule.polyModule K N) I hI

/-! ### Section 3: Homogeneous Degree-`n` Polynomials Map onto `CechH0 (O(n))` -/

/-- The 0-simplex corresponding to a single vertex `i : Fin (N + 1)`. -/
def vertexSimplex {N : ℕ} (i : Fin (N + 1)) : Simplex N 0 :=
  OrderEmbedding.ofStrictMono (fun _ => i) (fun a b h => by omega)

@[simp]
lemma vertexSimplex_apply {N : ℕ} (i : Fin (N + 1)) (k : Fin 1) :
    vertexSimplex i k = i := rfl

lemma simplex_zero_eq_vertexSimplex {N : ℕ} (σ : Simplex N 0) :
    σ = vertexSimplex (σ 0) := by
  ext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  rfl

/-- The 1-simplex `{a, b}` for `a < b : Fin (N + 1)`. -/
def pairSimplex {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) : Simplex N 1 :=
  OrderEmbedding.ofStrictMono
    (fun k : Fin 2 => if k = 0 then a else b)
    (fun x y hxy => by
      fin_cases x <;> fin_cases y
      · exact absurd hxy (lt_irrefl _)
      · simpa using hab
      · simp at hxy
      · exact absurd hxy (lt_irrefl _))

lemma face_pairSimplex_zero {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) :
    face (pairSimplex hab) 0 = vertexSimplex b := by
  ext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  rfl

lemma face_pairSimplex_one {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) :
    face (pairSimplex hab) 1 = vertexSimplex a := by
  ext k
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  rfl

/-- Canonical `K`-linear map from homogeneous degree-`n` polynomials `S_n` to global sections
`CechH0 (O(n))`, sending `p ∈ S_n` to the constant family `(p / 1)_σ`. -/
def polyDegToCechH0 (K : Type u) [Field K] (N n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K n →ₗ[K]
      CechH0 ((GradedSModule.polyModule K N).twist (n : ℤ)) where
  toFun p :=
    have hp_mem : (p.1 : ((GradedSModule.polyModule K N).twist (n : ℤ)).carrier) ∈
        ((GradedSModule.polyModule K N).twist (n : ℤ)).piece ((0 : ℤ) * (0 + 1)) := by
      change p.1 ∈ (if 0 ≤ (0 : ℤ) * (0 + 1) + (n : ℤ) then
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((0 : ℤ) * (0 + 1) + (n : ℤ)).toNat
        else ⊥)
      simp only [zero_mul, zero_add, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact p.2
    ⟨fun _ => LocDegZero.mkFrac (M := (GradedSModule.polyModule K N).twist (n : ℤ)) 0 p.1 hp_mem,
    by
      ext τ
      change (∑ j : Fin 2, ((-1 : K) ^ (j : ℕ)) •
        LocDegZero.resMap ((GradedSModule.polyModule K N).twist (n : ℤ)) τ j
          (LocDegZero.mkFrac 0 p.1 hp_mem)).val = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        LocDegZero.val_add, LocDegZero.val_neg]
      let pM : ((GradedSModule.polyModule K N).twist (n : ℤ)).carrier := p.1
      have hres : ∀ j : Fin 2,
          (LocDegZero.resMap ((GradedSModule.polyModule K N).twist (n : ℤ)) τ j
            (LocDegZero.mkFrac 0 p.1 hp_mem)).val =
          LocalizedModule.mk pM (simplexPow K τ 0) := by
        intro j
        change LocDegZero.resLoc ((GradedSModule.polyModule K N).twist (n : ℤ)) τ j
          (LocalizedModule.mk pM (simplexPow K (face τ j) 0)) = _
        rw [LocDegZero.resLoc_mk, pow_zero, one_smul]
      rw [hres 0, hres 1, add_neg_cancel]⟩
  map_add' p₁ p₂ := by
    apply Subtype.ext
    funext σ
    apply LocDegZero.ext
    change LocalizedModule.mk (p₁.1 + p₂.1) (simplexPow K σ 0) =
      LocalizedModule.mk p₁.1 (simplexPow K σ 0) + LocalizedModule.mk p₂.1 (simplexPow K σ 0)
    rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp [Submonoid.smul_def]
  map_smul' c p := by
    apply Subtype.ext
    funext σ
    apply LocDegZero.ext
    change LocalizedModule.mk (c • p.1) (simplexPow K σ 0) =
      (MvPolynomial.C c : PolyRing K N) • LocalizedModule.mk p.1 (simplexPow K σ 0)
    rw [LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]

/-- For a 0-cocycle `c ∈ CechH0 (O(n))`, the Laurent coefficient of any monomial `e` is
independent of the chart `σ : Simplex N 0`. -/
lemma laurentCoeffAt_eq_of_cechH0 {K : Type u} [Field K] {N : ℕ} {n : ℤ}
    (c : CechH0 ((GradedSModule.polyModule K N).twist n))
    (e : LaurentExp N n) (σ₁ σ₂ : Simplex N 0) :
    laurentCoeffAt σ₁ e (c.1 σ₁) = laurentCoeffAt σ₂ e (c.1 σ₂) := by
  have hpair : ∀ {a b : Fin (N + 1)} (hab : a < b),
      laurentCoeffAt (vertexSimplex b) e (c.1 (vertexSimplex b)) =
        laurentCoeffAt (vertexSimplex a) e (c.1 (vertexSimplex a)) := by
    intro a b hab
    let τ := pairSimplex hab
    have h0 : laurentCoeffAt τ e (cechDiff _ 0 c.1 τ) = 0 := by
      have hceq : cechDiff _ 0 c.1 τ = 0 := congrFun c.2 τ
      rw [hceq, laurentCoeffAt_zero]
    change laurentCoeffAt τ e
      (∑ j : Fin 2, ((-1 : K) ^ (j : ℕ)) • LocDegZero.resMap _ τ j (c.1 (face τ j))) = 0 at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one] at h0
    rw [laurentCoeffAt_add, laurentCoeffAt_smul, laurentCoeffAt_resMap, laurentCoeffAt_resMap] at h0
    have hf0 : face τ 0 = vertexSimplex b := face_pairSimplex_zero hab
    have hf1 : face τ 1 = vertexSimplex a := face_pairSimplex_one hab
    have h1 : laurentCoeffAt (face τ 0) e (c.1 (face τ 0)) =
        laurentCoeffAt (vertexSimplex b) e (c.1 (vertexSimplex b)) := by rw [hf0]
    have h2 : laurentCoeffAt (face τ 1) e (c.1 (face τ 1)) =
        laurentCoeffAt (vertexSimplex a) e (c.1 (vertexSimplex a)) := by rw [hf1]
    rw [h1, h2] at h0
    linear_combination h0
  rw [simplex_zero_eq_vertexSimplex σ₁, simplex_zero_eq_vertexSimplex σ₂]
  rcases lt_trichotomy (σ₁ 0) (σ₂ 0) with hlt | heq | hgt
  · exact (hpair hlt).symm
  · rw [heq]
  · exact hpair hgt

/-- **Required Theorem 3 (`poly_deg_surjects_cechH0`):**
For every `n : ℕ`, every global section in `CechH0 (O(n))` comes from a homogeneous
polynomial of degree `n` in `S = K[X_0, ..., X_N]`. -/
theorem poly_deg_surjects_cechH0 (K : Type u) [Field K] (N n : ℕ) :
    Function.Surjective (polyDegToCechH0 K N n) := by
  classical
  intro c
  let σ₀ : Simplex N 0 := vertexSimplex (0 : Fin (N + 1))
  have hnonneg : ∀ e : LaurentExp N (n : ℤ),
      laurentCoeffAt σ₀ e (c.1 σ₀) ≠ 0 → ∀ r : Fin (N + 1), 0 ≤ e.1 r := by
    intro e hne r
    cases N with
    | zero =>
      have hr : r = 0 := Fin.ext (by omega)
      subst hr
      have hsum := e.2
      rw [Fin.sum_univ_one] at hsum
      omega
    | succ N' =>
      let j : Fin (N' + 2) := if r = 0 then ⟨1, by omega⟩ else 0
      have hjr : r ≠ j := by
        dsimp only [j]
        split_ifs with hr0
        · subst hr0
          exact Fin.ne_of_val_ne (by simp)
        · exact hr0
      have hnej : laurentCoeffAt (vertexSimplex j) e (c.1 (vertexSimplex j)) ≠ 0 := by
        rw [laurentCoeffAt_eq_of_cechH0 c e (vertexSimplex j) σ₀]
        exact hne
      by_contra hlt
      apply hnej
      apply laurentCoeffAt_eq_zero_of_not_valid
      intro hval
      have hnot : r ∉ Set.range (vertexSimplex j) := by
        rintro ⟨k, hk⟩
        exact hjr hk.symm
      exact hlt (hval r hnot)
  let E : Finset (LaurentExp N (n : ℤ)) := (finite_laurentSupport σ₀ (c.1 σ₀)).toFinset
  let toNatExp (e : LaurentExp N (n : ℤ)) : Fin (N + 1) →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i => (e.1 i).toNat) (fun _ _ => Finset.mem_univ _)
  let p : PolyRing K N :=
    ∑ e ∈ E, MvPolynomial.monomial (toNatExp e) (laurentCoeffAt σ₀ e (c.1 σ₀))
  have hp_hom : p ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K n := by
    apply Submodule.sum_mem
    intro e he
    have hne : laurentCoeffAt σ₀ e (c.1 σ₀) ≠ 0 := (Set.Finite.mem_toFinset _).mp he
    have hnn := hnonneg e hne
    have hdeg : (toNatExp e).degree = n := by
      have hZ : (((toNatExp e).degree : ℕ) : ℤ) = (n : ℤ) := by
        rw [Finsupp.degree_eq_sum]
        push_cast
        have hterm : ∀ i : Fin (N + 1), ((toNatExp e i : ℕ) : ℤ) = e.1 i := fun i => by
          simp only [toNatExp, Finsupp.onFinset_apply]
          exact Int.toNat_of_nonneg (hnn i)
        simp_rw [hterm]
        exact e.2
      exact Int.ofNat.inj hZ
    exact MvPolynomial.isHomogeneous_monomial (laurentCoeffAt σ₀ e (c.1 σ₀)) hdeg
  refine ⟨⟨p, hp_hom⟩, ?_⟩
  apply Subtype.ext
  funext σ
  apply sub_eq_zero.mp
  apply eq_zero_of_laurentCoeffAt_eq_zero σ
  intro e
  have hsub : laurentCoeffAt σ e ((polyDegToCechH0 K N n ⟨p, hp_hom⟩).1 σ - c.1 σ) =
      laurentCoeffAt σ e ((polyDegToCechH0 K N n ⟨p, hp_hom⟩).1 σ) - laurentCoeffAt σ e (c.1 σ) := by
    have hadd := laurentCoeffAt_add σ e ((polyDegToCechH0 K N n ⟨p, hp_hom⟩).1 σ) (-c.1 σ)
    have hneg : laurentCoeffAt σ e (-c.1 σ) = -laurentCoeffAt σ e (c.1 σ) := by
      have := laurentCoeffAt_smul σ e (-1 : K) (c.1 σ)
      simpa using this
    change laurentCoeffAt σ e ((polyDegToCechH0 K N n ⟨p, hp_hom⟩).1 σ + -c.1 σ) = _
    rw [hadd, hneg]; ring
  rw [hsub, sub_eq_zero]
  rw [laurentCoeffAt_eq_of_mk σ e _ 0 p rfl]
  rw [laurentCoeffAt_eq_of_cechH0 c e σ σ₀]
  have hcond : (∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then ((0 : ℕ) : ℤ) else 0) ↔
      (∀ i : Fin (N + 1), 0 ≤ e.1 i) := by
    simp
  by_cases hge : ∀ i : Fin (N + 1), 0 ≤ e.1 i
  · have hge' : ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then ((0 : ℕ) : ℤ) else 0 :=
      hcond.mpr hge
    simp only [hge', implies_true, ↓reduceIte]
    have hexp_eq : Finsupp.onFinset Finset.univ
        (fun i => (e.1 i + if i ∈ Set.range σ then ((0 : ℕ) : ℤ) else 0).toNat)
        (fun _ _ => Finset.mem_univ _) = toNatExp e := by
      ext i; simp [toNatExp]
    rw [hexp_eq]
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases heE : e ∈ E
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' he' hne
        have hnn' := hnonneg e' ((Set.Finite.mem_toFinset _).mp he')
        have hneq : toNatExp e' ≠ toNatExp e := by
          intro heq
          apply hne
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) i
          simp only [toNatExp, Finsupp.onFinset_apply] at hi
          have h1 := hnn' i
          have h2 := hge i
          omega
        simp only [hneq, ↓reduceIte]
      · intro hnot; exact (hnot heE).elim
    · have hc0 : laurentCoeffAt σ₀ e (c.1 σ₀) = 0 := by
        by_contra hne
        exact heE ((Set.Finite.mem_toFinset _).mpr hne)
      rw [hc0]
      apply Finset.sum_eq_zero
      intro e' he'
      have hnn' := hnonneg e' ((Set.Finite.mem_toFinset _).mp he')
      have hneq : toNatExp e' ≠ toNatExp e := by
        intro heq
        have heq' : e' = e := by
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) i
          simp only [toNatExp, Finsupp.onFinset_apply] at hi
          have h1 := hnn' i
          have h2 := hge i
          omega
        exact heE (heq' ▸ he')
      simp only [hneq, ↓reduceIte]
  · have hge' : ¬ ∀ i : Fin (N + 1), 0 ≤ e.1 i + if i ∈ Set.range σ then ((0 : ℕ) : ℤ) else 0 :=
      fun h => hge (hcond.mp h)
    simp only [hge', ↓reduceIte]
    symm
    by_contra hne
    exact hge (hnonneg e hne)

/-- `polyDegToCechH0` is also injective, so `S_n ≃ₗ[K] H^0(ℙ^N, O(n))`. -/
theorem poly_deg_injects_cechH0 (K : Type u) [Field K] (N n : ℕ) :
    Function.Injective (polyDegToCechH0 K N n) := by
  intro p₁ p₂ h
  apply Subtype.ext
  let σ₀ : Simplex N 0 := vertexSimplex (0 : Fin (N + 1))
  have hval : (LocalizedModule.mk p₁.1 (simplexPow K σ₀ 0) :
      LocalizedModule (Submonoid.powers (simplexProd K σ₀)) (PolyRing K N)) =
      LocalizedModule.mk p₂.1 (simplexPow K σ₀ 0) :=
    congrArg (fun x => (x.1 σ₀).val) h
  rw [LocalizedModule.mk_eq] at hval
  rcases hval with ⟨⟨_, r, rfl⟩, hu⟩
  change simplexProd K σ₀ ^ r * (1 * p₁.1) = simplexProd K σ₀ ^ r * (1 * p₂.1) at hu
  simp only [one_mul] at hu
  exact mul_left_cancel₀ (pow_ne_zero r (simplexProd_ne_zero K σ₀)) hu

/-- The canonical `K`-linear isomorphism `S_n ≃ₗ[K] H^0(ℙ^N, O(n))` for every `n : ℕ`. -/
def polyDegEquivCechH0 (K : Type u) [Field K] (N n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K n ≃ₗ[K]
      CechH0 ((GradedSModule.polyModule K N).twist (n : ℤ)) :=
  LinearEquiv.ofBijective (polyDegToCechH0 K N n)
    ⟨poly_deg_injects_cechH0 K N n, poly_deg_surjects_cechH0 K N n⟩

/-- **Combined Surjectivity Bridge (Theorem 4.6 Step 4):**
For any homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]`, there exists `n₀ : ℕ` such that for all
`n ≥ n₀`, homogeneous degree-`n` polynomials in `S_n` surject onto the global sections
`H^0(ℙ^N, (S ⧸ I)(n))`. -/
theorem serre_poly_surjects_quotient_cechH0 {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Function.Surjective
        ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist (n : ℤ))).comp
          (polyDegToCechH0 K N n)) := by
  rcases serre_global_sections_surjective I hI with ⟨n₀, hn₀⟩
  refine ⟨n₀.toNat, fun n hn => ?_⟩
  have hnZ : n₀ ≤ (n : ℤ) := by omega
  exact (hn₀ (n : ℤ) hnZ).comp (poly_deg_surjects_cechH0 K N n)

end EllipticLog.CechSurjectivityBridge
