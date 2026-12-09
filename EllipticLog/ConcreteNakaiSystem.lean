import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.ConcreteTheorem46Bridge

/-!
# Concrete Nakai–Moishezon System & Canonical Blow-up Jet Surjectivity

This module builds the concrete projective `BlowupAmplenessBridge.NakaiMoishezonSystem`
instantiation for closed projective subschemes of the blow-up `X' = Proj(⨁_n I^n) ⊂ ℙ^{N'}`
and composes it end-to-end with `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction`,
`BlowupIntersectionSystem.concrete_blowup_cech_comparison`,
`BlowupIntersectionSystem.blowup_cech_H1_subsingleton`, and
`ConcreteTheorem46Bridge.canonical_surjectivity_of_blowup_system`:

1. **Canonical Split Complexes & Exact-Sequence Lifting (`mkSplitComplex`, `splitComplexSES_of_cohomSES`):**
   For any finite-dimensional `K`-vector spaces `H i` (`i : Fin (N + 1)`) and acyclic padding
   ranks `r : Fin N → ℕ`, constructs a `BoundedFDComplex K N` whose cohomology is canonically
   isomorphic to `H i`, and lifts any long exact sequence of cohomology spaces to an explicit
   `BoundedFDComplexSES` whenever the padding ranks satisfy `r_A j + finrank (ker φ_{j+1}) + r_C j = r_B j`.
2. **Čech Long Exact Sequence & Inductive Padding (`cechH_exact_at_mid`, `cechH_exact_at_sub`, `defaultPad_valid`):**
   Completes the exactness of the Čech long exact sequence for a hyperplane section
   `0 → (S/I)(n*m) →[·s] (S/I)((n+1)*m) → (S/(I+⟨s⟩))((n+1)*m) → 0`, establishes the inductive
   padding invariant `ValidPad`, and proves `defaultPad_valid` for every dimension `d : ℕ` and
   every homogeneous ideal `I ⊆ PolyRing K N`.
3. **Concrete Projective `NakaiMoishezonSystem` (`mkConcreteNakaiMoishezonSystem`):**
   Given a family `MemIdeal : Ideal (PolyRing ℂ N') → Prop` of homogeneous ideals closed under
   hyperplane sections `I ↦ I ⊔ Ideal.span {s}` and equipped with Hilbert–Euler intersection data,
   constructs `NakaiMoishezonSystem ℂ N' hN'` with:
   - `dim_zero_vanishing`, `dim_zero_bpf`, `bpf_mul` proved directly from
     `ProjectiveSubvarietyCohomology.dim_zero_proj_vanishing`, `dim_zero_proj_bpf`,
     `projSubscheme_bpf_mul`,
   - `higher_bounded_ge_two` proved directly from `CechSerre.serre_vanishing`,
   - `eulerChar_diff_vanish` and `eulerChar_diff_pos` proved directly from
     `BlowupIntersectionSystem.hilbert_eulerChar_diff_pos`,
   - `effective_divisor_restriction` proved from `ProjectiveSubvarietyCohomology.hyperplane_section_SES`
     and the hyperplane Čech long exact sequence,
   - `finite_morphism_of_bpf` proved directly from
     `ProjectiveSubvarietyCohomology.finite_pushforward_graded_module` and
     `ProjectiveSubvarietyCohomology.finite_pushforward_cohom_equiv`.
4. **Blow-up Higher Vanishing & Canonical Jet Surjectivity
   (`blowup_higher_vanishing_of_nakai_system`, `blowup_jet_surjectivity_of_nakai_system`):**
   Composes `mkConcreteNakaiMoishezonSystem`, `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction`,
   `BlowupIntersectionSystem.concrete_blowup_cech_comparison`,
   `BlowupIntersectionSystem.blowup_cech_H1_subsingleton`, and
   `ConcreteTheorem46Bridge.canonical_surjectivity_of_blowup_system` to prove that for the
   canonical projective model `M = ConcreteProjectiveModel.mkCanonical ...` of `E° × 𝔸^m`,
   there exists `n₀ : ℕ` such that for all `n ≥ n₀`, BOTH `ev_unif n` and `ev_formal n` are
   surjective on `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`.
-/

noncomputable section

open scoped BigOperators
open scoped Classical
open Polynomial
open EllipticLog.InvariantFrame
open EllipticLog.WeightedBlowupCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.EllipticCurveInequality
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.ConcreteTheorem46Bridge

namespace EllipticLog.ConcreteNakaiSystem

universe u

/-! ### Section 1: Canonical Split Complex & Exact-Sequence Lifting -/

section SplitComplex

variable {K : Type u} [Field K] {N : ℕ}

/-- Left acyclic padding dimension at degree `i : Fin (N + 1)` for ranks `r : Fin N → ℕ`. -/
def leftPadDim (r : Fin N → ℕ) (i : Fin (N + 1)) : ℕ :=
  if h : 0 < i.val then r ⟨i.val - 1, by omega⟩ else 0

/-- Right acyclic padding dimension at degree `i : Fin (N + 1)` for ranks `r : Fin N → ℕ`. -/
def rightPadDim (r : Fin N → ℕ) (i : Fin (N + 1)) : ℕ :=
  if h : i.val < N then r ⟨i.val, h⟩ else 0

@[simp]
lemma leftPadDim_zero (r : Fin N → ℕ) : leftPadDim r 0 = 0 := by
  simp [leftPadDim]

@[simp]
lemma leftPadDim_succ (r : Fin N → ℕ) (j : Fin N) : leftPadDim r j.succ = r j := by
  simp [leftPadDim]

@[simp]
lemma rightPadDim_castSucc (r : Fin N → ℕ) (j : Fin N) : rightPadDim r j.castSucc = r j := by
  simp [rightPadDim, j.isLt]

@[simp]
lemma rightPadDim_last (r : Fin N → ℕ) : rightPadDim r (Fin.last N) = 0 := by
  simp [rightPadDim]

/-- Linear equivalence `(Fin (rightPadDim r j.castSucc) → K) ≃ₗ[K] (Fin (leftPadDim r j.succ) → K)`. -/
def padCastEquiv (K : Type u) [Field K] {N : ℕ} (r : Fin N → ℕ) (j : Fin N) :
    (Fin (rightPadDim r j.castSucc) → K) ≃ₗ[K] (Fin (leftPadDim r j.succ) → K) :=
  LinearEquiv.funCongrLeft K K (finCongr (by rw [rightPadDim_castSucc, leftPadDim_succ])).symm

/-- Canonical split `BoundedFDComplex K N` with cohomology `H i` and acyclic padding ranks `r`. -/
def mkSplitComplex (K : Type u) [Field K] {N : ℕ} (H : Fin (N + 1) → Type u)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) : BoundedFDComplex K N where
  obj i := H i × (Fin (leftPadDim r i) → K) × (Fin (rightPadDim r i) → K)
  addCommGroup _ := inferInstance
  moduleK _ := inferInstance
  finiteDim _ := inferInstance
  diff j :=
    { toFun := fun x => (0, padCastEquiv K r j x.2.2, 0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  diff_comp _ _ := by
    ext x <;> simp

lemma mkSplitComplex_mem_cocycles {H : Fin (N + 1) → Type u}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) (i : Fin (N + 1))
    (x : (mkSplitComplex K H r).obj i) :
    x ∈ cocycles (mkSplitComplex K H r) i ↔ x.2.2 = 0 := by
  refine Fin.lastCases ?_ ?_ i x
  · intro x
    rw [cocycles_last]
    constructor
    · intro _
      funext a
      have : a.val < 0 := by simpa [rightPadDim_last] using a.isLt
      omega
    · intro _; trivial
  · intro j x
    rw [cocycles_castSucc]
    change ((0 : H j.succ), padCastEquiv K r j x.2.2, (0 : Fin (rightPadDim r j.succ) → K)) = 0 ↔
      x.2.2 = 0
    simp [Prod.ext_iff]

lemma mkSplitComplex_mem_coboundaries {H : Fin (N + 1) → Type u}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) (i : Fin (N + 1))
    (x : (mkSplitComplex K H r).obj i) :
    x ∈ coboundaries (mkSplitComplex K H r) i ↔ x.1 = 0 ∧ x.2.2 = 0 := by
  refine Fin.cases ?_ ?_ i x
  · intro x
    rw [coboundaries_zero, Submodule.mem_bot]
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      apply Prod.ext h1
      apply Prod.ext _ h2
      funext a
      have : a.val < 0 := by simpa [leftPadDim_zero] using a.isLt
      omega
  · intro j x
    rw [coboundaries_succ]
    constructor
    · rintro ⟨y, hy⟩
      have h1 := congrArg Prod.fst hy
      have h2 := congrArg (fun p => p.2.2) hy
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(0, 0, (padCastEquiv K r j).symm x.2.1), ?_⟩
      apply Prod.ext h1.symm
      apply Prod.ext _ h2.symm
      change padCastEquiv K r j ((padCastEquiv K r j).symm x.2.1) = x.2.1
      exact (padCastEquiv K r j).apply_symm_apply x.2.1

/-- Canonical `K`-linear isomorphism `cohom (mkSplitComplex K H r) i ≃ₗ[K] H i`. -/
def mkSplitComplex_cohom_equiv (K : Type u) [Field K] {N : ℕ} (H : Fin (N + 1) → Type u)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) (i : Fin (N + 1)) :
    cohom (mkSplitComplex K H r) i ≃ₗ[K] H i := by
  let toF : cohom (mkSplitComplex K H r) i →ₗ[K] H i :=
    Submodule.liftQ ((coboundaries (mkSplitComplex K H r) i).comap
        (cocycles (mkSplitComplex K H r) i).subtype)
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun z hz => ((mkSplitComplex_mem_coboundaries r i z.1).mp hz).1)
  let invF : H i →ₗ[K] cohom (mkSplitComplex K H r) i :=
    { toFun := fun h => cohomMk ⟨(h, 0, 0), (mkSplitComplex_mem_cocycles r i _).mpr rfl⟩
      map_add' := fun h₁ h₂ => by
        change cohomMk _ = cohomMk _
        apply congrArg cohomMk; apply Subtype.ext
        exact Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm)
      map_smul' := fun c h => by
        change cohomMk _ = c • cohomMk _
        apply congrArg cohomMk; apply Subtype.ext
        exact Prod.ext rfl (Prod.ext (smul_zero c).symm (smul_zero c).symm) }
  exact LinearEquiv.ofLinearMap toF invF
    (by ext h; rfl)
    (by
      ext y
      induction y using cohom_ind with
      | h z =>
        change cohomMk ⟨(z.1.1, 0, 0), _⟩ = cohomMk z
        rw [cohomMk_eq_mk, mkSplitComplex_mem_coboundaries]
        have hz2 : z.1.2.2 = 0 := (mkSplitComplex_mem_cocycles r i z.1).mp z.2
        exact ⟨sub_self z.1.1, by change (0 : Fin (rightPadDim r i) → K) - z.1.2.2 = 0; rw [hz2, sub_self]⟩)

@[simp]
lemma mkSplitComplex_cohom_equiv_mk (H : Fin (N + 1) → Type u)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) (i : Fin (N + 1))
    (z : cocycles (mkSplitComplex K H r) i) :
    mkSplitComplex_cohom_equiv K H r i (cohomMk z) = z.1.1 := rfl

lemma mkSplitComplex_eulerChar (H : Fin (N + 1) → Type u)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module.Finite K (H i)]
    (r : Fin N → ℕ) :
    eulerChar (mkSplitComplex K H r) =
      ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (H i) : ℤ) := by
  rw [eulerChar_eq_cohom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(mkSplitComplex_cohom_equiv K H r i).finrank_eq]

/-- Every submodule of a `K`-vector space admits a `K`-linear retraction. -/
lemma exists_linearProj_of_submodule {V : Type u} [AddCommGroup V] [Module K V]
    (W : Submodule K V) :
    ∃ π : V →ₗ[K] W, ∀ w : W, π w.1 = w := by
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let e := Submodule.prodEquivOfIsCompl W W' hcompl
  refine ⟨(LinearMap.fst K W W').comp e.symm.toLinearMap, fun w => ?_⟩
  have he : e (w, 0) = w.1 := by simp [e]
  change (e.symm w.1).1 = w
  rw [← he, e.symm_apply_apply]

/-- Every surjective `K`-linear map admits a `K`-linear right inverse. -/
lemma exists_linearSection_of_surjective {V W : Type u}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    ∃ s : W →ₗ[K] V, ∀ w : W, f (s w) = w := by
  let b := Module.Basis.ofVectorSpace K W
  let s : W →ₗ[K] V := b.constr K (fun i => (hf (b i)).choose)
  refine ⟨s, fun w => ?_⟩
  have hcomp : f.comp s = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
    exact (hf (b i)).choose_spec
  exact LinearMap.congr_fun hcomp w

/-- Block decomposition `(Fin a → K) × W × (Fin c → K) ≃ₗ[K] (Fin b → K)` when
`a + finrank K W + c = b`. -/
def finBlockEquiv (K : Type u) [Field K] (a : ℕ) (W : Type u)
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (c b : ℕ) (h : a + Module.finrank K W + c = b) :
    ((Fin a → K) × W × (Fin c → K)) ≃ₗ[K] (Fin b → K) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega)

/-- **Exact-Sequence Lifting on Split Complexes (`splitComplexSES_of_cohomSES`):**
Any exact sequence of finite-dimensional cohomology spaces
`0 → H_A 0 → H_B 0 → H_C 0 → H_A 1 → ... → H_B N → H_C N → 0`
lifts to a `BoundedFDComplexSES (mkSplitComplex K H_A r_A) (mkSplitComplex K H_B r_B) (mkSplitComplex K H_C r_C)`
whenever `r_A j + finrank K (ker (φ j.succ)) + r_C j = r_B j` for all `j : Fin N`, with
`cohomMapG ses 0` strictly equal to `ψ 0` under `mkSplitComplex_cohom_equiv`. -/
theorem splitComplexSES_of_cohomSES
    (H_A H_B H_C : Fin (N + 1) → Type u)
    [∀ i, AddCommGroup (H_A i)] [∀ i, Module K (H_A i)] [∀ i, Module.Finite K (H_A i)]
    [∀ i, AddCommGroup (H_B i)] [∀ i, Module K (H_B i)] [∀ i, Module.Finite K (H_B i)]
    [∀ i, AddCommGroup (H_C i)] [∀ i, Module K (H_C i)] [∀ i, Module.Finite K (H_C i)]
    (φ : ∀ i : Fin (N + 1), H_A i →ₗ[K] H_B i)
    (ψ : ∀ i : Fin (N + 1), H_B i →ₗ[K] H_C i)
    (δ : ∀ j : Fin N, H_C j.castSucc →ₗ[K] H_A j.succ)
    (hφ0 : Function.Injective (φ 0))
    (hexact_B : ∀ i : Fin (N + 1), LinearMap.range (φ i) = LinearMap.ker (ψ i))
    (hexact_C : ∀ j : Fin N, LinearMap.range (ψ j.castSucc) = LinearMap.ker (δ j))
    (hexact_A : ∀ j : Fin N, LinearMap.range (δ j) = LinearMap.ker (φ j.succ))
    (hψ_last : Function.Surjective (ψ (Fin.last N)))
    (r_A r_B r_C : Fin N → ℕ)
    (hdim : ∀ j : Fin N, r_A j + Module.finrank K (LinearMap.ker (φ j.succ)) + r_C j = r_B j) :
    ∃ ses : BoundedFDComplexSES
        (mkSplitComplex K H_A r_A) (mkSplitComplex K H_B r_B) (mkSplitComplex K H_C r_C),
      ∀ t : cohom (mkSplitComplex K H_B r_B) 0,
        mkSplitComplex_cohom_equiv K H_C r_C 0 (cohomMapG ses 0 t) =
          ψ 0 (mkSplitComplex_cohom_equiv K H_B r_B 0 t) := by
  classical
  have hπ_ex : ∀ j : Fin N, ∃ π : H_A j.succ →ₗ[K] LinearMap.ker (φ j.succ),
      ∀ w : LinearMap.ker (φ j.succ), π w.1 = w :=
    fun j => exists_linearProj_of_submodule (LinearMap.ker (φ j.succ))
  choose π hπ using hπ_ex
  have hσ_ex : ∀ j : Fin N, ∃ σ : LinearMap.ker (φ j.succ) →ₗ[K] H_C j.castSucc,
      ∀ w : LinearMap.ker (φ j.succ), δ j (σ w) = w.1 := by
    intro j
    let δ' : H_C j.castSucc →ₗ[K] LinearMap.ker (φ j.succ) :=
      (δ j).codRestrict (LinearMap.ker (φ j.succ)) (fun x => by
        rw [← hexact_A j]; exact ⟨x, rfl⟩)
    have hδ'_surj : Function.Surjective δ' := by
      intro w
      have hw : w.1 ∈ LinearMap.range (δ j) := by rw [hexact_A j]; exact w.2
      rcases hw with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    rcases exists_linearSection_of_surjective δ' hδ'_surj with ⟨σ, hσ⟩
    exact ⟨σ, fun w => congrArg Subtype.val (hσ w)⟩
  choose σ hσ using hσ_ex
  let e : ∀ j : Fin N,
      ((Fin (r_A j) → K) × LinearMap.ker (φ j.succ) × (Fin (r_C j) → K)) ≃ₗ[K]
        (Fin (r_B j) → K) :=
    fun j => finBlockEquiv K (r_A j) (LinearMap.ker (φ j.succ)) (r_C j) (r_B j) (hdim j)
  let toL : ∀ (r : Fin N → ℕ) (j : Fin N), (Fin (r j) → K) ≃ₗ[K] (Fin (leftPadDim r j.succ) → K) :=
    fun r j => LinearEquiv.funCongrLeft K K (finCongr (leftPadDim_succ r j))
  let toR : ∀ (r : Fin N → ℕ) (j : Fin N), (Fin (r j) → K) ≃ₗ[K] (Fin (rightPadDim r j.castSucc) → K) :=
    fun r j => LinearEquiv.funCongrLeft K K (finCongr (rightPadDim_castSucc r j))
  have hpadCast : ∀ (r : Fin N → ℕ) (j : Fin N) (u : Fin (rightPadDim r j.castSucc) → K),
      padCastEquiv K r j u = toL r j ((toR r j).symm u) := by
    intro r j u; funext a; rfl
  let fL : ∀ i : Fin (N + 1),
      (H_A i × (Fin (leftPadDim r_A i) → K)) →ₗ[K] (Fin (leftPadDim r_B i) → K) :=
    Fin.cases 0 (fun j =>
      { toFun := fun p => toL r_B j (e j ((toL r_A j).symm p.2, π j p.1, 0))
        map_add' := fun p q => by
          rw [← map_add (toL r_B j), ← map_add (e j)]
          congr 1; simp
        map_smul' := fun c p => by
          change toL r_B j (e j ((toL r_A j).symm (c • p.2), π j (c • p.1), 0)) =
            c • toL r_B j (e j ((toL r_A j).symm p.2, π j p.1, 0))
          rw [← map_smul (toL r_B j), ← map_smul (e j)]
          congr 1; simp })
  let fR : ∀ i : Fin (N + 1),
      (Fin (rightPadDim r_A i) → K) →ₗ[K] (Fin (rightPadDim r_B i) → K) :=
    Fin.lastCases 0 (fun j =>
      { toFun := fun u => toR r_B j (e j ((toR r_A j).symm u, 0, 0))
        map_add' := fun u v => by
          rw [← map_add (toR r_B j), ← map_add (e j)]
          congr 1; simp
        map_smul' := fun c u => by
          change toR r_B j (e j ((toR r_A j).symm (c • u), 0, 0)) =
            c • toR r_B j (e j ((toR r_A j).symm u, 0, 0))
          rw [← map_smul (toR r_B j), ← map_smul (e j)]
          congr 1; simp })
  let f : ∀ i : Fin (N + 1),
      (mkSplitComplex K H_A r_A).obj i →ₗ[K] (mkSplitComplex K H_B r_B).obj i :=
    fun i =>
      { toFun := fun x => (φ i x.1, fL i (x.1, x.2.1), fR i x.2.2)
        map_add' := fun x y =>
          Prod.ext (map_add (φ i) x.1 y.1)
            (Prod.ext (map_add (fL i) (x.1, x.2.1) (y.1, y.2.1)) (map_add (fR i) x.2.2 y.2.2))
        map_smul' := fun c x =>
          Prod.ext (map_smul (φ i) c x.1)
            (Prod.ext (map_smul (fL i) c (x.1, x.2.1)) (map_smul (fR i) c x.2.2)) }
  let gH : ∀ i : Fin (N + 1),
      (H_B i × (Fin (rightPadDim r_B i) → K)) →ₗ[K] H_C i :=
    Fin.lastCases
      { toFun := fun p => ψ (Fin.last N) p.1
        map_add' := fun p q => map_add (ψ (Fin.last N)) p.1 q.1
        map_smul' := fun c p => map_smul (ψ (Fin.last N)) c p.1 }
      (fun j =>
        { toFun := fun p => ψ j.castSucc p.1 + σ j ((e j).symm ((toR r_B j).symm p.2)).2.1
          map_add' := fun p q => by
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          map_smul' := fun c p => by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] })
  let gL : ∀ i : Fin (N + 1),
      (Fin (leftPadDim r_B i) → K) →ₗ[K] (Fin (leftPadDim r_C i) → K) :=
    Fin.cases 0 (fun j =>
      { toFun := fun l => toL r_C j ((e j).symm ((toL r_B j).symm l)).2.2
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp })
  let gR : ∀ i : Fin (N + 1),
      (Fin (rightPadDim r_B i) → K) →ₗ[K] (Fin (rightPadDim r_C i) → K) :=
    Fin.lastCases 0 (fun j =>
      { toFun := fun u => toR r_C j ((e j).symm ((toR r_B j).symm u)).2.2
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp })
  let g : ∀ i : Fin (N + 1),
      (mkSplitComplex K H_B r_B).obj i →ₗ[K] (mkSplitComplex K H_C r_C).obj i :=
    fun i =>
      { toFun := fun x => (gH i (x.1, x.2.2), gL i x.2.1, gR i x.2.2)
        map_add' := fun x y =>
          Prod.ext (map_add (gH i) (x.1, x.2.2) (y.1, y.2.2))
            (Prod.ext (map_add (gL i) x.2.1 y.2.1) (map_add (gR i) x.2.2 y.2.2))
        map_smul' := fun c x =>
          Prod.ext (map_smul (gH i) c (x.1, x.2.2))
            (Prod.ext (map_smul (gL i) c x.2.1) (map_smul (gR i) c x.2.2)) }
  have hf_inj : ∀ i, Function.Injective (f i) := by
    intro i
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx1 : φ i x.1 = 0 := congrArg Prod.fst hx
    have hxL : fL i (x.1, x.2.1) = 0 := congrArg (fun p => p.2.1) hx
    have hxR : fR i x.2.2 = 0 := congrArg (fun p => p.2.2) hx
    have hx_1_0 : x.1 = 0 ∧ x.2.1 = 0 := by
      refine Fin.cases ?_ ?_ i x.1 x.2.1 hx1 hxL
      · intro h l hφ _
        refine ⟨hφ0 (by rw [hφ, map_zero]), ?_⟩
        funext a
        have : a.val < 0 := by simpa [leftPadDim_zero] using a.isLt
        omega
      · intro j h l hφ hfl
        simp only [fL, Fin.cases_succ, LinearMap.coe_mk, AddHom.coe_mk] at hfl
        have htuple : ((toL r_A j).symm l, π j h, (0 : Fin (r_C j) → K)) = 0 :=
          (e j).injective ((toL r_B j).injective (by rwa [map_zero, map_zero]))
        have hl0 : (toL r_A j).symm l = 0 := congrArg Prod.fst htuple
        have hπ0 : π j h = 0 := congrArg (fun p => p.2.1) htuple
        have hmem : h ∈ LinearMap.ker (φ j.succ) := hφ
        have hh0 : (⟨h, hmem⟩ : LinearMap.ker (φ j.succ)) = 0 := by
          rw [← hπ j ⟨h, hmem⟩, hπ0]
        exact ⟨congrArg Subtype.val hh0, (toL r_A j).symm.injective (by rwa [map_zero])⟩
    have hx_R_0 : x.2.2 = 0 := by
      refine Fin.lastCases ?_ ?_ i x.2.2 hxR
      · intro u _
        funext a
        have : a.val < 0 := by simpa [rightPadDim_last] using a.isLt
        omega
      · intro j u hfr
        simp only [fR, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk] at hfr
        have htuple : ((toR r_A j).symm u, (0 : LinearMap.ker (φ j.succ)), (0 : Fin (r_C j) → K)) = 0 :=
          (e j).injective ((toR r_B j).injective (by rwa [map_zero, map_zero]))
        have hu0 : (toR r_A j).symm u = 0 := congrArg Prod.fst htuple
        exact (toR r_A j).symm.injective (by rwa [map_zero])
    exact Prod.ext hx_1_0.1 (Prod.ext hx_1_0.2 hx_R_0)
  have hg_surj : ∀ i, Function.Surjective (g i) := by
    intro i y
    have hl_ex : ∃ l_B : Fin (leftPadDim r_B i) → K, gL i l_B = y.2.1 := by
      refine Fin.cases ?_ ?_ i y.2.1
      · intro lC
        refine ⟨0, ?_⟩
        funext a
        have : a.val < 0 := by simpa [leftPadDim_zero] using a.isLt
        omega
      · intro j lC
        refine ⟨toL r_B j (e j (0, 0, (toL r_C j).symm lC)), ?_⟩
        simp [gL]
    rcases hl_ex with ⟨l_B, hl_B⟩
    have hhu_ex : ∃ (h_B : H_B i) (u_B : Fin (rightPadDim r_B i) → K),
        gH i (h_B, u_B) = y.1 ∧ gR i u_B = y.2.2 := by
      refine Fin.lastCases ?_ ?_ i y.1 y.2.2
      · intro hC uC
        rcases hψ_last hC with ⟨hB, hhB⟩
        refine ⟨hB, 0, ?_, ?_⟩
        · simp [gH, hhB]
        · funext a
          have : a.val < 0 := by simpa [rightPadDim_last] using a.isLt
          omega
      · intro j hC uC
        let kR : LinearMap.ker (φ j.succ) :=
          ⟨δ j hC, by rw [← hexact_A j]; exact ⟨hC, rfl⟩⟩
        have hker : hC - σ j kR ∈ LinearMap.ker (δ j) := by
          change δ j (hC - σ j kR) = 0
          rw [map_sub, hσ j kR]
          exact sub_self _
        rw [← hexact_C j] at hker
        rcases hker with ⟨hB, hhB⟩
        refine ⟨hB, toR r_B j (e j (0, kR, (toR r_C j).symm uC)), ?_, ?_⟩
        · simp [gH, hhB]
        · simp [gR]
    rcases hhu_ex with ⟨h_B, u_B, hh_B, hu_B⟩
    exact ⟨(h_B, l_B, u_B), Prod.ext hh_B (Prod.ext hl_B hu_B)⟩
  have hexact : ∀ i, LinearMap.range (f i) = LinearMap.ker (g i) := by
    intro i
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      change g i (f i a) = 0
      apply Prod.ext
      · change gH i (φ i a.1, fR i a.2.2) = 0
        refine Fin.lastCases ?_ ?_ i a.1 a.2.2
        · intro hA _
          simp only [gH, Fin.lastCases_last, LinearMap.coe_mk, AddHom.coe_mk]
          have : φ (Fin.last N) hA ∈ LinearMap.ker (ψ (Fin.last N)) := by
            rw [← hexact_B (Fin.last N)]; exact ⟨hA, rfl⟩
          exact this
        · intro j hA uA
          simp only [gH, fR, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.symm_apply_apply, map_zero, add_zero]
          have : φ j.castSucc hA ∈ LinearMap.ker (ψ j.castSucc) := by
            rw [← hexact_B j.castSucc]; exact ⟨hA, rfl⟩
          exact this
      · apply Prod.ext
        · change gL i (fL i (a.1, a.2.1)) = 0
          refine Fin.cases ?_ ?_ i a.1 a.2.1
          · intro _ _
            funext k
            have : k.val < 0 := by simpa [leftPadDim_zero] using k.isLt
            omega
          · intro j hA lA
            simp [gL, fL]
        · change gR i (fR i a.2.2) = 0
          refine Fin.lastCases ?_ ?_ i a.2.2
          · intro _
            funext k
            have : k.val < 0 := by simpa [rightPadDim_last] using k.isLt
            omega
          · intro j uA
            simp [gR, fR]
    · intro hx
      have hxH : gH i (x.1, x.2.2) = 0 := congrArg Prod.fst hx
      have hxL : gL i x.2.1 = 0 := congrArg (fun p => p.2.1) hx
      have hxR : gR i x.2.2 = 0 := congrArg (fun p => p.2.2) hx
      have hR_lift : ψ i x.1 = 0 ∧ ∃ uA : Fin (rightPadDim r_A i) → K, fR i uA = x.2.2 := by
        refine Fin.lastCases ?_ ?_ i x.1 x.2.2 hxH hxR
        · intro hB uB hH _
          simp only [gH, Fin.lastCases_last, LinearMap.coe_mk, AddHom.coe_mk] at hH
          refine ⟨hH, 0, ?_⟩
          funext a
          have : a.val < 0 := by simpa [rightPadDim_last] using a.isLt
          omega
        · intro j hB uB hH hR
          simp only [gH, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk] at hH
          simp only [gR, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk] at hR
          set tup := (e j).symm ((toR r_B j).symm uB)
          have hδ_zero : δ j (ψ j.castSucc hB) = 0 := by
            have : ψ j.castSucc hB ∈ LinearMap.ker (δ j) := by
              rw [← hexact_C j]; exact ⟨hB, rfl⟩
            exact this
          have hkR0 : tup.2.1 = 0 := by
            have h1 := congrArg (δ j) hH
            rw [map_add, map_zero, hδ_zero, zero_add, hσ j tup.2.1] at h1
            exact Subtype.ext h1
          have huC0 : tup.2.2 = 0 := (toR r_C j).injective (by rwa [map_zero])
          have hψ0 : ψ j.castSucc hB = 0 := by
            rw [hkR0, map_zero, add_zero] at hH
            exact hH
          refine ⟨hψ0, toR r_A j tup.1, ?_⟩
          simp only [fR, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.symm_apply_apply]
          rw [← hkR0, ← huC0]
          change toR r_B j (e j tup) = uB
          simp [tup]
      rcases hR_lift with ⟨hψ0, uA, huA⟩
      have hφ_mem : x.1 ∈ LinearMap.range (φ i) := by rw [hexact_B i]; exact hψ0
      rcases hφ_mem with ⟨hA', hhA'⟩
      have hHL_lift : ∃ (hA : H_A i) (lA : Fin (leftPadDim r_A i) → K),
          φ i hA = x.1 ∧ fL i (hA, lA) = x.2.1 := by
        refine Fin.cases ?_ ?_ i x.1 x.2.1 hA' hhA' hxL
        · intro hB lB hA0 hhA0 _
          refine ⟨hA0, 0, hhA0, ?_⟩
          funext a
          have : a.val < 0 := by simpa [leftPadDim_zero] using a.isLt
          omega
        · intro j hB lB hA0 hhA0 hL
          simp only [gL, Fin.cases_succ, LinearMap.coe_mk, AddHom.coe_mk] at hL
          set tup := (e j).symm ((toL r_B j).symm lB)
          have hlC0 : tup.2.2 = 0 := (toL r_C j).injective (by rwa [map_zero])
          let hA : H_A j.succ := hA0 + (tup.2.1.1 - (π j hA0).1)
          have hφ_hA : φ j.succ hA = hB := by
            have ht0 : φ j.succ tup.2.1.1 = 0 := tup.2.1.2
            have hp0 : φ j.succ (π j hA0).1 = 0 := (π j hA0).2
            simp only [hA, map_add, map_sub, hhA0, ht0, hp0, sub_self, add_zero]
          have hπ_hA : π j hA = tup.2.1 := by
            have hdiff_mem : tup.2.1.1 - (π j hA0).1 ∈ LinearMap.ker (φ j.succ) :=
              (LinearMap.ker (φ j.succ)).sub_mem tup.2.1.2 (π j hA0).2
            have h1 : π j (tup.2.1.1 - (π j hA0).1) = ⟨tup.2.1.1 - (π j hA0).1, hdiff_mem⟩ :=
              hπ j ⟨tup.2.1.1 - (π j hA0).1, hdiff_mem⟩
            dsimp only [hA]
            rw [map_add, h1]
            apply Subtype.ext
            simp
          refine ⟨hA, toL r_A j tup.1, hφ_hA, ?_⟩
          simp only [fL, Fin.cases_succ, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.symm_apply_apply, hπ_hA]
          rw [← hlC0]
          change toL r_B j (e j tup) = lB
          simp [tup]
      rcases hHL_lift with ⟨hA, lA, hhA, hlA⟩
      exact ⟨(hA, lA, uA), Prod.ext hhA (Prod.ext hlA huA)⟩
  have hcomm_f : ∀ j : Fin N,
      ((mkSplitComplex K H_B r_B).diff j).comp (f j.castSucc) =
        (f j.succ).comp ((mkSplitComplex K H_A r_A).diff j) := by
    intro j
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change (0 : H_B j.succ) = φ j.succ 0
      exact (map_zero (φ j.succ)).symm
    · apply Prod.ext
      · change padCastEquiv K r_B j (fR j.castSucc x.2.2) =
          fL j.succ (0, padCastEquiv K r_A j x.2.2)
        simp only [fR, fL, Fin.lastCases_castSucc, Fin.cases_succ, LinearMap.coe_mk, AddHom.coe_mk,
          map_zero]
        rw [hpadCast r_B j, hpadCast r_A j]
        simp
      · change (0 : Fin (rightPadDim r_B j.succ) → K) = fR j.succ 0
        exact (map_zero (fR j.succ)).symm
  have hcomm_g : ∀ j : Fin N,
      ((mkSplitComplex K H_C r_C).diff j).comp (g j.castSucc) =
        (g j.succ).comp ((mkSplitComplex K H_B r_B).diff j) := by
    intro j
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change (0 : H_C j.succ) = gH j.succ (0, 0)
      exact (map_zero (gH j.succ)).symm
    · apply Prod.ext
      · change padCastEquiv K r_C j (gR j.castSucc x.2.2) =
          gL j.succ (padCastEquiv K r_B j x.2.2)
        simp only [gR, gL, Fin.lastCases_castSucc, Fin.cases_succ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hpadCast r_C j, hpadCast r_B j]
        simp
      · change (0 : Fin (rightPadDim r_C j.succ) → K) = gR j.succ 0
        exact (map_zero (gR j.succ)).symm
  let ses : BoundedFDComplexSES
      (mkSplitComplex K H_A r_A) (mkSplitComplex K H_B r_B) (mkSplitComplex K H_C r_C) :=
    { f := f
      g := g
      f_inj := hf_inj
      g_surj := hg_surj
      exact := hexact
      comm_f := hcomm_f
      comm_g := hcomm_g }
  refine ⟨ses, fun t => ?_⟩
  induction t using cohom_ind with
  | h z =>
    rw [cohomMapG_mk, mkSplitComplex_cohom_equiv_mk, mkSplitComplex_cohom_equiv_mk]
    have hz2 : z.1.2.2 = 0 := (mkSplitComplex_mem_cocycles r_B 0 z.1).mp z.2
    change gH 0 (z.1.1, z.1.2.2) = ψ 0 z.1.1
    rw [hz2]
    cases N with
    | zero => rfl
    | succ N' =>
      have h0 : (0 : Fin (N' + 1 + 1)) = (0 : Fin (N' + 1)).castSucc := rfl
      change gH (0 : Fin (N' + 1)).castSucc (z.1.1, 0) = ψ (0 : Fin (N' + 1)).castSucc z.1.1
      simp only [gH, Fin.lastCases_castSucc, LinearMap.coe_mk, AddHom.coe_mk, map_zero, Prod.snd_zero,
        Prod.fst_zero, add_zero]

end SplitComplex

/-! ### Section 2: Čech Long Exact Sequence & Inductive Padding (`defaultPad_valid`) -/

section CechLESAndPadding

variable {K : Type u} [Field K] {N : ℕ}

/-- Injectivity of `cechHMap f 0` when `f : M' → M` is injective. -/
lemma cechH0_map_injective {M' M : GradedSModule K N}
    (f : GradedSHom M' M) (hf : Function.Injective f) :
    Function.Injective (cechHMap f 0) := by
  intro a b h
  apply Subtype.ext
  funext σ
  exact locDegZero_map_injective f hf σ (congrFun (congrArg Subtype.val h) σ)

/-- Exactness of `CechH q M' →[f*] CechH q M →[g*] CechH q M''` at `CechH q M`. -/
theorem cechH_exact_at_mid {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) :
    LinearMap.range (cechHMap f q) = LinearMap.ker (cechHMap g q) := by
  cases q with
  | zero =>
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      exact cechMap_g_f_eq_zero f g hexact 0 a.1
    · intro hker
      have hgb : cechMap g 0 b.1 = 0 := congrArg Subtype.val hker
      have hpull : ∀ σ : Simplex N 0, ∃ a : LocDegZero M' σ, LocDegZero.map f σ a = b.1 σ :=
        fun σ => locDegZero_exact f g hexact σ (b.1 σ) (congrFun hgb σ)
      choose a ha using hpull
      have hfa : cechMap f 0 a = b.1 := funext ha
      have hda : cechDiff M' 0 a = 0 := by
        funext σ
        apply locDegZero_map_injective f hf σ
        have h1 : cechMap f 1 (cechDiff M' 0 a) = 0 := by
          rw [cechMap_cechDiff, hfa, b.2]
        exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
      exact ⟨⟨a, hda⟩, Subtype.ext hfa⟩
  | succ q' =>
    ext y
    induction y using cechH_succ_ind with
    | h b =>
    constructor
    · rintro ⟨x, hx⟩
      refine cechH_succ_ind (fun a hx => ?_) x hx
      change cechHMap g (q' + 1) (cechHMk b) = 0
      rw [← hx, cechHMap_succ_mk, cechHMap_succ_mk, cechHMk_eq_zero]
      change cechMap g (q' + 1) (cechMap f (q' + 1) a.1) ∈ LinearMap.range (cechDiff M'' q')
      rw [cechMap_g_f_eq_zero f g hexact (q' + 1) a.1]
      exact Submodule.zero_mem _
    · intro hker
      change cechHMap g (q' + 1) (cechHMk b) = 0 at hker
      rw [cechHMap_succ_mk, cechHMk_eq_zero] at hker
      rcases hker with ⟨c, hc⟩
      have hlift : ∀ σ : Simplex N q', ∃ v : LocDegZero M σ, LocDegZero.map g σ v = c σ :=
        fun σ => locDegZero_map_surjective g hg σ (c σ)
      choose b₀ hb₀ using hlift
      have hgb₀ : cechMap g q' b₀ = c := funext hb₀
      have hgb : cechMap g (q' + 1) (b.1 - cechDiff M q' b₀) = 0 := by
        rw [map_sub, cechMap_cechDiff, hgb₀]
        have hc' : cechDiff M'' q' c = cechMap g (q' + 1) b.1 := hc
        rw [hc', sub_self]
      have hpull : ∀ σ : Simplex N (q' + 1), ∃ a : LocDegZero M' σ,
          LocDegZero.map f σ a = (b.1 - cechDiff M q' b₀) σ :=
        fun σ => locDegZero_exact f g hexact σ _ (congrFun hgb σ)
      choose a ha using hpull
      have hfa : cechMap f (q' + 1) a = b.1 - cechDiff M q' b₀ := funext ha
      have hda : cechDiff M' (q' + 1) a = 0 := by
        funext σ
        apply locDegZero_map_injective f hf σ
        have h1 : cechMap f (q' + 2) (cechDiff M' (q' + 1) a) = 0 := by
          rw [cechMap_cechDiff, hfa, map_sub, b.2]
          have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M q') b₀
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
          rw [hdd, sub_self]
        exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
      refine ⟨cechHMk ⟨a, hda⟩, ?_⟩
      rw [cechHMap_succ_mk, cechHMk_eq_mk]
      change cechMap f (q' + 1) a - b.1 ∈ LinearMap.range (cechDiff M q')
      rw [hfa, sub_sub_cancel_left]
      exact ⟨-b₀, by rw [map_neg]⟩

/-- Exactness of `CechH q M'' →[δ] CechH (q + 1) M' →[f*] CechH (q + 1) M` at `CechH (q + 1) M'`. -/
theorem cechH_exact_at_sub {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) :
    LinearMap.range (cechConnecting f g hf hg hexact q) = LinearMap.ker (cechHMap f (q + 1)) := by
  ext y
  induction y using cechH_succ_ind with
  | h a =>
  constructor
  · rintro ⟨x, hx⟩
    have hcoc_case : ∀ c'' : LinearMap.ker (cechDiff M'' q),
        cechConnectingCocycle f g hf hg hexact q c'' = cechHMk a →
        cechHMap f (q + 1) (cechHMk a) = 0 := by
      intro c'' hc''
      rcases cechConnecting_exists f g hf hg hexact q c'' with ⟨b, a', hb, ha'⟩
      rw [cechConnectingCocycle_apply_of_lift f g hf hg hexact q hb ha'] at hc''
      rw [← hc'', cechHMap_succ_mk, cechHMk_eq_zero]
      exact ⟨b, ha'.symm⟩
    cases q with
    | zero => exact hcoc_case x hx
    | succ q' =>
      refine cechH_succ_ind (fun c'' hx => hcoc_case c'' hx) x hx
  · intro hker
    change cechHMap f (q + 1) (cechHMk a) = 0 at hker
    rw [cechHMap_succ_mk, cechHMk_eq_zero] at hker
    rcases hker with ⟨b, hb⟩
    have hc_coc : cechDiff M'' q (cechMap g q b) = 0 := by
      rw [← cechMap_cechDiff, hb]
      exact cechMap_g_f_eq_zero f g hexact (q + 1) a.1
    cases q with
    | zero =>
      refine ⟨⟨cechMap g 0 b, hc_coc⟩, ?_⟩
      exact cechConnectingCocycle_apply_of_lift f g hf hg hexact 0 rfl hb.symm
    | succ q' =>
      refine ⟨cechHMk ⟨cechMap g (q' + 1) b, hc_coc⟩, ?_⟩
      exact cechConnectingCocycle_apply_of_lift f g hf hg hexact (q' + 1) rfl hb.symm

/-- Dimension subadditivity in the Čech long exact sequence:
`finrank K (CechH q M'') ≤ finrank K (CechH q M) + finrank K (CechH (q + 1) M')`. -/
lemma cechH_finrank_le_of_ses {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ)
    [Module.Finite K (CechH q M)] [Module.Finite K (CechH (q + 1) M')]
    [Module.Finite K (CechH q M'')] :
    Module.finrank K (CechH q M'') ≤
      Module.finrank K (CechH q M) + Module.finrank K (CechH (q + 1) M') := by
  let δ := cechConnecting f g hf hg hexact q
  have hrk := LinearMap.finrank_range_add_finrank_ker δ
  have hker_le : Module.finrank K (LinearMap.ker δ) ≤ Module.finrank K (CechH q M) := by
    rw [← cechH_exact_at_quot f g hf hg hexact q]
    exact LinearMap.finrank_range_le (cechHMap g q)
  have hrange_le : Module.finrank K (LinearMap.range δ) ≤ Module.finrank K (CechH (q + 1) M') :=
    Submodule.finrank_le _
  omega

/-- Surjectivity of `cechHMap g N` at top degree `N` (since `CechH (N + 1) M' = 0`). -/
lemma cechH_top_surjective {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m) :
    Function.Surjective (cechHMap g N) := by
  intro y
  have hsub : Subsingleton (CechH (N + 1) M') := cechH_subsingleton_of_gt M' (Nat.lt_succ_self N)
  have hy : y ∈ LinearMap.ker (cechConnecting f g hf hg hexact N) :=
    Subsingleton.elim (cechConnecting f g hf hg hexact N y) 0
  rw [← cechH_exact_at_quot f g hf hg hexact N] at hy
  exact hy

/-- Total cohomology dimension `∑_{q=0}^N finrank_K CechH q ((S/I)(k))` for a homogeneous ideal `I`. -/
def idealCohomSum (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (k : ℤ) : ℕ :=
  ∑ q : Fin (N + 1),
    Module.finrank K (CechH (q : ℕ) ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist k))

/-- Monotone symmetric window bound `M_I(K) = ∑_{u ∈ [-K, K]} idealCohomSum I hI u`. -/
def idealCohomBound (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (K_rad : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), idealCohomSum I hI u

lemma idealCohomBound_mono (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) {a b : ℕ} (hab : a ≤ b) :
    idealCohomBound I hI a ≤ idealCohomBound I hI b := by
  unfold idealCohomBound
  apply Finset.sum_le_sum_of_subset
  intro u hu
  rw [Finset.mem_Icc] at hu ⊢
  omega

lemma idealCohomSum_le_bound (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) {u : ℤ} {K_rad : ℕ}
    (hlo : -(K_rad : ℤ) ≤ u) (hhi : u ≤ (K_rad : ℤ)) :
    idealCohomSum I hI u ≤ idealCohomBound I hI K_rad :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

lemma idealCohomSum_hyperplane_le (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {m : ℕ} (s : PolyRing K N) (hs : s.IsHomogeneous m)
    (hnzd : ∀ x : PolyRing K N ⧸ I, s • x = 0 → x = 0) (k : ℤ) :
    idealCohomSum (I ⊔ Ideal.span {s}) (isGradedSubmodule_sup_span_singleton I hI hs) k ≤
      idealCohomSum I hI k + idealCohomSum I hI (k - (m : ℤ)) := by
  let hJ := isGradedSubmodule_sup_span_singleton I hI hs
  have hfinI : Module.Finite (PolyRing K N)
      (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
    Module.Finite.quotient (PolyRing K N) I
  have hfinJ : Module.Finite (PolyRing K N)
      (gradedQuotient (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s}) hJ).carrier :=
    Module.Finite.quotient (PolyRing K N) (I ⊔ Ideal.span {s})
  let M' := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist (k - (m : ℤ))
  let M := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist k
  let M'' := (gradedQuotient (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s}) hJ).twist k
  let f : GradedSHom M' M :=
    { toLinearMap :=
        { toFun := fun x => s • x
          map_add' := fun x y => smul_add s x y
          map_smul' := fun r x => by
            change s • (r • x) = r • (s • x)
            rw [smul_comm] }
      map_piece := fun d {x} hx => by
        change s • x ∈ (gradedQuotient (GradedSModule.polyModule K N) I hI).piece (d + k)
        have h1 := (gradedQuotient (GradedSModule.polyModule K N) I hI).smul_homogeneous hs
          (d + (k - (m : ℤ))) hx
        have heq : d + (k - (m : ℤ)) + (m : ℤ) = d + k := by ring
        rwa [heq] at h1 }
  let g : GradedSHom M M'' :=
    { toLinearMap := Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {s})
      map_piece := fun d {x} hx => by
        change Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {s}) x ∈
          (gradedQuotient (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s}) hJ).piece (d + k)
        rcases hx with ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩ }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact hnzd
  have hg_surj : Function.Surjective g :=
    Submodule.factor_surjective (le_sup_left : I ≤ I ⊔ Ideal.span {s})
  have hexact : ∀ x : M.carrier, g x = 0 ↔ ∃ y : M'.carrier, f y = x := by
    intro x
    rcases Submodule.Quotient.mk_surjective I x with ⟨p, rfl⟩
    change (Submodule.Quotient.mk p : PolyRing K N ⧸ (I ⊔ Ideal.span {s})) = 0 ↔
      ∃ y : PolyRing K N ⧸ I, s • y = Submodule.Quotient.mk p
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hp
      rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, hab⟩
      rcases Ideal.mem_span_singleton.mp hb with ⟨q, rfl⟩
      refine ⟨Submodule.Quotient.mk q, ?_⟩
      change Submodule.Quotient.mk (s * q) = Submodule.Quotient.mk p
      rw [Submodule.Quotient.eq, ← hab]
      have : s * q - (a + s * q) = -a := by ring
      rw [this]
      exact I.neg_mem ha
    · rintro ⟨y, hy⟩
      rcases Submodule.Quotient.mk_surjective I y with ⟨q, rfl⟩
      change Submodule.Quotient.mk (s * q) = Submodule.Quotient.mk p at hy
      rw [Submodule.Quotient.eq] at hy
      have hsq : p = (p - s * q) + s * q := by ring
      rw [hsq]
      exact Submodule.add_mem_sup (I.neg_mem hy |> fun h => by simpa [neg_sub] using h)
        (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
  unfold idealCohomSum
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ q : Fin (N + 1),
      Module.finrank K (CechH (q : ℕ) M'') ≤
        Module.finrank K (CechH (q : ℕ) M) +
        (if h : (q : ℕ) + 1 < N + 1 then
          Module.finrank K (CechH ((q : ℕ) + 1) M')
        else 0) := by
    intro q
    have h1 := cechH_finrank_le_of_ses f g hf_inj hg_surj hexact (q : ℕ)
    split_ifs with hlt
    · exact h1
    · have hsub : Subsingleton (CechH ((q : ℕ) + 1) M') :=
        cechH_subsingleton_of_gt M' (by omega)
      have h0 : Module.finrank K (CechH ((q : ℕ) + 1) M') = 0 := Module.finrank_zero_of_subsingleton
      omega
  calc ∑ q : Fin (N + 1), Module.finrank K (CechH (q : ℕ) M'')
      ≤ ∑ q : Fin (N + 1),
          (Module.finrank K (CechH (q : ℕ) M) +
            (if h : (q : ℕ) + 1 < N + 1 then
              Module.finrank K (CechH ((q : ℕ) + 1) M')
            else 0)) := Finset.sum_le_sum fun q _ => hterm q
    _ = ∑ q : Fin (N + 1), Module.finrank K (CechH (q : ℕ) M) +
        ∑ q : Fin (N + 1),
          (if h : (q : ℕ) + 1 < N + 1 then
            Module.finrank K (CechH ((q : ℕ) + 1) M')
          else 0) := Finset.sum_add_distrib
    _ ≤ ∑ q : Fin (N + 1), Module.finrank K (CechH (q : ℕ) M) +
        ∑ q : Fin (N + 1), Module.finrank K (CechH (q : ℕ) M') := by
        apply Nat.add_le_add_left
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last N : Fin (N + 1)) : ℕ) + 1 < N + 1 := by simp
        simp only [hlast, ↓reduceDIte, add_zero]
        have hcast : ∀ j : Fin N,
            (if h : ((j.castSucc : Fin (N + 1)) : ℕ) + 1 < N + 1 then
              Module.finrank K (CechH (((j.castSucc : Fin (N + 1)) : ℕ) + 1) M')
            else 0) = Module.finrank K (CechH (j.succ : ℕ) M') := by
          intro j
          simp
        simp_rw [hcast]
        rw [Fin.sum_univ_succ]
        omega
    _ = ∑ q : Fin (N + 1),
          (Module.finrank K (CechH (q : ℕ) M) + Module.finrank K (CechH (q : ℕ) M')) :=
        Finset.sum_add_distrib.symm

lemma idealCohomBound_hyperplane_le (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {m : ℕ} (s : PolyRing K N) (hs : s.IsHomogeneous m)
    (hnzd : ∀ x : PolyRing K N ⧸ I, s • x = 0 → x = 0)
    {K_rad : ℕ} (hmK : m ≤ K_rad) :
    idealCohomBound (I ⊔ Ideal.span {s}) (isGradedSubmodule_sup_span_singleton I hI hs) K_rad ≤
      2 * idealCohomBound I hI (2 * K_rad) := by
  unfold idealCohomBound
  calc ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ),
          idealCohomSum (I ⊔ Ideal.span {s}) (isGradedSubmodule_sup_span_singleton I hI hs) u
      ≤ ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ),
          (idealCohomSum I hI u + idealCohomSum I hI (u - (m : ℤ))) :=
        Finset.sum_le_sum fun u _ => idealCohomSum_hyperplane_le I hI s hs hnzd u
    _ = (∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), idealCohomSum I hI u) +
        (∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), idealCohomSum I hI (u - (m : ℤ))) :=
        Finset.sum_add_distrib
    _ ≤ (∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ), idealCohomSum I hI u) +
        (∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ), idealCohomSum I hI u) := by
        apply Nat.add_le_add
        · apply Finset.sum_le_sum_of_subset
          intro u hu
          rw [Finset.mem_Icc] at hu ⊢
          omega
        · have hshift :
              ∑ u ∈ Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ), idealCohomSum I hI (u - (m : ℤ)) =
                ∑ v ∈ (Finset.Icc (-(K_rad : ℤ)) (K_rad : ℤ)).image (fun u => u - (m : ℤ)),
                  idealCohomSum I hI v := by
            rw [Finset.sum_image]
            intro a _ b _ h
            exact sub_left_inj.mp h
          rw [hshift]
          apply Finset.sum_le_sum_of_subset
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          rw [Finset.mem_Icc] at hu ⊢
          omega
    _ = 2 * ∑ u ∈ Finset.Icc (-((2 * K_rad : ℕ) : ℤ)) ((2 * K_rad : ℕ) : ℤ), idealCohomSum I hI u := by
        omega

/-- Recursive step bound `padStep d M k` for `d`-step inductive hyperplane padding. -/
def padStep : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, M, k => M k + (d + 2) ^ k * padStep d (fun t => 2 * M (2 * t)) k

lemma padStep_mono_M (d : ℕ) {M₁ M₂ : ℕ → ℕ} {k : ℕ} (hM : ∀ t ≥ k, M₁ t ≤ M₂ t) :
    padStep d M₁ k ≤ padStep d M₂ k := by
  induction d generalizing M₁ M₂ with
  | zero => simp [padStep]
  | succ d ih =>
    simp only [padStep]
    apply Nat.add_le_add (hM k le_rfl)
    apply Nat.mul_le_mul_left
    exact ih (fun t ht => Nat.mul_le_mul_left 2 (hM (2 * t) (by omega)))

lemma padStep_mono_k (d : ℕ) {M : ℕ → ℕ} (hM : Monotone M) {a b : ℕ} (hab : a ≤ b) :
    padStep d M a ≤ padStep d M b := by
  induction d generalizing M with
  | zero => simp [padStep]
  | succ d ih =>
    simp only [padStep]
    apply Nat.add_le_add (hM hab)
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by omega) hab
    · exact ih (fun x y hxy => Nat.mul_le_mul_left 2 (hM (by omega)))

/-- Elementary power inequality `(d + 2) ^ m + 1 ≤ (d + 3) ^ m` for all `m ≥ 1`. -/
lemma pow_add_one_le_succ_pow (d : ℕ) : ∀ m ≥ 1, (d + 2) ^ m + 1 ≤ (d + 3) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hprev := ih (Nat.succ_pos m')
      have h1 : (d + 3) ^ (m' + 1 + 1) = (d + 3) * (d + 3) ^ (m' + 1) := by rw [pow_succ']
      have h2 : (d + 2) ^ (m' + 1 + 1) = (d + 2) * (d + 2) ^ (m' + 1) := by rw [pow_succ']
      rw [h1, h2]
      have h3 : (d + 3) * ((d + 2) ^ (m' + 1) + 1) ≤ (d + 3) * (d + 3) ^ (m' + 1) :=
        Nat.mul_le_mul_left (d + 3) hprev
      have hpos : 1 ≤ (d + 2) ^ (m' + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith

/-- Iteration lower bound: if `f (k + 1) ≥ c * f k + step (k + 1)` for all `k`, then
`f (a + m) ≥ c ^ m * f a + step (a + m)` for all `m ≥ 1`. -/
lemma iter_step_ge {f : ℕ → ℕ} {c : ℕ} {step : ℕ → ℕ}
    (hstep : ∀ k : ℕ, c * f k + step (k + 1) ≤ f (k + 1)) (a : ℕ) :
    ∀ m ≥ 1, c ^ m * f a + step (a + m) ≤ f (a + m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hstep a
    | succ m' =>
      have hprev := ih (Nat.succ_pos m')
      have hlast := hstep (a + (m' + 1))
      have hpow : c ^ (m' + 1 + 1) = c * c ^ (m' + 1) := by rw [pow_succ']
      rw [hpow, mul_assoc]
      have hmul : c * (c ^ (m' + 1) * f a) ≤ c * f (a + (m' + 1)) :=
        Nat.mul_le_mul_left c (le_trans (Nat.le_add_right _ _) hprev)
      have ha : a + (m' + 1) + 1 = a + (m' + 1 + 1) := by omega
      rw [ha] at hlast
      omega

/-- Linear recurrence for the intermediate interpolation sequence
`x 0 = A`, `x (u + 1) = c * x u + g (u + 1)`. -/
def interpSeq (c A : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => A
  | u + 1 => c * interpSeq c A g u + g (u + 1)

lemma interpSeq_le (c A B : ℕ) (hc : 2 ≤ c) (g : ℕ → ℕ) :
    ∀ u : ℕ, (∀ t ≤ u, g t ≤ B) →
      interpSeq c A g u ≤ c ^ u * A + (c ^ u - 1) * B := by
  intro u
  induction u with
  | zero =>
    intro _; simp [interpSeq]
  | succ u ih =>
    intro hB
    have hprev := ih (fun t ht => hB t (Nat.le_succ_of_le ht))
    have hgu : g (u + 1) ≤ B := hB (u + 1) le_rfl
    have hpow_ge : 1 ≤ c ^ u := Nat.one_le_pow u c (by omega)
    have hpow_succ : c ^ (u + 1) = c * c ^ u := by rw [pow_succ']
    simp only [interpSeq]
    have h1 : c * interpSeq c A g u ≤ c * (c ^ u * A + (c ^ u - 1) * B) :=
      Nat.mul_le_mul_left c hprev
    have h2 : c * (c ^ u - 1) + 1 ≤ c * c ^ u - 1 := by
      have hmul : c * (c ^ u - 1) = c * c ^ u - c := by
        simpa using Nat.mul_sub_left_distrib c (c ^ u) 1
      have hcc : c ≤ c * c ^ u := Nat.le_mul_of_pos_right c hpow_ge
      omega
    calc c * interpSeq c A g u + g (u + 1)
        ≤ c * (c ^ u * A + (c ^ u - 1) * B) + B := Nat.add_le_add h1 hgu
      _ = c * c ^ u * A + (c * (c ^ u - 1) + 1) * B := by ring
      _ ≤ c * c ^ u * A + (c * c ^ u - 1) * B :=
          Nat.add_le_add_left (Nat.mul_le_mul_right B h2) _
      _ = c ^ (u + 1) * A + (c ^ (u + 1) - 1) * B := by rw [hpow_succ]

/-- Recursive validity predicate for acyclic padding ranks `r : ℤ → Fin N → ℕ` on a
`d`-dimensional closed projective subscheme `V(I) ⊂ ℙ^N`: at every hyperplane section step
`I ↦ I ⊔ Ideal.span {s}` (with `s` homogeneous of degree `m ≥ 1` and a non-zerodivisor on `S ⧸ I`),
there exist valid child padding ranks `r'` satisfying the exact dimension relation
`r (n*m) j + finrank (ker (·s)) + r' ((n+1)*m) j = r ((n+1)*m) j`. -/
def ValidPad : ∀ (_d : ℕ) (I : Ideal (PolyRing K N))
    (_hI : IsGradedSubmodule (GradedSModule.polyModule K N) I),
    (ℤ → Fin N → ℕ) → Prop
  | 0, _, _, _ => True
  | d + 1, I, hI, r =>
    ∀ (m : ℕ), 1 ≤ m → ∀ (s : PolyRing K N) (hs : s.IsHomogeneous m),
      (∀ x : PolyRing K N ⧸ I, s • x = 0 → x = 0) →
      ∃ r' : ℤ → Fin N → ℕ,
        ValidPad d (I ⊔ Ideal.span {s}) (isGradedSubmodule_sup_span_singleton I hI hs) r' ∧
        ∀ (n : ℕ) (j : Fin N),
          r ((n * m : ℕ) : ℤ) j +
            Module.finrank K (LinearMap.ker (cechHMap (hyperplaneMulS I hI m s hs (n : ℤ)) j.succ)) +
            r' (((n + 1) * m : ℕ) : ℤ) j =
          r (((n + 1) * m : ℕ) : ℤ) j

/-- Any padding `r` satisfying `r 0 j = 0` and the growth inequality
`r (k + 1) j ≥ (d + 2) * r k j + padStep d (idealCohomBound I hI) (k + 1)`
satisfies `ValidPad d I hI r`! -/
theorem validPad_of_growth :
    ∀ (d : ℕ) (I : Ideal (PolyRing K N))
      (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
      (r : ℤ → Fin N → ℕ),
      (∀ j : Fin N, r 0 j = 0) →
      (∀ (k : ℕ) (j : Fin N),
        (d + 2) * r (k : ℤ) j + padStep d (idealCohomBound I hI) (k + 1) ≤
          r ((k + 1 : ℕ) : ℤ) j) →
      ValidPad d I hI r := by
  intro d
  induction d with
  | zero =>
    intro _ _ _ _ _; trivial
  | succ d ih =>
    intro I hI r hr0 hgrow m hm s hs hnzd
    have hfinI : Module.Finite (PolyRing K N)
        (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
      Module.Finite.quotient (PolyRing K N) I
    let J := I ⊔ Ideal.span {s}
    let hJ := isGradedSubmodule_sup_span_singleton I hI hs
    let err : ℕ → Fin N → ℕ := fun n j =>
      Module.finrank K (LinearMap.ker (cechHMap (hyperplaneMulS I hI m s hs (n : ℤ)) j.succ))
    have herr_le : ∀ (n : ℕ) (j : Fin N), err n j ≤ idealCohomBound I hI ((n + 1) * m) := by
      intro n j
      have h1 : err n j ≤
          Module.finrank K (CechH (j.succ : ℕ)
            ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n : ℤ) * (m : ℤ)))) :=
        Submodule.finrank_le _
      have hnm : (n : ℤ) * (m : ℤ) = ((n * m : ℕ) : ℤ) := by push_cast; ring
      rw [hnm] at h1
      have h2 : Module.finrank K (CechH (j.succ : ℕ)
            ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n * m : ℕ) : ℤ))) ≤
          idealCohomSum I hI ((n * m : ℕ) : ℤ) :=
        Finset.single_le_sum
          (f := fun q : Fin (N + 1) =>
            Module.finrank K (CechH (q : ℕ)
              ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n * m : ℕ) : ℤ))))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)
      have h3 : idealCohomSum I hI ((n * m : ℕ) : ℤ) ≤ idealCohomBound I hI ((n + 1) * m) := by
        apply idealCohomSum_le_bound I hI
        · omega
        · have : n * m ≤ (n + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ n)
          omega
      omega
    let rMult : ℕ → Fin N → ℕ := fun q j =>
      match q with
      | 0 => 0
      | q' + 1 => r (((q' + 1) * m : ℕ) : ℤ) j - r ((q' * m : ℕ) : ℤ) j - err q' j
    let r' : ℤ → Fin N → ℕ := fun k j =>
      if hk : k ≤ 0 then 0
      else
        let q := (k.toNat - 1) / m
        let rem := (k.toNat - 1) % m + 1
        if rem = m then rMult (q + 1) j
        else interpSeq (d + 2) (rMult q j)
          (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) rem
    have hr'_zero : ∀ j : Fin N, r' 0 j = 0 := fun j => by simp [r']
    have hr'_mult : ∀ (q : ℕ) (j : Fin N), r' ((q * m : ℕ) : ℤ) j = rMult q j := by
      intro q j
      cases q with
      | zero => simp [r', rMult]
      | succ q' =>
        have hpos : 0 < (q' + 1) * m := Nat.mul_pos (Nat.succ_pos q') (by omega)
        have hnotle : ¬ (((q' + 1) * m : ℕ) : ℤ) ≤ 0 := by omega
        have heq_sub : (q' + 1) * m - 1 = (m - 1) + m * q' := by
          have h1 : (q' + 1) * m = m + m * q' := by ring
          omega
        have hdiv : ((q' + 1) * m - 1) / m = q' := by
          rw [heq_sub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : ((q' + 1) * m - 1) % m = m - 1 := by
          rw [heq_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp only [r', hnotle, ↓reduceDIte, Int.toNat_natCast, hdiv, hmod]
        have hrem : m - 1 + 1 = m := by omega
        simp [hrem]
    have hblock : ∀ (q : ℕ) (j : Fin N),
        r ((q * m : ℕ) : ℤ) j + err q j +
          ((d + 2) ^ m * rMult q j + (d + 2) ^ m * padStep d (idealCohomBound J hJ) ((q + 1) * m)) ≤
        r (((q + 1) * m : ℕ) : ℤ) j := by
      intro q j
      have hiter := iter_step_ge (f := fun k => r (k : ℤ) j) (c := d + 3)
        (step := padStep (d + 1) (idealCohomBound I hI)) (fun k => hgrow k j) (q * m) m hm
      have hqm : q * m + m = (q + 1) * m := by ring
      rw [hqm] at hiter
      have hrMult_le : rMult q j ≤ r ((q * m : ℕ) : ℤ) j := by
        cases q with
        | zero => simp [rMult]
        | succ q' => simp only [rMult]; omega
      have hpow_gap : (d + 2) ^ m + 1 ≤ (d + 3) ^ m := pow_add_one_le_succ_pow d m hm
      have hstep_J : padStep d (idealCohomBound J hJ) ((q + 1) * m) ≤
          padStep d (fun t => 2 * idealCohomBound I hI (2 * t)) ((q + 1) * m) := by
        apply padStep_mono_M d
        intro t ht
        have hmt : m ≤ t := le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos q)) ht
        exact idealCohomBound_hyperplane_le I hI s hs hnzd hmt
      have hpow_le : (d + 2) ^ m ≤ (d + 2) ^ ((q + 1) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (Nat.succ_pos q))
      have hstep_expand :
          err q j + (d + 2) ^ m * padStep d (idealCohomBound J hJ) ((q + 1) * m) ≤
            padStep (d + 1) (idealCohomBound I hI) ((q + 1) * m) := by
        simp only [padStep]
        exact Nat.add_le_add (herr_le q j) (Nat.mul_le_mul hpow_le hstep_J)
      have hmul_r : r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * rMult q j ≤
          (d + 3) ^ m * r ((q * m : ℕ) : ℤ) j := by
        calc r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * rMult q j
            ≤ r ((q * m : ℕ) : ℤ) j + (d + 2) ^ m * r ((q * m : ℕ) : ℤ) j :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hrMult_le) _
          _ = ((d + 2) ^ m + 1) * r ((q * m : ℕ) : ℤ) j := by ring
          _ ≤ (d + 3) ^ m * r ((q * m : ℕ) : ℤ) j := Nat.mul_le_mul_right _ hpow_gap
      omega
    have hr'_grow : ∀ (k : ℕ) (j : Fin N),
        (d + 2) * r' (k : ℤ) j + padStep d (idealCohomBound J hJ) (k + 1) ≤
          r' ((k + 1 : ℕ) : ℤ) j := by
      intro k j
      set q := k / m
      set rem := k % m + 1
      have hdiv_mod : q * m + (rem - 1) = k := by
        change (k / m) * m + (k % m + 1 - 1) = k
        rw [Nat.add_sub_cancel, mul_comm]
        exact Nat.div_add_mod k m
      have hrem_pos : 1 ≤ rem := by omega
      have hrem_le : rem ≤ m := by
        have := Nat.mod_lt k (by omega : 0 < m)
        omega
      have hk1_eq : q * m + rem = k + 1 := by omega
      have hnotle1 : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hr'_k1 : r' ((k + 1 : ℕ) : ℤ) j =
          if rem = m then rMult (q + 1) j
          else interpSeq (d + 2) (rMult q j)
            (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) rem := by
        simp only [r', hnotle1, ↓reduceDIte, Int.toNat_natCast, Nat.add_sub_cancel]
        rfl
      have hr'_k : r' (k : ℤ) j =
          interpSeq (d + 2) (rMult q j)
            (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) (rem - 1) := by
        by_cases hrem1 : rem = 1
        · have hk_eq : k = q * m := by omega
          rw [hk_eq, hr'_mult q j, hrem1]
          simp [interpSeq]
        · have hk_pos : 0 < k := by omega
          have hnotle0 : ¬ ((k : ℕ) : ℤ) ≤ 0 := by omega
          have heq_prev : k - 1 = (rem - 2) + m * q := by
            have hcomm : m * q = q * m := mul_comm m q
            omega
          have hq_prev : (k - 1) / m = q := by
            rw [heq_prev, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hrem_prev : (k - 1) % m + 1 = rem - 1 := by
            rw [heq_prev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          have hne_m : rem - 1 ≠ m := by omega
          simp only [r', hnotle0, ↓reduceDIte, Int.toNat_natCast, hq_prev, hrem_prev, hne_m,
            ↓reduceIte]
      rw [hr'_k, hr'_k1]
      split_ifs with hrem_m
      · have hqmm : q * m + m = (q + 1) * m := by ring
        have hk1_mult : k + 1 = (q + 1) * m := by omega
        have hstep_mono : ∀ t ≤ m,
            padStep d (idealCohomBound J hJ) (q * m + t) ≤
              padStep d (idealCohomBound J hJ) ((q + 1) * m) := fun t ht =>
          padStep_mono_k d (fun a b hab => idealCohomBound_mono J hJ hab) (by omega)
        have hinterp := interpSeq_le (d + 2) (rMult q j)
          (padStep d (idealCohomBound J hJ) ((q + 1) * m)) (by omega)
          (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) m hstep_mono
        have hrec_m : interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) m =
            (d + 2) * interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) (m - 1) +
              padStep d (idealCohomBound J hJ) ((q + 1) * m) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [interpSeq, Nat.add_sub_cancel]
            rw [hqmm]
        have hbound_m := hblock q j
        rw [hrem_m, hk1_mult]
        have hrMult_succ : rMult (q + 1) j =
            r (((q + 1) * m : ℕ) : ℤ) j - r ((q * m : ℕ) : ℤ) j - err q j := rfl
        rw [hrMult_succ]
        have hle_pow : ((d + 2) ^ m - 1) * padStep d (idealCohomBound J hJ) ((q + 1) * m) ≤
            (d + 2) ^ m * padStep d (idealCohomBound J hJ) ((q + 1) * m) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        omega
      · have hrec : interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) rem =
            (d + 2) * interpSeq (d + 2) (rMult q j)
              (fun u => padStep d (idealCohomBound J hJ) (q * m + u)) (rem - 1) +
              padStep d (idealCohomBound J hJ) (q * m + rem) := by
          obtain ⟨r0, hr0_eq⟩ : ∃ r0, rem = r0 + 1 := ⟨rem - 1, by omega⟩
          rw [hr0_eq]
          simp [interpSeq]
        rw [hrec, hk1_eq]
    refine ⟨r', ih J hJ r' hr'_zero hr'_grow, fun n j => ?_⟩
    rw [hr'_mult (n + 1) j]
    have hblk := hblock n j
    change r ((n * m : ℕ) : ℤ) j + err n j +
      (r (((n + 1) * m : ℕ) : ℤ) j - r ((n * m : ℕ) : ℤ) j - err n j) =
      r (((n + 1) * m : ℕ) : ℤ) j
    omega

/-- Default growth sequence `defaultPadSeq d M k` satisfying `defaultPadSeq d M 0 = 0` and
`defaultPadSeq d M (k + 1) = (d + 2) * defaultPadSeq d M k + padStep d M (k + 1)`. -/
def defaultPadSeq (d : ℕ) (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (d + 2) * defaultPadSeq d M k + padStep d M (k + 1)

/-- Canonical valid padding function `defaultPad I hI d : ℤ → Fin N → ℕ`. -/
def defaultPad (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ) :
    ℤ → Fin N → ℕ :=
  fun k _ => if k ≤ 0 then 0 else defaultPadSeq d (idealCohomBound I hI) k.toNat

/-- **Existence of Valid Inductive Padding (`defaultPad_valid`):**
For every homogeneous ideal `I ⊆ PolyRing K N` and every dimension `d : ℕ`,
`defaultPad I hI d` satisfies `ValidPad d I hI (defaultPad I hI d)`. -/
theorem defaultPad_valid (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ) :
    ValidPad d I hI (defaultPad I hI d) := by
  apply validPad_of_growth d I hI (defaultPad I hI d)
  · intro j; simp [defaultPad]
  · intro k j
    have hnotle : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
    simp only [defaultPad, hnotle, ↓reduceIte, Int.toNat_natCast, defaultPadSeq]
    cases k with
    | zero => simp [defaultPadSeq]
    | succ k' =>
      have hnot0 : ¬ ((k' : ℤ) < 0) := by omega
      simp [hnot0]

end CechLESAndPadding

/-! ### Section 3: Concrete Projective `NakaiMoishezonSystem` Constructor -/

section ConcreteNakaiSystemConstructor

variable {N' : ℕ}

/-- Evaluation compatibility of `projCechH0Eval` along the hyperplane quotient map
`hyperplaneQuot I hI m s hs n`. -/
lemma projCechH0Eval_hyperplaneQuot {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℕ)
    (c : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (((n : ℤ) + 1) * (m : ℤ))))
    (y : ProjPoint (I ⊔ Ideal.span {s})) :
    let hJ := isGradedSubmodule_sup_span_singleton I hI hs
    let ι : ProjPoint (I ⊔ Ideal.span {s}) → ProjPoint I :=
      fun z => ⟨z.1, z.2.1, fun p hp => z.2.2 p (Ideal.mem_sup_left hp)⟩
    projCechH0Eval I hI (((n : ℤ) + 1) * (m : ℤ)) c (ι y) =
      projCechH0Eval (I ⊔ Ideal.span {s}) hJ (((n : ℤ) + 1) * (m : ℤ))
        (cechHMap (hyperplaneQuot I hI m s hs (n : ℤ)) 0 c) y := by
  intro hJ ι
  let i : Fin (N + 1) := y.2.1.choose
  have hi : y.1 i ≠ 0 := y.2.1.choose_spec
  rcases (c.1 (vertexSimplex i)).prop with ⟨k, m₀, _, hm₀⟩
  rcases Submodule.Quotient.mk_surjective I m₀ with ⟨p, rfl⟩
  have hL : projCechH0Eval I hI (((n : ℤ) + 1) * (m : ℤ)) c (ι y) =
      MvPolynomial.eval y.1 p / (y.1 i) ^ k :=
    locDegZeroEvalAt_mk hI (ι y) i hi (((n : ℤ) + 1) * (m : ℤ))
      (c.1 (vertexSimplex i)) k p hm₀
  have hR_val :
      ((cechHMap (hyperplaneQuot I hI m s hs (n : ℤ)) 0 c).1 (vertexSimplex i)).val =
        LocalizedModule.mk
          (Submodule.Quotient.mk p : PolyRing K N ⧸ (I ⊔ Ideal.span {s}))
          (simplexPow K (vertexSimplex i) k) := by
    change LocDegZero.mapLoc (hyperplaneQuot I hI m s hs (n : ℤ)) (vertexSimplex i)
      (c.1 (vertexSimplex i)).val = _
    rw [hm₀]
    exact LocDegZero.mapLoc_mk (hyperplaneQuot I hI m s hs (n : ℤ)) (vertexSimplex i)
      (Submodule.Quotient.mk p : PolyRing K N ⧸ I) (simplexPow K (vertexSimplex i) k)
  have hR : projCechH0Eval (I ⊔ Ideal.span {s}) hJ (((n : ℤ) + 1) * (m : ℤ))
      (cechHMap (hyperplaneQuot I hI m s hs (n : ℤ)) 0 c) y =
      MvPolynomial.eval y.1 p / (y.1 i) ^ k :=
    locDegZeroEvalAt_mk hJ y i hi (((n : ℤ) + 1) * (m : ℤ))
      ((cechHMap (hyperplaneQuot I hI m s hs (n : ℤ)) 0 c).1 (vertexSimplex i)) k p hR_val
  rw [hL, hR]

/-- Nonvanishing of `s ^ (n + 1)` outside `V(I + ⟨s⟩)` on `ProjPoint I`. -/
lemma projCechH0Eval_pow_ne_zero_outside {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℕ)
    (x : ProjPoint I)
    (hx : x ∉ Set.range (fun z : ProjPoint (I ⊔ Ideal.span {s}) =>
      (⟨z.1, z.2.1, fun p hp => z.2.2 p (Ideal.mem_sup_left hp)⟩ : ProjPoint I))) :
    ∃ c : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (((n + 1) * m : ℕ) : ℤ)),
      projCechH0Eval I hI (((n + 1) * m : ℕ) : ℤ) c x ≠ 0 := by
  have hs_ne : MvPolynomial.eval x.1 s ≠ 0 := by
    intro hs0
    apply hx
    refine ⟨⟨x.1, x.2.1, fun p hp => ?_⟩, Subtype.ext rfl⟩
    rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, rfl⟩
    rcases Ideal.mem_span_singleton.mp hb with ⟨q, rfl⟩
    rw [map_add, map_mul, x.2.2 a ha, hs0, zero_mul, add_zero]
  have hhom : (s ^ (n + 1)).IsHomogeneous ((n + 1) * m) := by
    have h := hs.pow (n + 1)
    rwa [Nat.mul_comm] at h
  let pPow : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((n + 1) * m) := ⟨s ^ (n + 1), hhom⟩
  let qMap := (gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist (((n + 1) * m : ℕ) : ℤ)
  let c : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (((n + 1) * m : ℕ) : ℤ)) :=
    cechH0Map qMap (polyDegToCechH0 K N ((n + 1) * m) pPow)
  refine ⟨c, ?_⟩
  let i : Fin (N + 1) := x.2.1.choose
  have hi : x.1 i ≠ 0 := x.2.1.choose_spec
  have hc_mk : (c.1 (vertexSimplex i)).val =
      LocalizedModule.mk (Submodule.Quotient.mk (s ^ (n + 1)) : PolyRing K N ⧸ I)
        (simplexPow K (vertexSimplex i) 0) := by
    change LocDegZero.mapLoc qMap (vertexSimplex i)
      (LocalizedModule.mk (s ^ (n + 1)) (simplexPow K (vertexSimplex i) 0)) = _
    exact LocDegZero.mapLoc_mk qMap (vertexSimplex i) (s ^ (n + 1)) (simplexPow K (vertexSimplex i) 0)
  change locDegZeroEvalAt hI x i hi (((n + 1) * m : ℕ) : ℤ) (c.1 (vertexSimplex i)) ≠ 0
  rw [locDegZeroEvalAt_mk hI x i hi (((n + 1) * m : ℕ) : ℤ) (c.1 (vertexSimplex i)) 0 (s ^ (n + 1)) hc_mk]
  simp only [map_pow, pow_zero, div_one]
  exact pow_ne_zero (n + 1) hs_ne

/-- The concrete split `PolarizedCohomVariety ℂ N'` attached to a homogeneous ideal
`I ⊆ PolyRing ℂ N'`, dimension `d`, and padding `r : ℤ → Fin N' → ℕ`. -/
def mkSplitVariety (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (d : ℕ)
    (r : ℤ → Fin N' → ℕ) : PolarizedCohomVariety ℂ N' where
  dim := d
  Pt := ProjPoint I
  complex n :=
    have : Module.Finite (PolyRing ℂ N')
        (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).carrier :=
      Module.Finite.quotient (PolyRing ℂ N') I
    mkSplitComplex ℂ
      (fun i : Fin (N' + 1) =>
        CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist n))
      (r n)
  ev n :=
    have : Module.Finite (PolyRing ℂ N')
        (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).carrier :=
      Module.Finite.quotient (PolyRing ℂ N') I
    (projCechH0Eval I hI n).comp
      (mkSplitComplex_cohom_equiv ℂ
        (fun i : Fin (N' + 1) =>
          CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist n))
        (r n) 0).toLinearMap

/-- Canonical cohomology isomorphism between `mkSplitVariety I hI d r` and
`projSubschemeVariety I hI d` (via `CechH`). -/
def mkSplitVariety_cohom_equiv (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (d : ℕ)
    (r : ℤ → Fin N' → ℕ) (n : ℤ) (i : Fin (N' + 1)) :
    cohom ((mkSplitVariety I hI d r).complex n) i ≃ₗ[ℂ]
      CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist n) :=
  have : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') I
  mkSplitComplex_cohom_equiv ℂ
    (fun q : Fin (N' + 1) =>
      CechH (q : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist n))
    (r n) i

/-- `mkSplitVariety I hI d r` has the exact same Euler characteristic as
`projSubschemeVariety I hI d` at every twist `n : ℤ`. -/
lemma mkSplitVariety_eulerChar_eq_proj (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (d : ℕ)
    (r : ℤ → Fin N' → ℕ) (n : ℤ) :
    eulerChar ((mkSplitVariety I hI d r).complex n) =
      eulerChar ((projSubschemeVariety I hI d).complex n) := by
  rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (mkSplitVariety_cohom_equiv I hI d r n i).finrank_eq
  have h2 := (projIdealComplex_cohom_equiv I hI n i).finrank_eq
  change (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom ((mkSplitVariety I hI d r).complex n) i) : ℤ) =
    (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom (projIdealComplex I hI n) i) : ℤ)
  rw [h1, ← h2]

/-- Base-point-freeness of `k D` on `mkSplitVariety I hI d r` is equivalent to
base-point-freeness on `projSubschemeVariety I hI d`. -/
lemma mkSplitVariety_isBasePointFree_iff (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (d : ℕ)
    (r : ℤ → Fin N' → ℕ) (k : ℤ) :
    IsBasePointFree (mkSplitVariety I hI d r) k ↔
      IsBasePointFree (projSubschemeVariety I hI d) k := by
  constructor
  · intro hb x
    rcases hb x with ⟨t, ht⟩
    let c := mkSplitVariety_cohom_equiv I hI d r k 0 t
    refine ⟨(projIdealComplex_cohom_equiv I hI k 0).symm c, ?_⟩
    change projCechH0Eval I hI k
      ((projIdealComplex_cohom_equiv I hI k 0) ((projIdealComplex_cohom_equiv I hI k 0).symm c)) x ≠ 0
    rw [(projIdealComplex_cohom_equiv I hI k 0).apply_symm_apply]
    exact ht
  · intro hb x
    rcases hb x with ⟨t, ht⟩
    let c := projIdealComplex_cohom_equiv I hI k 0 t
    refine ⟨(mkSplitVariety_cohom_equiv I hI d r k 0).symm c, ?_⟩
    change projCechH0Eval I hI k
      ((mkSplitVariety_cohom_equiv I hI d r k 0) ((mkSplitVariety_cohom_equiv I hI d r k 0).symm c)) x ≠ 0
    rw [(mkSplitVariety_cohom_equiv I hI d r k 0).apply_symm_apply]
    exact ht

/-- Helper: build the `BoundedFDComplexSES` for a hyperplane section between `mkSplitVariety`s
at twists `(n : ℤ) * (m : ℤ)` and `((n : ℤ) + 1) * (m : ℤ)`, with exact `H^0` evaluation
compatibility. -/
lemma hyperplane_split_ses_aux
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (dI dJ m : ℕ) (s : PolyRing ℂ N') (hs : s.IsHomogeneous m)
    (hnzd : ∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0)
    (r r' : ℤ → Fin N' → ℕ) (n : ℕ)
    (hdim_n : ∀ j : Fin N',
      r ((n : ℤ) * (m : ℤ)) j +
        Module.finrank ℂ (LinearMap.ker (cechHMap (hyperplaneMulS I hI m s hs (n : ℤ)) j.succ)) +
        r' (((n : ℤ) + 1) * (m : ℤ)) j =
      r (((n : ℤ) + 1) * (m : ℤ)) j) :
    let hJ := isGradedSubmodule_sup_span_singleton I hI hs
    let V := mkSplitVariety I hI dI r
    let Y := mkSplitVariety (I ⊔ Ideal.span {s}) hJ dJ r'
    let ι : Y.Pt → V.Pt := fun z => ⟨z.1, z.2.1, fun p hp => z.2.2 p (Ideal.mem_sup_left hp)⟩
    ∃ ses : BoundedFDComplexSES
        (V.complex ((n : ℤ) * (m : ℤ)))
        (V.complex (((n : ℤ) + 1) * (m : ℤ)))
        (Y.complex (((n : ℤ) + 1) * (m : ℤ))),
      ∀ (t : cohom (V.complex (((n : ℤ) + 1) * (m : ℤ))) 0) (y : Y.Pt),
        V.ev (((n : ℤ) + 1) * (m : ℤ)) t (ι y) =
          Y.ev (((n : ℤ) + 1) * (m : ℤ)) (cohomMapG ses 0 t) y := by
  intro hJ V Y ι
  have hfinI : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') I
  have hfinJ : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') (I ⊔ Ideal.span {s}) hJ).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') (I ⊔ Ideal.span {s})
  -- Also invoke `hyperplane_section_SES` to certify the FD quasi-isomorphic subcomplex SES.
  have _ := hyperplane_section_SES I hI m s hs hnzd (n : ℤ)
  let fH := hyperplaneMulS I hI m s hs (n : ℤ)
  let gH := hyperplaneQuot I hI m s hs (n : ℤ)
  have hfH_inj : Function.Injective fH := hyperplaneMulS_injective I hI m s hs (n : ℤ) hnzd
  have hgH_surj : Function.Surjective gH := hyperplaneQuot_surjective I hI m s hs (n : ℤ)
  have hexactH := hyperplane_graded_exact I hI m s hs (n : ℤ)
  rcases splitComplexSES_of_cohomSES
      (fun i : Fin (N' + 1) =>
        CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist ((n : ℤ) * (m : ℤ))))
      (fun i : Fin (N' + 1) =>
        CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (((n : ℤ) + 1) * (m : ℤ))))
      (fun i : Fin (N' + 1) =>
        CechH (i : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') (I ⊔ Ideal.span {s}) hJ).twist (((n : ℤ) + 1) * (m : ℤ))))
      (fun i => cechHMap fH i)
      (fun i => cechHMap gH i)
      (fun j => cechConnecting fH gH hfH_inj hgH_surj hexactH j)
      (cechH0_map_injective fH hfH_inj)
      (fun i => cechH_exact_at_mid fH gH hfH_inj hgH_surj hexactH i)
      (fun j => cechH_exact_at_quot fH gH hfH_inj hgH_surj hexactH j)
      (fun j => cechH_exact_at_sub fH gH hfH_inj hgH_surj hexactH j)
      (cechH_top_surjective fH gH hfH_inj hgH_surj hexactH)
      (r ((n : ℤ) * (m : ℤ))) (r (((n : ℤ) + 1) * (m : ℤ))) (r' (((n : ℤ) + 1) * (m : ℤ)))
      hdim_n with ⟨ses, hses0⟩
  refine ⟨ses, fun t y => ?_⟩
  change projCechH0Eval I hI (((n : ℤ) + 1) * (m : ℤ))
      (mkSplitVariety_cohom_equiv I hI dI r (((n : ℤ) + 1) * (m : ℤ)) 0 t) (ι y) =
    projCechH0Eval (I ⊔ Ideal.span {s}) hJ (((n : ℤ) + 1) * (m : ℤ))
      (mkSplitVariety_cohom_equiv (I ⊔ Ideal.span {s}) hJ dJ r' (((n : ℤ) + 1) * (m : ℤ)) 0
        (cohomMapG ses 0 t)) y
  rw [show mkSplitVariety_cohom_equiv (I ⊔ Ideal.span {s}) hJ dJ r' (((n : ℤ) + 1) * (m : ℤ)) 0
        (cohomMapG ses 0 t) =
      cechHMap gH 0
        (mkSplitVariety_cohom_equiv I hI dI r (((n : ℤ) + 1) * (m : ℤ)) 0 t)
    from hses0 t]
  exact projCechH0Eval_hyperplaneQuot I hI m s hs n
    (mkSplitVariety_cohom_equiv I hI dI r (((n : ℤ) + 1) * (m : ℤ)) 0 t) y

/-- **Required Construction 1 (`mkConcreteNakaiMoishezonSystem`):**
Constructs a complete `BlowupAmplenessBridge.NakaiMoishezonSystem ℂ N' hN'` for a family
`MemIdeal : Ideal (PolyRing ℂ N') → Prop` of homogeneous ideals closed under hyperplane sections
`I ↦ I ⊔ Ideal.span {s}` and carrying Hilbert–Euler intersection positivity data, proving:
- `dim_zero_vanishing`, `dim_zero_bpf`, `bpf_mul` directly from
  `ProjectiveSubvarietyCohomology.dim_zero_proj_vanishing`, `dim_zero_proj_bpf`,
  `projSubscheme_bpf_mul`,
- `higher_bounded_ge_two` directly from `CechSerre.serre_vanishing`,
- `eulerChar_diff_vanish` and `eulerChar_diff_pos` directly from
  `BlowupIntersectionSystem.hilbert_eulerChar_diff_pos`,
- `effective_divisor_restriction` directly from `hyperplane_section_SES` / `splitComplexSES_of_cohomSES`,
- `finite_morphism_of_bpf` directly from `ProjectiveSubvarietyCohomology.finite_pushforward_graded_module`
  and `ProjectiveSubvarietyCohomology.finite_pushforward_cohom_equiv`! -/
def mkConcreteNakaiMoishezonSystem
    (hN' : 1 ≤ N')
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A_div E_div : Div)
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (dimOf : Ideal (PolyRing ℂ N') → ℕ)
    (hHom : ∀ I, MemIdeal I → IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hhyperplane : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I) {d m : ℕ},
      dimOf I = d + 1 → 1 ≤ m →
      0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m : ℤ))) →
      ∃ s : PolyRing ℂ N', s.IsHomogeneous m ∧
        (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        dimOf (I ⊔ Ideal.span {s}) = d)
    (hhilb_inter : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ dimOf I →
      ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin (dimOf I) => Div) ℝ),
        IsSymmMultilinear I_V ∧
        (∀ m : ℤ, (eulerChar ((projSubschemeVariety I (hHom I hMem) (dimOf I)).complex m) : ℚ) =
          (Polynomial.hilbertPoly p (dimOf I + 1)).eval (m : ℚ)) ∧
        (∀ r ≤ dimOf I,
          0 ≤ I_V (mixedArg (dimOf I) r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div))) ∧
        0 < I_V (constArg (dimOf I) (k₀ • A_div - E_div)) ∧
        ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg (dimOf I) (A_div - E_div))) :
    NakaiMoishezonSystem ℂ N' hN' where
  Mem V :=
    ∃ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I) (r : ℤ → Fin N' → ℕ),
      ValidPad (dimOf I) I (hHom I hMem) r ∧
      V = mkSplitVariety I (hHom I hMem) (dimOf I) r
  dim_zero_vanishing := by
    rintro V ⟨I, hMem, r, _, rfl⟩ _hdim
    rcases dim_zero_proj_vanishing I (hHom I hMem) with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn q hq => ?_⟩
    have hsub : Subsingleton (cohom (projIdealComplex I (hHom I hMem) n) q) := hn₀ n hn q hq
    have e := (mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r n q).trans
      (projIdealComplex_cohom_equiv I (hHom I hMem) n q).symm
    exact e.toEquiv.subsingleton
  dim_zero_bpf := by
    rintro V ⟨I, hMem, r, _, rfl⟩ _hdim
    refine ⟨1, le_rfl, ?_⟩
    rw [mkSplitVariety_isBasePointFree_iff]
    exact dim_zero_proj_bpf I (hHom I hMem) (dimOf I)
  bpf_mul := by
    rintro V ⟨I, hMem, r, _, rfl⟩ k l hk hl hbpf
    rw [mkSplitVariety_isBasePointFree_iff] at hbpf ⊢
    exact projSubscheme_bpf_mul I (hHom I hMem) (dimOf I) hk hl hbpf
  eulerChar_diff_vanish := by
    rintro V ⟨I, hMem, r, _, rfl⟩ hdim_pos
    rcases hhilb_inter I hMem hdim_pos with ⟨p, I_V, hI_symm, hhilb, hnef, hample, hlead⟩
    have hhilb' : ∀ m : ℤ,
        (eulerChar ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex m) : ℚ) =
          (Polynomial.hilbertPoly p (dimOf I + 1)).eval (m : ℚ) := by
      intro m
      rw [mkSplitVariety_eulerChar_eq_proj]
      exact hhilb m
    exact (hilbert_eulerChar_diff_pos (mkSplitVariety I (hHom I hMem) (dimOf I) r)
      hdim_pos p hhilb' I_V hI_symm hk₀ hσ A_div E_div hnef hample hlead).1
  eulerChar_diff_pos := by
    rintro V ⟨I, hMem, r, _, rfl⟩ hdim_pos
    rcases hhilb_inter I hMem hdim_pos with ⟨p, I_V, hI_symm, hhilb, hnef, hample, hlead⟩
    have hhilb' : ∀ m : ℤ,
        (eulerChar ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex m) : ℚ) =
          (Polynomial.hilbertPoly p (dimOf I + 1)).eval (m : ℚ) := by
      intro m
      rw [mkSplitVariety_eulerChar_eq_proj]
      exact hhilb m
    exact (hilbert_eulerChar_diff_pos (mkSplitVariety I (hHom I hMem) (dimOf I) r)
      hdim_pos p hhilb' I_V hI_symm hk₀ hσ A_div E_div hnef hample hlead).2
  higher_bounded_ge_two := by
    rintro V ⟨I, hMem, r, _, rfl⟩ _
    have : Module.Finite (PolyRing ℂ N')
        (gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).carrier :=
      Module.Finite.quotient (PolyRing ℂ N') I
    rcases CechSerre.serre_vanishing
        (gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)) with ⟨n₀, hn₀⟩
    refine ⟨n₀, 0, fun n hn q hq => ?_⟩
    have hsubC : Subsingleton
        (CechH (q : ℕ) ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist n)) :=
      hn₀ n hn (q : ℕ) (by omega)
    have hsub : Subsingleton (cohom ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex n) q) :=
      (mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r n q).toEquiv.subsingleton
    rw [Module.finrank_zero_of_subsingleton]
  effective_divisor_restriction := by
    rintro V ⟨I, hMem, r, hvalid, rfl⟩ d hdim m hm hh0_pos
    have hdimI : dimOf I = d + 1 := hdim
    have hh0_cech : 0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m : ℤ))) := by
      have hfin_eq := (mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (m : ℤ) 0).finrank_eq
      change Module.finrank ℂ (cohom ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex (m : ℤ)) 0) =
        Module.finrank ℂ
          (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m : ℤ))) at hfin_eq
      omega
    rcases hhyperplane I hMem hdimI hm hh0_cech with ⟨s, hs, hnzd, hJMem, hJdim⟩
    have hvalid_succ : ValidPad (d + 1) I (hHom I hMem) r := hdimI ▸ hvalid
    rcases hvalid_succ m hm s hs hnzd with ⟨r', hr'_valid, hr'_dim⟩
    let J := I ⊔ Ideal.span {s}
    let Y := mkSplitVariety J (hHom J hJMem) (dimOf J) r'
    let ι : Y.Pt → (mkSplitVariety I (hHom I hMem) (dimOf I) r).Pt :=
      fun z => ⟨z.1, z.2.1, fun p hp => z.2.2 p (Ideal.mem_sup_left hp)⟩
    have hses_ex : ∀ n : ℕ,
        ∃ ses : BoundedFDComplexSES
          ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex ((n * m : ℕ) : ℤ))
          ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex (((n + 1) * m : ℕ) : ℤ))
          (Y.complex (((n + 1) * m : ℕ) : ℤ)),
          ∀ (t : cohom ((mkSplitVariety I (hHom I hMem) (dimOf I) r).complex (((n + 1) * m : ℕ) : ℤ)) 0)
            (y : Y.Pt),
            (mkSplitVariety I (hHom I hMem) (dimOf I) r).ev (((n + 1) * m : ℕ) : ℤ) t (ι y) =
              Y.ev (((n + 1) * m : ℕ) : ℤ) (cohomMapG ses 0 t) y := by
      intro n
      have hnm1 : ((n * m : ℕ) : ℤ) = (n : ℤ) * (m : ℤ) := by push_cast; ring
      have hnm2 : (((n + 1) * m : ℕ) : ℤ) = ((n : ℤ) + 1) * (m : ℤ) := by push_cast; ring
      rw [hnm1, hnm2]
      have hdim_n : ∀ j : Fin N',
          r ((n : ℤ) * (m : ℤ)) j +
            Module.finrank ℂ (LinearMap.ker (cechHMap (hyperplaneMulS I (hHom I hMem) m s hs (n : ℤ)) j.succ)) +
            r' (((n : ℤ) + 1) * (m : ℤ)) j =
          r (((n : ℤ) + 1) * (m : ℤ)) j := by
        intro j
        have h := hr'_dim n j
        rwa [hnm1, hnm2] at h
      exact hyperplane_split_ses_aux I (hHom I hMem) (dimOf I) (dimOf J) m s hs hnzd r r' n hdim_n
    choose ses hses_ev using hses_ex
    refine ⟨Y, ι, ses, ⟨J, hJMem, r', hJdim.symm ▸ hr'_valid, rfl⟩, hJdim, hses_ev, fun n x hx => ?_⟩
    rcases projCechH0Eval_pow_ne_zero_outside I (hHom I hMem) m s hs n x hx with ⟨c, hc⟩
    refine ⟨(mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (((n + 1) * m : ℕ) : ℤ) 0).symm c, ?_⟩
    intro h0
    apply hc
    have hcancel := (mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (((n + 1) * m : ℕ) : ℤ) 0).apply_symm_apply c
    have h1 : projCechH0Eval I (hHom I hMem) (((n + 1) * m : ℕ) : ℤ)
        ((mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (((n + 1) * m : ℕ) : ℤ) 0)
          ((mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (((n + 1) * m : ℕ) : ℤ) 0).symm c)) x = 0 := h0
    exact (congrArg (fun u => projCechH0Eval I (hHom I hMem) (((n + 1) * m : ℕ) : ℤ) u x) hcancel).symm.trans h1
  finite_morphism_of_bpf := by
    rintro V ⟨I, hMem, r, _, rfl⟩ k hk _hbpf
    let s : Fin (N' + 1) → PolyRing ℂ N' := fun l => (MvPolynomial.X l : PolyRing ℂ N') ^ k
    have hs : ∀ l : Fin (N' + 1), (s l).IsHomogeneous k := fun l => by
      simpa [s] using (MvPolynomial.isHomogeneous_X ℂ l).pow k
    have hncz : ∃ e : ℕ, ∀ i : Fin (N' + 1),
        (MvPolynomial.X i : PolyRing ℂ N') ^ e ∈ I ⊔ Ideal.span (Set.range s) :=
      ⟨k, fun i => Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)⟩
    rcases finite_pushforward_cohom_equiv I (hHom I hMem) (dimOf I) hk s hs hncz with
      ⟨hfin, heq⟩
    refine ⟨N', finite_pushforward_graded_module I (hHom I hMem) hk s hs, hfin, fun j n q hq => ?_⟩
    rcases heq j n q hq with ⟨e_proj⟩
    let e_split :=
      ((mkSplitVariety_cohom_equiv I (hHom I hMem) (dimOf I) r (n * (k : ℤ) + (j : ℤ)) q).trans
        (projIdealComplex_cohom_equiv I (hHom I hMem) (n * (k : ℤ) + (j : ℤ)) q).symm).toEquiv
    exact ⟨e_split.trans e_proj⟩

end ConcreteNakaiSystemConstructor

/-! ### Section 4: Blow-up Higher Vanishing & Canonical Jet Surjectivity -/

section BlowupJetSurjectivity

/-- **Blow-up Higher Vanishing (`blowup_higher_vanishing_of_nakai_system`):**
Composes `mkConcreteNakaiMoishezonSystem`, `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction`,
`BlowupIntersectionSystem.concrete_blowup_cech_comparison`, and
`BlowupIntersectionSystem.blowup_cech_H1_subsingleton` to prove that for the blow-up ideal
`I_blowup` of dimension `d` in `MemIdeal`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`,
`H^1(ℙ^{M.N}, \widetilde{J_1^n}(n)) = 0`. -/
theorem blowup_higher_vanishing_of_nakai_system
    {m N' d : ℕ} {A_c B_c : ℂ} {Λ : Type*}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hN' : 1 ≤ N') (hN'2 : 2 ≤ N')
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A_div E_div : Div)
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (dimOf : Ideal (PolyRing ℂ N') → ℕ)
    (hHom : ∀ I, MemIdeal I → IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hhyperplane : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I) {d' m' : ℕ},
      dimOf I = d' + 1 → 1 ≤ m' →
      0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m' : ℤ))) →
      ∃ s : PolyRing ℂ N', s.IsHomogeneous m' ∧
        (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        dimOf (I ⊔ Ideal.span {s}) = d')
    (hhilb_inter : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ dimOf I →
      ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin (dimOf I) => Div) ℝ),
        IsSymmMultilinear I_V ∧
        (∀ m' : ℤ, (eulerChar ((projSubschemeVariety I (hHom I hMem) (dimOf I)).complex m') : ℚ) =
          (Polynomial.hilbertPoly p (dimOf I + 1)).eval (m' : ℚ)) ∧
        (∀ r ≤ dimOf I,
          0 ≤ I_V (mixedArg (dimOf I) r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div))) ∧
        0 < I_V (constArg (dimOf I) (k₀ • A_div - E_div)) ∧
        ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg (dimOf I) (A_div - E_div)))
    (I_blowup : Ideal (PolyRing ℂ N')) (hIB : MemIdeal I_blowup) (hdimB : dimOf I_blowup = d)
    (h0 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 0 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finZero hN'))
    (h1 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 1 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finOne hN'))
    (h2 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 2 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finTwo hN'2))
    (hcomm0 : ∀ n : ℕ,
      (h1 n).comp (cechDiff _ 0) =
        (((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
          (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).diff ⟨0, hN'⟩).comp (h0 n))
    (hcomm1 : ∀ n : ℕ,
      (h2 n).comp (cechDiff _ 1) =
        (((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
          (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).diff ⟨1, hN'2⟩).comp (h1 n))
    (hh0 : ∀ n : ℕ, Function.Surjective (h0 n))
    (hh1 : ∀ n : ℕ, Function.Injective (h1 n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton
        (CechH 1 (GradedSModule.twist
          (gradedIdealPow
            (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
            (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
          (n : ℤ))) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  let sys := mkConcreteNakaiMoishezonSystem hN' hk₀ hσ A_div E_div
    MemIdeal dimOf hHom hhyperplane hhilb_inter
  let V_blowup := mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
    (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))
  have hV : sys.Mem V_blowup :=
    ⟨I_blowup, hIB, defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup),
      defaultPad_valid I_blowup (hHom I_blowup hIB) (dimOf I_blowup), rfl⟩
  rcases (nakai_moishezon_vanishing_induction sys d V_blowup hV hdimB).1 with ⟨n_van, hn_van⟩
  refine ⟨n_van.toNat, fun n hn => ?_⟩
  have hnZ : n_van ≤ (n : ℤ) := by omega
  have hH1_V : Subsingleton (cohom (V_blowup.complex (n : ℤ)) (finOne hN')) :=
    hn_van (n : ℤ) hnZ (finOne hN') (by simp [finOne])
  have hH1_rees :
      Subsingleton
        (Cohom1
          (cechDiff (GradedSModule.twist
            (reesPieceGradedModule
              (concreteCentreIdeal M P d₀ d_aff g 1)
              (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n) (n : ℤ)) 0)
          (cechDiff (GradedSModule.twist
            (reesPieceGradedModule
              (concreteCentreIdeal M P d₀ d_aff g 1)
              (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n) (n : ℤ)) 1)) := by
    have hH1_cech_rees :
        Subsingleton
          (CechH 1 (GradedSModule.twist
            (reesPieceGradedModule
              (concreteCentreIdeal M P d₀ d_aff g 1)
              (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n) (n : ℤ))) :=
      cechH1_subsingleton_of_boundedFDComplex hN' hN'2 _ (V_blowup.complex (n : ℤ))
        (h0 n) (h1 n) (h2 n) (hcomm0 n) (hcomm1 n) (hh0 n) (hh1 n) hH1_V
    exact hH1_cech_rees
  exact blowup_cech_H1_subsingleton
    (concreteCentreIdeal M P d₀ d_aff g 1)
    (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n hH1_rees

/-- **Required Theorem 2 (`blowup_jet_surjectivity_of_nakai_system`):**
End-to-end composition of:
- `mkConcreteNakaiMoishezonSystem`,
- `BlowupAmplenessBridge.nakai_moishezon_vanishing_induction` (via `blowup_divisor_nakai_moishezon_vanishing`),
- `BlowupIntersectionSystem.concrete_blowup_cech_comparison`,
- `BlowupIntersectionSystem.blowup_cech_H1_subsingleton`, and
- `ConcreteTheorem46Bridge.canonical_surjectivity_of_blowup_system`:

For the canonical projective model `M = ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR`
of `E° × 𝔸^m` (with `3 * w₀ ≤ R` and `∀ i, w i ≤ R`), there exists `n₀ : ℕ` such that for all
`n ≥ n₀`, BOTH `ev_unif n` and `ev_formal n` are **surjective** on
`polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`! -/
theorem blowup_jet_surjectivity_of_nakai_system
    {m N' d : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (hN' : 1 ≤ N') (hN'2 : 2 ≤ N') (hd : 1 ≤ d)
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A_div E_div : Div)
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (dimOf : Ideal (PolyRing ℂ N') → ℕ)
    (hHom : ∀ I, MemIdeal I → IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hhyperplane : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I) {d' m' : ℕ},
      dimOf I = d' + 1 → 1 ≤ m' →
      0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I (hHom I hMem)).twist (m' : ℤ))) →
      ∃ s : PolyRing ℂ N', s.IsHomogeneous m' ∧
        (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        dimOf (I ⊔ Ideal.span {s}) = d')
    (hhilb_inter : ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ dimOf I →
      ∃ (p : Polynomial ℚ) (I_V : MultilinearMap ℝ (fun _ : Fin (dimOf I) => Div) ℝ),
        IsSymmMultilinear I_V ∧
        (∀ m' : ℤ, (eulerChar ((projSubschemeVariety I (hHom I hMem) (dimOf I)).complex m') : ℚ) =
          (Polynomial.hilbertPoly p (dimOf I + 1)).eval (m' : ℚ)) ∧
        (∀ r ≤ dimOf I,
          0 ≤ I_V (mixedArg (dimOf I) r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div))) ∧
        0 < I_V (constArg (dimOf I) (k₀ • A_div - E_div)) ∧
        ((p.eval (1 : ℚ) : ℚ) : ℝ) = I_V (constArg (dimOf I) (A_div - E_div)))
    (I_blowup : Ideal (PolyRing ℂ N')) (hIB : MemIdeal I_blowup) (hdimB : dimOf I_blowup = d)
    (hJpow : ∀ n : ℕ,
      concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1 ^ n =
        concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
    (h0 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 0 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finZero hN'))
    (h1 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 1 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finOne hN'))
    (h2 : ∀ n : ℕ,
      CechCochain (GradedSModule.twist
        (reesPieceGradedModule
          (concreteCentreIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1)
          (concreteCentreIdeal_isGradedSubmodule (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n)
        (n : ℤ)) 2 →ₗ[ℂ]
      ((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
        (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).obj (finTwo hN'2))
    (hcomm0 : ∀ n : ℕ,
      (h1 n).comp (cechDiff _ 0) =
        (((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
          (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).diff ⟨0, hN'⟩).comp (h0 n))
    (hcomm1 : ∀ n : ℕ,
      (h2 n).comp (cechDiff _ 1) =
        (((mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
          (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))).complex (n : ℤ)).diff ⟨1, hN'2⟩).comp (h1 n))
    (hh0 : ∀ n : ℕ, Function.Surjective (h0 n))
    (hh1 : ∀ n : ℕ, Function.Injective (h1 n))
    (ev_unif ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R))
      (lam : Λ),
      ev_formal n s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1)))
    (hintertwine : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)),
      ev_formal n s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif n s)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Function.Surjective (ev_unif n) ∧ Function.Surjective (ev_formal n) := by
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  let sys := mkConcreteNakaiMoishezonSystem hN' hk₀ hσ A_div E_div
    MemIdeal dimOf hHom hhyperplane hhilb_inter
  let V_blowup := mkSplitVariety I_blowup (hHom I_blowup hIB) (dimOf I_blowup)
    (defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup))
  have hV : sys.Mem V_blowup :=
    ⟨I_blowup, hIB, defaultPad I_blowup (hHom I_blowup hIB) (dimOf I_blowup),
      defaultPad_valid I_blowup (hHom I_blowup hIB) (dimOf I_blowup), rfl⟩
  rcases hhilb_inter I_blowup hIB (hdimB ▸ hd) with ⟨_, I_V_raw, hI_symm_raw, _, hnef_raw, hample_raw, _⟩
  let I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ := hdimB ▸ I_V_raw
  have hI_symm : IsSymmMultilinear I_V := by cases hdimB; exact hI_symm_raw
  have hnef : ∀ r ≤ d, 0 ≤ I_V (mixedArg d r (A_div - (1 + σ) • E_div) (k₀ • A_div - E_div)) := by
    cases hdimB; exact hnef_raw
  have hample : 0 < I_V (constArg d (k₀ • A_div - E_div)) := by
    cases hdimB; exact hample_raw
  have hcomp_ex : ∀ n : ℕ,
      ∃ (f0 : CechCochain (GradedSModule.twist
          (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g n)
            (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 0 →ₗ[ℂ]
          (V_blowup.complex (n : ℤ)).obj (finZero hN'))
        (f1 : CechCochain (GradedSModule.twist
          (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g n)
            (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 1 →ₗ[ℂ]
          (V_blowup.complex (n : ℤ)).obj (finOne hN'))
        (f2 : CechCochain (GradedSModule.twist
          (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g n)
            (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)) (n : ℤ)) 2 →ₗ[ℂ]
          (V_blowup.complex (n : ℤ)).obj (finTwo hN'2)),
        f1.comp (cechDiff _ 0) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN'⟩).comp f0 ∧
        f2.comp (cechDiff _ 1) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN'2⟩).comp f1 ∧
        Function.Surjective f0 ∧
        Function.Injective f1 := by
    intro n
    rcases concrete_blowup_cech_comparison M P d₀ d_aff g n with
      ⟨g0, g1, g2, hgcomm0, hgcomm1, hg0_surj, hg1_inj⟩
    have hpow_n := hJpow n
    have htrans : ∀ (J' : Ideal (PolyRing ℂ M.N))
        (hJ' : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J'),
        concreteCentreIdeal M P d₀ d_aff g 1 ^ n = J' →
        ∃ (f0 : CechCochain (GradedSModule.twist
            (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J' hJ') (n : ℤ)) 0 →ₗ[ℂ]
            (V_blowup.complex (n : ℤ)).obj (finZero hN'))
          (f1 : CechCochain (GradedSModule.twist
            (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J' hJ') (n : ℤ)) 1 →ₗ[ℂ]
            (V_blowup.complex (n : ℤ)).obj (finOne hN'))
          (f2 : CechCochain (GradedSModule.twist
            (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J' hJ') (n : ℤ)) 2 →ₗ[ℂ]
            (V_blowup.complex (n : ℤ)).obj (finTwo hN'2)),
          f1.comp (cechDiff _ 0) = ((V_blowup.complex (n : ℤ)).diff ⟨0, hN'⟩).comp f0 ∧
          f2.comp (cechDiff _ 1) = ((V_blowup.complex (n : ℤ)).diff ⟨1, hN'2⟩).comp f1 ∧
          Function.Surjective f0 ∧
          Function.Injective f1 := by
      rintro J' hJ' rfl
      refine ⟨(h0 n).comp g0, (h1 n).comp g1, (h2 n).comp g2, ?_, ?_,
        (hh0 n).comp hg0_surj, (hh1 n).comp hg1_inj⟩
      · rw [LinearMap.comp_assoc, hgcomm0, ← LinearMap.comp_assoc, hcomm0 n, LinearMap.comp_assoc]
      · rw [LinearMap.comp_assoc, hgcomm1, ← LinearMap.comp_assoc, hcomm1 n, LinearMap.comp_assoc]
    exact htrans (concreteCentreIdeal M P d₀ d_aff g n)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n) hpow_n
  choose f0 f1 f2 hfcomm0 hfcomm1 hf0 hf1 using hcomp_ex
  exact canonical_surjectivity_of_blowup_system hw₀ hw hR hR0 hRw P hP hy₀
    d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all hN' hN'2 sys V_blowup hV hd hdimB
    I_V hI_symm hk₀ hσ A_div E_div hnef hample
    f0 f1 f2 hfcomm0 hfcomm1 hf0 hf1 ev_unif ev_formal hev_formal hintertwine

end BlowupJetSurjectivity

end EllipticLog.ConcreteNakaiSystem
