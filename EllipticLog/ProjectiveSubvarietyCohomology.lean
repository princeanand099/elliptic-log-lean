import EllipticLog.CechSerreVanishing
import EllipticLog.CechSurjectivityBridge
import EllipticLog.NefAmpleCore
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.GradedBlowupCohomology
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Projective Subvariety Cohomology Bridge

This file constructs the concrete bridge from finitely generated `ℤ`-graded
`PolyRing K N`-modules and homogeneous ideals `I ⊆ PolyRing K N` to
`BlowupAmplenessBridge.PolarizedCohomVariety` and `BlowupAmplenessBridge.NakaiMoishezonSystem`,
strictly on top of Mathlib and the `EllipticLog` cohomology modules:

1. **Serre Finiteness & Finite-Dimensional Čech Complex (`serre_finiteness`, `projSubschemeComplex`):**
   For every finitely generated `ℤ`-graded `PolyRing K N`-module `M`, every Čech cohomology
   group `CechH q M` is finite-dimensional over `K`, and we construct a finite-dimensional
   quasi-isomorphic subcomplex `projSubschemeComplex M : BoundedFDComplex K N` computing
   `CechH q M` for all `0 ≤ q ≤ N`.
2. **Hyperplane Section Short Exact Sequence (`hyperplane_section_SES`):**
   Given a homogeneous ideal `I ⊆ PolyRing K N` and a homogeneous element `s` of degree `m`
   which is a non-zerodivisor on `PolyRing K N ⧸ I`, we construct the exact sequence of graded
   modules `0 → (S/I)(n*m) →[·s] (S/I)((n+1)*m) → (S/(I + ⟨s⟩))((n+1)*m) → 0` and lift it
   to a `BoundedFDComplexSES` on finite-dimensional quasi-isomorphic subcomplexes.
3. **Zero-Dimensional Base Case, Tensor Powers & Finite Pushforward
   (`dim_zero_proj_vanishing`, `projSubscheme_bpf_mul`, `finite_pushforward_graded_module`):**
   We construct `projSubschemeVariety I hI d : PolarizedCohomVariety K N`, prove
   `HasHigherVanishing`, `IsBasePointFree` (including `bpf_mul`), and prove that a
   basepoint-free linear system `s_0, ..., s_r ∈ S_k` with no common zeros on `V(I)` induces
   a finite graded homomorphism `PolyRing K r → S ⧸ I` and finitely generated `ℤ`-graded
   `PolyRing K r`-modules `M j` (`j : Fin k`) whose Čech cohomology computes
   `H^q(V(I), (n * k + j) D)` via an affine Čech acyclicity double-complex comparison.
-/

noncomputable section

open scoped BigOperators
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.GradedBlowupCohomology

namespace EllipticLog.ProjectiveSubvarietyCohomology

universe u

/-! ### Section 1: `K`-Module Structure on `CechH`, Long Exact Sequence, and Serre Finiteness -/

section CechHAlgebra

variable {K : Type u} [Field K] {N : ℕ}

lemma finite_of_subsingleton {V : Type u} [AddCommGroup V] [Module K V] [Subsingleton V] :
    Module.Finite K V :=
  Module.Finite.of_surjective (0 : (Fin 0 → K) →ₗ[K] V) (fun x => ⟨0, Subsingleton.elim _ x⟩)

instance instModuleFiniteTwist (M : GradedSModule K N)
    [h : Module.Finite (PolyRing K N) M.carrier] (n : ℤ) :
    Module.Finite (PolyRing K N) (M.twist n).carrier := h

instance instAddCommGroupCechH (q : ℕ) (M : GradedSModule K N) :
    AddCommGroup (CechH q M) := by
  cases q with
  | zero => exact inferInstanceAs (AddCommGroup (LinearMap.ker (cechDiff M 0)))
  | succ q' =>
    exact inferInstanceAs (AddCommGroup
      (LinearMap.ker (cechDiff M (q' + 1)) ⧸
        (LinearMap.range (cechDiff M q')).comap (LinearMap.ker (cechDiff M (q' + 1))).subtype))

instance instModuleCechH (q : ℕ) (M : GradedSModule K N) :
    Module K (CechH q M) := by
  cases q with
  | zero => exact inferInstanceAs (Module K (LinearMap.ker (cechDiff M 0)))
  | succ q' =>
    exact inferInstanceAs (Module K
      (LinearMap.ker (cechDiff M (q' + 1)) ⧸
        (LinearMap.range (cechDiff M q')).comap (LinearMap.ker (cechDiff M (q' + 1))).subtype))

/-- Quotient constructor into `CechH (q + 1) M`. -/
def cechHMk {q : ℕ} {M : GradedSModule K N}
    (x : LinearMap.ker (cechDiff M (q + 1))) : CechH (q + 1) M :=
  Submodule.Quotient.mk x

lemma cechHMk_eq_zero {q : ℕ} {M : GradedSModule K N}
    (x : LinearMap.ker (cechDiff M (q + 1))) :
    cechHMk x = 0 ↔ x.1 ∈ LinearMap.range (cechDiff M q) :=
  Submodule.Quotient.mk_eq_zero
    ((LinearMap.range (cechDiff M q)).comap (LinearMap.ker (cechDiff M (q + 1))).subtype)

lemma cechHMk_eq_mk {q : ℕ} {M : GradedSModule K N}
    (x y : LinearMap.ker (cechDiff M (q + 1))) :
    cechHMk x = cechHMk y ↔ x.1 - y.1 ∈ LinearMap.range (cechDiff M q) :=
  Submodule.Quotient.eq
    ((LinearMap.range (cechDiff M q)).comap (LinearMap.ker (cechDiff M (q + 1))).subtype)

@[elab_as_elim]
lemma cechH_succ_ind {q : ℕ} {M : GradedSModule K N} {p : CechH (q + 1) M → Prop}
    (h : ∀ x : LinearMap.ker (cechDiff M (q + 1)), p (cechHMk x)) (y : CechH (q + 1) M) : p y :=
  Submodule.Quotient.induction_on _ y h

/-- Induced `K`-linear map on `q`-th Čech cocycles for a homogeneous morphism `f : M₁ → M₂`. -/
def cechCocycleMap {M₁ M₂ : GradedSModule K N} (f : GradedSHom M₁ M₂) (q : ℕ) :
    LinearMap.ker (cechDiff M₁ q) →ₗ[K] LinearMap.ker (cechDiff M₂ q) where
  toFun c := ⟨cechMap f q c.1, by
    change cechDiff M₂ q (cechMap f q c.1) = 0
    rw [← cechMap_cechDiff, show cechDiff M₁ q c.1 = 0 from c.2, map_zero]⟩
  map_add' c₁ c₂ := Subtype.ext (map_add (cechMap f q) c₁.1 c₂.1)
  map_smul' a c := Subtype.ext (map_smul (cechMap f q) a c.1)

/-- Induced `K`-linear map `CechH q M₁ →ₗ[K] CechH q M₂` on Čech cohomology. -/
def cechHMap {M₁ M₂ : GradedSModule K N} (f : GradedSHom M₁ M₂) :
    ∀ q : ℕ, CechH q M₁ →ₗ[K] CechH q M₂
  | 0 => cechCocycleMap f 0
  | q' + 1 =>
    Submodule.liftQ
      ((LinearMap.range (cechDiff M₁ q')).comap (LinearMap.ker (cechDiff M₁ (q' + 1))).subtype)
      (((LinearMap.range (cechDiff M₂ q')).comap
        (LinearMap.ker (cechDiff M₂ (q' + 1))).subtype).mkQ.comp (cechCocycleMap f (q' + 1)))
      (fun x hx => by
        change cechHMk (cechCocycleMap f (q' + 1) x) = 0
        rw [cechHMk_eq_zero]
        rcases hx with ⟨b, hb⟩
        refine ⟨cechMap f q' b, ?_⟩
        rw [← cechMap_cechDiff, hb]
        rfl)

lemma cechHMap_succ_mk {M₁ M₂ : GradedSModule K N} (f : GradedSHom M₁ M₂) (q : ℕ)
    (x : LinearMap.ker (cechDiff M₁ (q + 1))) :
    cechHMap f (q + 1) (cechHMk x) = cechHMk (cechCocycleMap f (q + 1) x) := rfl

lemma cechMap_comp {M₁ M₂ M₃ : GradedSModule K N}
    (g : GradedSHom M₂ M₃) (f : GradedSHom M₁ M₂) (q : ℕ) (c : CechCochain M₁ q) :
    cechMap g q (cechMap f q c) =
      cechMap ⟨g.toLinearMap.comp f.toLinearMap, fun d {_} hm => g.map_piece d (f.map_piece d hm)⟩ q c := by
  ext σ
  rcases (c σ).prop with ⟨k, m, _, hx⟩
  change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (c σ).val) =
    LocDegZero.mapLoc ⟨g.toLinearMap.comp f.toLinearMap, _⟩ σ (c σ).val
  rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
  rfl

/-- Graded isomorphism induces a `K`-linear equivalence on `CechH q`. -/
def cechHEquivOfIso {M₁ M₂ : GradedSModule K N}
    (f : GradedSHom M₁ M₂) (g : GradedSHom M₂ M₁)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (q : ℕ) :
    CechH q M₁ ≃ₗ[K] CechH q M₂ := by
  have hfg_c : ∀ (r : ℕ) (c : CechCochain M₂ r), cechMap f r (cechMap g r c) = c := by
    intro r c; funext σ; ext
    rcases (c σ).prop with ⟨k, m, _, hx⟩
    change LocDegZero.mapLoc f σ (LocDegZero.mapLoc g σ (c σ).val) = (c σ).val
    rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, hfg]
  have hgf_c : ∀ (r : ℕ) (c : CechCochain M₁ r), cechMap g r (cechMap f r c) = c := by
    intro r c; funext σ; ext
    rcases (c σ).prop with ⟨k, m, _, hx⟩
    change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (c σ).val) = (c σ).val
    rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, hgf]
  refine LinearEquiv.ofLinearMap (cechHMap f q) (cechHMap g q) ?_ ?_
  · ext y
    cases q with
    | zero => exact Subtype.ext (hfg_c 0 y.1)
    | succ q' =>
      induction y using cechH_succ_ind with
      | h x =>
        change cechHMk (cechCocycleMap f (q' + 1) (cechCocycleMap g (q' + 1) x)) = cechHMk x
        congr 1; exact Subtype.ext (hfg_c (q' + 1) x.1)
  · ext y
    cases q with
    | zero => exact Subtype.ext (hgf_c 0 y.1)
    | succ q' =>
      induction y using cechH_succ_ind with
      | h x =>
        change cechHMk (cechCocycleMap g (q' + 1) (cechCocycleMap f (q' + 1) x)) = cechHMk x
        congr 1; exact Subtype.ext (hgf_c (q' + 1) x.1)

/-- Existence of the connecting lift in `Z^{q+1}(M')` for `c'' ∈ Z^q(M'')` in a short exact
sequence `0 → M' --f--> M --g--> M'' → 0`. -/
lemma cechConnecting_exists {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) (c'' : LinearMap.ker (cechDiff M'' q)) :
    ∃ (b : CechCochain M q) (a : LinearMap.ker (cechDiff M' (q + 1))),
      cechMap g q b = c''.1 ∧ cechMap f (q + 1) a.1 = cechDiff M q b := by
  have hlift : ∀ σ : Simplex N q, ∃ x : LocDegZero M σ, LocDegZero.map g σ x = c''.1 σ :=
    fun σ => locDegZero_map_surjective g hg σ (c''.1 σ)
  choose b hb using hlift
  have hgb : cechMap g q b = c''.1 := funext hb
  have hgdb : cechMap g (q + 1) (cechDiff M q b) = 0 := by
    rw [cechMap_cechDiff, hgb, c''.2]
  have hpull : ∀ σ : Simplex N (q + 1), ∃ a : LocDegZero M' σ,
      LocDegZero.map f σ a = cechDiff M q b σ :=
    fun σ => locDegZero_exact f g hexact σ _ (congrFun hgdb σ)
  choose a ha using hpull
  have hfa : cechMap f (q + 1) a = cechDiff M q b := funext ha
  have hda : cechDiff M' (q + 1) a = 0 := by
    funext σ
    apply locDegZero_map_injective f hf σ
    have h1 : cechMap f (q + 2) (cechDiff M' (q + 1) a) = 0 := by
      rw [cechMap_cechDiff, hfa]
      have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M q) b
      simpa [LinearMap.comp_apply] using hdd
    exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
  exact ⟨b, ⟨a, hda⟩, hgb, hfa⟩

lemma cechConnecting_mk_eq {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) {c'' : LinearMap.ker (cechDiff M'' q)}
    {b₁ b₂ : CechCochain M q} {a₁ a₂ : LinearMap.ker (cechDiff M' (q + 1))}
    (hb₁ : cechMap g q b₁ = c''.1) (ha₁ : cechMap f (q + 1) a₁.1 = cechDiff M q b₁)
    (hb₂ : cechMap g q b₂ = c''.1) (ha₂ : cechMap f (q + 1) a₂.1 = cechDiff M q b₂) :
    cechHMk a₁ = cechHMk a₂ := by
  rw [cechHMk_eq_mk]
  have hgb : cechMap g q (b₁ - b₂) = 0 := by rw [map_sub, hb₁, hb₂, sub_self]
  have hpull : ∀ σ : Simplex N q, ∃ a₀ : LocDegZero M' σ,
      LocDegZero.map f σ a₀ = (b₁ - b₂) σ :=
    fun σ => locDegZero_exact f g hexact σ _ (congrFun hgb σ)
  choose a₀ ha₀ using hpull
  have hfa₀ : cechMap f q a₀ = b₁ - b₂ := funext ha₀
  refine ⟨a₀, ?_⟩
  funext σ
  apply locDegZero_map_injective f hf σ
  have h1 : cechMap f (q + 1) (cechDiff M' q a₀) = cechMap f (q + 1) (a₁.1 - a₂.1) := by
    rw [cechMap_cechDiff, hfa₀, map_sub, map_sub, ha₁, ha₂]
  exact congrFun h1 σ

/-- Connecting homomorphism on Čech cocycles `Z^q(M'') →ₗ[K] CechH (q + 1) M'`. -/
def cechConnectingCocycle {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) : LinearMap.ker (cechDiff M'' q) →ₗ[K] CechH (q + 1) M' where
  toFun c'' := cechHMk (Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c'')))
  map_add' c₁ c₂ := by
    let b₁ := Classical.choose (cechConnecting_exists f g hf hg hexact q c₁)
    let a₁ := Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c₁))
    have h₁ := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c₁))
    let b₂ := Classical.choose (cechConnecting_exists f g hf hg hexact q c₂)
    let a₂ := Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c₂))
    have h₂ := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c₂))
    let b₁₂ := Classical.choose (cechConnecting_exists f g hf hg hexact q (c₁ + c₂))
    let a₁₂ := Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q (c₁ + c₂)))
    have h₁₂ := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q (c₁ + c₂)))
    exact cechConnecting_mk_eq f g hf hexact q h₁₂.1 h₁₂.2
      (show cechMap g q (b₁ + b₂) = (c₁ + c₂).1 by rw [map_add, h₁.1, h₂.1]; rfl)
      (show cechMap f (q + 1) (a₁ + a₂).1 = cechDiff M q (b₁ + b₂) by
        change cechMap f (q + 1) (a₁.1 + a₂.1) = cechDiff M q (b₁ + b₂)
        rw [map_add, map_add, h₁.2, h₂.2])
  map_smul' k c := by
    let b := Classical.choose (cechConnecting_exists f g hf hg hexact q c)
    let a := Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c))
    have h := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c))
    let bk := Classical.choose (cechConnecting_exists f g hf hg hexact q (k • c))
    let ak := Classical.choose (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q (k • c)))
    have hk := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q (k • c)))
    exact cechConnecting_mk_eq f g hf hexact q hk.1 hk.2
      (show cechMap g q (k • b) = (k • c).1 by rw [map_smul, h.1]; rfl)
      (show cechMap f (q + 1) (k • a).1 = cechDiff M q (k • b) by
        change cechMap f (q + 1) (k • a.1) = cechDiff M q (k • b)
        rw [map_smul, map_smul, h.2])

lemma cechConnectingCocycle_apply_of_lift {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) {c'' : LinearMap.ker (cechDiff M'' q)}
    {b : CechCochain M q} {a : LinearMap.ker (cechDiff M' (q + 1))}
    (hb : cechMap g q b = c''.1) (ha : cechMap f (q + 1) a.1 = cechDiff M q b) :
    cechConnectingCocycle f g hf hg hexact q c'' = cechHMk a := by
  have h' := Classical.choose_spec (Classical.choose_spec (cechConnecting_exists f g hf hg hexact q c''))
  exact cechConnecting_mk_eq f g hf hexact q h'.1 h'.2 hb ha

/-- Connecting homomorphism `δ^q : CechH q M'' →ₗ[K] CechH (q + 1) M'` in the Čech long exact
sequence of a short exact sequence `0 → M' --f--> M --g--> M'' → 0`. -/
def cechConnecting {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m) :
    ∀ q : ℕ, CechH q M'' →ₗ[K] CechH (q + 1) M'
  | 0 => cechConnectingCocycle f g hf hg hexact 0
  | q' + 1 =>
    Submodule.liftQ
      ((LinearMap.range (cechDiff M'' q')).comap (LinearMap.ker (cechDiff M'' (q' + 1))).subtype)
      (cechConnectingCocycle f g hf hg hexact (q' + 1))
      (fun c'' hc'' => by
        rcases hc'' with ⟨c₀, hc₀⟩
        have hlift : ∀ σ : Simplex N q', ∃ x : LocDegZero M σ, LocDegZero.map g σ x = c₀ σ :=
          fun σ => locDegZero_map_surjective g hg σ (c₀ σ)
        choose b₀ hb₀ using hlift
        have hgb₀ : cechMap g q' b₀ = c₀ := funext hb₀
        have hb : cechMap g (q' + 1) (cechDiff M q' b₀) = c''.1 := by
          rw [cechMap_cechDiff, hgb₀]; exact hc₀
        have ha : cechMap f (q' + 2) (0 : LinearMap.ker (cechDiff M' (q' + 2))).1 =
            cechDiff M (q' + 1) (cechDiff M q' b₀) := by
          change cechMap f (q' + 2) 0 = _
          rw [map_zero]
          have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M q') b₀
          simpa [LinearMap.comp_apply] using hdd.symm
        exact cechConnectingCocycle_apply_of_lift f g hf hg hexact (q' + 1) hb ha)

lemma cechMap_g_f_eq_zero {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) (a : CechCochain M' q) :
    cechMap g q (cechMap f q a) = 0 := by
  funext σ; ext
  rcases (a σ).prop with ⟨k, m', _, ha⟩
  change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (a σ).val) = 0
  rw [ha, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, (hexact (f m')).mpr ⟨m', rfl⟩,
    LocalizedModule.zero_mk]

/-- Exactness of `CechH q M →[g*] CechH q M'' →[δ] CechH (q + 1) M'` at `CechH q M''`. -/
theorem cechH_exact_at_quot {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) :
    LinearMap.range (cechHMap g q) = LinearMap.ker (cechConnecting f g hf hg hexact q) := by
  cases q with
  | zero =>
    ext c''
    constructor
    · rintro ⟨c, hc⟩
      change cechConnectingCocycle f g hf hg hexact 0 c'' = 0
      have hb : cechMap g 0 c.1 = c''.1 := congrArg Subtype.val hc
      have ha : cechMap f 1 (0 : LinearMap.ker (cechDiff M' 1)).1 = cechDiff M 0 c.1 := by
        change cechMap f 1 0 = cechDiff M 0 c.1
        rw [map_zero, c.2]
      exact cechConnectingCocycle_apply_of_lift f g hf hg hexact 0 hb ha
    · intro hker
      change cechConnectingCocycle f g hf hg hexact 0 c'' = 0 at hker
      rcases cechConnecting_exists f g hf hg hexact 0 c'' with ⟨b, a, hb, ha⟩
      rw [cechConnectingCocycle_apply_of_lift f g hf hg hexact 0 hb ha, cechHMk_eq_zero] at hker
      rcases hker with ⟨a₀, ha₀⟩
      have hcoc : cechDiff M 0 (b - cechMap f 0 a₀) = 0 := by
        rw [map_sub, ← cechMap_cechDiff, ha₀, ha, sub_self]
      refine ⟨⟨b - cechMap f 0 a₀, hcoc⟩, Subtype.ext ?_⟩
      change cechMap g 0 (b - cechMap f 0 a₀) = c''.1
      rw [map_sub, cechMap_g_f_eq_zero f g hexact 0 a₀, sub_zero, hb]
  | succ q' =>
    ext y
    induction y using cechH_succ_ind with
    | h c'' =>
    constructor
    · rintro ⟨x, hx⟩
      refine cechH_succ_ind (fun b hx => ?_) x hx
      change cechConnectingCocycle f g hf hg hexact (q' + 1) c'' = 0
      rw [cechHMap_succ_mk, cechHMk_eq_mk] at hx
      rcases hx with ⟨c₀, hc₀⟩
      have hlift : ∀ σ : Simplex N q', ∃ v : LocDegZero M σ, LocDegZero.map g σ v = c₀ σ :=
        fun σ => locDegZero_map_surjective g hg σ (c₀ σ)
      choose b₀ hb₀ using hlift
      have hgb₀ : cechMap g q' b₀ = c₀ := funext hb₀
      have hlift_b : cechMap g (q' + 1) (b.1 - cechDiff M q' b₀) = c''.1 := by
        rw [map_sub, cechMap_cechDiff, hgb₀]
        have hc₀' : cechDiff M'' q' c₀ = cechMap g (q' + 1) b.1 - c''.1 := hc₀
        rw [hc₀']
        abel
      have hdiff_zero : cechDiff M (q' + 1) (b.1 - cechDiff M q' b₀) = 0 := by
        rw [map_sub, b.2]
        have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M q') b₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
        rw [hdd, sub_self]
      have ha : cechMap f (q' + 2) (0 : LinearMap.ker (cechDiff M' (q' + 2))).1 =
          cechDiff M (q' + 1) (b.1 - cechDiff M q' b₀) := by
        change cechMap f (q' + 2) 0 = _
        rw [map_zero, hdiff_zero]
      exact cechConnectingCocycle_apply_of_lift f g hf hg hexact (q' + 1) hlift_b ha
    · intro hker
      change cechConnectingCocycle f g hf hg hexact (q' + 1) c'' = 0 at hker
      rcases cechConnecting_exists f g hf hg hexact (q' + 1) c'' with ⟨b, a, hb, ha⟩
      rw [cechConnectingCocycle_apply_of_lift f g hf hg hexact (q' + 1) hb ha,
        cechHMk_eq_zero] at hker
      rcases hker with ⟨a₀, ha₀⟩
      have hcoc : cechDiff M (q' + 1) (b - cechMap f (q' + 1) a₀) = 0 := by
        rw [map_sub, ← cechMap_cechDiff, ha₀, ha, sub_self]
      refine ⟨cechHMk ⟨b - cechMap f (q' + 1) a₀, hcoc⟩, ?_⟩
      rw [cechHMap_succ_mk]
      congr 1
      apply Subtype.ext
      change cechMap g (q' + 1) (b - cechMap f (q' + 1) a₀) = c''.1
      rw [map_sub, cechMap_g_f_eq_zero f g hexact (q' + 1) a₀, sub_zero, hb]

/-- Finite-dimensionality transfers across the connecting homomorphism of a SES:
if `CechH q M` and `CechH (q + 1) M'` are finite-dimensional over `K`, then so is `CechH q M''`. -/
lemma cechH_finite_of_ses {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ)
    [Module.Finite K (CechH q M)] [Module.Finite K (CechH (q + 1) M')] :
    Module.Finite K (CechH q M'') := by
  let δ := cechConnecting f g hf hg hexact q
  have hker_fin : Module.Finite K (LinearMap.ker δ) := by
    rw [← cechH_exact_at_quot f g hf hg hexact q]
    exact Module.Finite.range (cechHMap g q)
  have hrange_fin : Module.Finite K (LinearMap.range δ) := inferInstance
  have hquot_fin : Module.Finite K (CechH q M'' ⧸ LinearMap.ker δ) :=
    Module.Finite.equiv (δ.quotKerEquivRange).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker δ)

/-! #### Finite-Dimensionality of Homogeneous Polynomials and `CechH q (O(n))` -/

/-- Every homogeneous component `S_d` of `S = K[X_0, ..., X_N]` is finite-dimensional over `K`. -/
instance finite_homogeneousSubmodule (K : Type u) [Field K] (N d : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d) := by
  let DegExp := { e : Fin (N + 1) →₀ ℕ // e.degree = d }
  have hfinDeg : Finite DegExp := by
    refine Finite.of_injective
      (f := fun (e : DegExp) (i : Fin (N + 1)) =>
        (⟨e.1 i, by
          have hle : e.1 i ≤ ∑ j : Fin (N + 1), e.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [← Finsupp.degree_eq_sum, e.2] at hle
          omega⟩ : Fin (d + 1))) ?_
    intro e₁ e₂ h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let _ : Fintype DegExp := Fintype.ofFinite DegExp
  let φ : (DegExp → K) →ₗ[K] MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d := {
    toFun := fun c =>
      ⟨∑ e : DegExp, MvPolynomial.monomial e.1 (c e),
        Submodule.sum_mem _ fun e _ => MvPolynomial.isHomogeneous_monomial (c e) e.2⟩
    map_add' := fun c₁ c₂ => by
      apply Subtype.ext
      change ∑ e : DegExp, MvPolynomial.monomial e.1 (c₁ e + c₂ e) = _
      simp only [map_add, Finset.sum_add_distrib]
      rfl
    map_smul' := fun a c => by
      apply Subtype.ext
      change ∑ e : DegExp, MvPolynomial.monomial e.1 (a * c e) =
        a • ∑ e : DegExp, MvPolynomial.monomial e.1 (c e)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul]
  }
  have hsurj : Function.Surjective φ := by
    intro p
    refine ⟨fun e => p.1.coeff e.1, Subtype.ext ?_⟩
    change ∑ e : DegExp, MvPolynomial.monomial e.1 (p.1.coeff e.1) = p.1
    ext m
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m.degree = d
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro e _ hne
        have hne' : e.1 ≠ m := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hdeg : m.degree = d := by
          have h1 := p.2 hne
          rw [Finsupp.weight_apply] at h1
          rw [Finsupp.degree_eq_sum]
          have hsum : (m.sum fun _ b => b) = ∑ i : Fin (N + 1), m i :=
            Finsupp.sum_fintype m (fun _ b => b) (fun _ => rfl)
          simpa [hsum] using h1
        exact hm hdeg
      · intro e _
        have hne' : e.1 ≠ m := fun h => hm (h ▸ e.2)
        simp [hne']
  exact Module.Finite.of_surjective φ hsurj

/-- All-negative Laurent exponents of total degree `n`: `{ e : LaurentExp N n // ∀ i, e i < 0 }`. -/
abbrev BadLaurentExp (N : ℕ) (n : ℤ) :=
  { e : LaurentExp N n // ∀ i : Fin (N + 1), e.1 i < 0 }

lemma finite_badLaurentExp (N : ℕ) (n : ℤ) : Finite (BadLaurentExp N n) := by
  let S : Finset ℤ := Finset.Icc (n + (N : ℤ)) (-1)
  refine Finite.of_injective
    (f := fun (e : BadLaurentExp N n) (i : Fin (N + 1)) =>
      (⟨e.1.1 i, by
        rw [Finset.mem_Icc]
        refine ⟨?_, by linarith [e.2 i]⟩
        have hsum := e.1.2
        have hsplit : e.1.1 i + ∑ j ∈ Finset.univ.erase i, e.1.1 j = n := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
        have hrest : ∑ j ∈ Finset.univ.erase i, e.1.1 j ≤ -(N : ℤ) := by
          calc ∑ j ∈ Finset.univ.erase i, e.1.1 j
              ≤ ∑ _j ∈ Finset.univ.erase i, (-1 : ℤ) :=
                Finset.sum_le_sum fun j _ => by linarith [e.2 j]
            _ = -((Finset.univ.erase i : Finset (Fin (N + 1))).card : ℤ) := by simp
            _ = -(N : ℤ) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
                simp
        linarith⟩ : S)) ?_
  intro e₁ e₂ h
  apply Subtype.ext; apply Subtype.ext; funext i
  exact congrArg Subtype.val (congrFun h i)

/-- **Base Case of Serre Finiteness (`cechH_poly_twist_finite`):**
For every `q : ℕ` and every `n : ℤ`, `CechH q (O(n))` is finite-dimensional over `K`. -/
theorem cechH_poly_twist_finite (K : Type u) [Field K] (N q : ℕ) (n : ℤ) :
    Module.Finite K (CechH q ((GradedSModule.polyModule K N).twist n)) := by
  classical
  cases q with
  | zero =>
    by_cases hn : 0 ≤ n
    · have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
      rw [← hcast]
      exact Module.Finite.equiv (polyDegEquivCechH0 K N n.toNat)
    · cases N with
      | zero =>
        -- On ℙ^0, LaurentExp 0 n is a singleton {fun _ => n}, so H^0(ℙ^0, O(n)) embeds into K.
        let e₀ : LaurentExp 0 n := ⟨fun _ => n, by simp⟩
        let σ₀ : Simplex 0 0 := vertexSimplex 0
        let ev : CechH 0 ((GradedSModule.polyModule K 0).twist n) →ₗ[K] K := {
          toFun := fun c => laurentCoeffAt σ₀ e₀ (c.1 σ₀)
          map_add' := fun c₁ c₂ => laurentCoeffAt_add σ₀ e₀ (c₁.1 σ₀) (c₂.1 σ₀)
          map_smul' := fun a c => laurentCoeffAt_smul σ₀ e₀ a (c.1 σ₀)
        }
        have hinj : Function.Injective ev := by
          intro c₁ c₂ h
          apply Subtype.ext; funext σ
          have hσ : σ = σ₀ := by
            ext k
            have hk : k = 0 := Fin.ext (by omega)
            have h0 : σ 0 = 0 := Fin.ext (by omega)
            subst hk; exact congrArg Fin.val h0
          subst hσ
          apply sub_eq_zero.mp
          apply eq_zero_of_laurentCoeffAt_eq_zero σ₀
          intro e
          have he : e = e₀ := by
            apply Subtype.ext; funext i
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            have hsum := e.2
            rw [Fin.sum_univ_one] at hsum
            exact hsum
          subst he
          have hsub : laurentCoeffAt σ₀ e₀ (c₁.1 σ₀ - c₂.1 σ₀) =
              laurentCoeffAt σ₀ e₀ (c₁.1 σ₀) - laurentCoeffAt σ₀ e₀ (c₂.1 σ₀) := by
            have hadd := laurentCoeffAt_add σ₀ e₀ (c₁.1 σ₀) (-c₂.1 σ₀)
            have hneg : laurentCoeffAt σ₀ e₀ (-c₂.1 σ₀) = -laurentCoeffAt σ₀ e₀ (c₂.1 σ₀) := by
              simpa using laurentCoeffAt_smul σ₀ e₀ (-1 : K) (c₂.1 σ₀)
            change laurentCoeffAt σ₀ e₀ (c₁.1 σ₀ + -c₂.1 σ₀) = _
            rw [hadd, hneg]; ring
          change laurentCoeffAt σ₀ e₀ (c₁.1 σ₀) = laurentCoeffAt σ₀ e₀ (c₂.1 σ₀) at h
          rw [hsub, h, sub_self]
        exact Module.Finite.of_injective ev hinj
      | succ N' =>
        have hsub : Subsingleton (CechH 0 ((GradedSModule.polyModule K (N' + 1)).twist n)) := by
          refine ⟨fun c₁ c₂ => ?_⟩
          have hzero : ∀ c : CechH0 ((GradedSModule.polyModule K (N' + 1)).twist n), c = 0 := by
            intro c
            apply Subtype.ext; funext σ
            apply eq_zero_of_laurentCoeffAt_eq_zero σ
            intro e
            by_contra hne
            have hnonneg : ∀ r : Fin (N' + 2), 0 ≤ e.1 r := by
              intro r
              let j : Fin (N' + 2) := if r = 0 then ⟨1, by omega⟩ else 0
              have hjr : r ≠ j := by
                dsimp only [j]
                split_ifs with hr0
                · subst hr0; exact Fin.ne_of_val_ne (by simp)
                · exact hr0
              have hnej : laurentCoeffAt (vertexSimplex j) e (c.1 (vertexSimplex j)) ≠ 0 := by
                rw [laurentCoeffAt_eq_of_cechH0 c e (vertexSimplex j) σ]
                exact hne
              by_contra hlt
              apply hnej
              apply laurentCoeffAt_eq_zero_of_not_valid
              intro hval
              have hnot : r ∉ Set.range (vertexSimplex j) := by
                rintro ⟨k, hk⟩; exact hjr hk.symm
              exact hlt (hval r hnot)
            have hsum_nn : 0 ≤ ∑ r : Fin (N' + 2), e.1 r :=
              Finset.sum_nonneg fun r _ => hnonneg r
            rw [e.2] at hsum_nn
            exact hn hsum_nn
          rw [hzero c₁, hzero c₂]
        exact finite_of_subsingleton
  | succ q' =>
    have : Finite (BadLaurentExp N n) := finite_badLaurentExp N n
    let _ : Fintype (BadLaurentExp N n) := Fintype.ofFinite (BadLaurentExp N n)
    let M := (GradedSModule.polyModule K N).twist n
    let Φ : LinearMap.ker (cechDiff M (q' + 1)) →ₗ[K]
        (Simplex N (q' + 1) → BadLaurentExp N n → K) := {
      toFun := fun c σ e => laurentCoeffAt σ e.1 (c.1 σ)
      map_add' := fun c₁ c₂ => by
        funext σ e; exact laurentCoeffAt_add σ e.1 (c₁.1 σ) (c₂.1 σ)
      map_smul' := fun a c => by
        funext σ e; exact laurentCoeffAt_smul σ e.1 a (c.1 σ)
    }
    have hker_le : LinearMap.ker Φ ≤
        (LinearMap.range (cechDiff M q')).comap (LinearMap.ker (cechDiff M (q' + 1))).subtype := by
      intro c hc
      change c.1 ∈ LinearMap.range (cechDiff M q')
      have hbad : ∀ (σ : Simplex N (q' + 1)) (e : LaurentExp N n),
          (∀ i : Fin (N + 1), e.1 i < 0) → laurentCoeffAt σ e (c.1 σ) = 0 :=
        fun σ e he => congrFun (congrFun hc σ) ⟨e, he⟩
      let E : Finset (LaurentExp N n) :=
        Finset.univ.biUnion (fun σ : Simplex N (q' + 1) =>
          (finite_laurentSupport σ (c.1 σ)).toFinset)
      let β : Simplex N q' → LaurentExp N n → K := fun ρ e =>
        if hgood : ∃ i₀ : Fin (N + 1), 0 ≤ e.1 i₀ then
          let i₀ := hgood.choose
          if h : i₀ ∈ Set.range ρ then 0
          else ((-1 : K) ^ (insertPos i₀ ρ h : ℕ)) *
            laurentCoeffAt (insertEmb i₀ ρ h) e (c.1 (insertEmb i₀ ρ h))
        else 0
      have hb_exists : ∀ ρ : Simplex N q',
          ∃ x : LocDegZero M ρ, ∀ e : LaurentExp N n, laurentCoeffAt ρ e x = β ρ e := by
        intro ρ
        refine exists_of_laurentCoeff ρ (β ρ) (E.filter (fun e => ValidExp ρ e.1)) ?_ ?_
        · intro e hne
          simp only [Finset.mem_filter]
          by_cases hgood : ∃ i₀ : Fin (N + 1), 0 ≤ e.1 i₀
          · simp only [β, hgood, ↓reduceDIte] at hne
            set i₀ := hgood.choose
            have hi₀_nn : 0 ≤ e.1 i₀ := hgood.choose_spec
            by_cases hmem : i₀ ∈ Set.range ρ
            · exfalso; simp only [hmem, ↓reduceDIte] at hne; exact hne rfl
            · simp only [hmem, ↓reduceDIte] at hne
              have hcne : laurentCoeffAt (insertEmb i₀ ρ hmem) e
                  (c.1 (insertEmb i₀ ρ hmem)) ≠ 0 := right_ne_zero_of_mul hne
              refine ⟨Finset.mem_biUnion.mpr ⟨insertEmb i₀ ρ hmem, Finset.mem_univ _,
                (Set.Finite.mem_toFinset _).mpr hcne⟩, ?_⟩
              intro i hi
              by_cases hie : i = i₀
              · subst hie; exact hi₀_nn
              · by_contra hlt
                apply hcne
                apply laurentCoeffAt_eq_zero_of_not_valid
                intro hval
                have hnot : i ∉ Set.range (insertEmb i₀ ρ hmem) := by
                  rw [range_insertEmb]; simp [hie, hi]
                exact hlt (hval i hnot)
          · exfalso; simp only [β, hgood, ↓reduceDIte] at hne; exact hne rfl
        · intro e he; exact (Finset.mem_filter.mp he).2
      choose b hb using hb_exists
      refine ⟨b, ?_⟩
      ext σ
      apply congrArg LocDegZero.val
      apply sub_eq_zero.mp
      apply eq_zero_of_laurentCoeffAt_eq_zero σ
      intro e
      have hsub : laurentCoeffAt σ e (cechDiff M q' b σ - c.1 σ) =
          laurentCoeffAt σ e (cechDiff M q' b σ) - laurentCoeffAt σ e (c.1 σ) := by
        have hadd := laurentCoeffAt_add σ e (cechDiff M q' b σ) (-c.1 σ)
        have hneg : laurentCoeffAt σ e (-c.1 σ) = -laurentCoeffAt σ e (c.1 σ) := by
          simpa using laurentCoeffAt_smul σ e (-1 : K) (c.1 σ)
        change laurentCoeffAt σ e (cechDiff M q' b σ + -c.1 σ) = _
        rw [hadd, hneg]; ring
      rw [hsub, sub_eq_zero]
      have hdb : laurentCoeffAt σ e (cechDiff M q' b σ) =
          ∑ j : Fin (q' + 2), ((-1 : K) ^ (j : ℕ)) * β (face σ j) e := by
        change laurentCoeffAt σ e
          (∑ j : Fin (q' + 2), ((-1 : K) ^ (j : ℕ)) •
            LocDegZero.resMap M σ j (b (face σ j))) = _
        have hsum : ∀ (s : Finset (Fin (q' + 2)))
            (g : Fin (q' + 2) → LocDegZero M σ),
            laurentCoeffAt σ e (∑ j ∈ s, g j) = ∑ j ∈ s, laurentCoeffAt σ e (g j) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simpa using laurentCoeffAt_zero σ e
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, laurentCoeffAt_add, ih, Finset.sum_insert ha]
        rw [hsum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [laurentCoeffAt_smul, laurentCoeffAt_resMap, hb]
      rw [hdb]
      by_cases hgood : ∃ i₀ : Fin (N + 1), 0 ≤ e.1 i₀
      · set i₀ := hgood.choose
        have hβ_eq : ∀ ρ : Simplex N q', β ρ e =
            if h : i₀ ∈ Set.range ρ then 0
            else ((-1 : K) ^ (insertPos i₀ ρ h : ℕ)) *
              laurentCoeffAt (insertEmb i₀ ρ h) e (c.1 (insertEmb i₀ ρ h)) := by
          intro ρ; simp only [β, hgood, ↓reduceDIte, i₀]
        simp_rw [hβ_eq]
        by_cases hmem : i₀ ∈ Set.range σ
        · rcases hmem with ⟨k, hk⟩
          rw [Finset.sum_eq_single k]
          · have hnot : i₀ ∉ Set.range (face σ k) := by rw [range_face, ← hk]; simp
            simp only [hnot, ↓reduceDIte]
            have hdiag : ∀ (v : Fin (N + 1)) (hv : σ k = v) (hn : v ∉ Set.range (face σ k)),
                ((-1 : K) ^ (k : ℕ)) * (((-1 : K) ^ (insertPos v (face σ k) hn : ℕ)) *
                  laurentCoeffAt (insertEmb v (face σ k) hn) e (c.1 (insertEmb v (face σ k) hn))) =
                  laurentCoeffAt σ e (c.1 σ) := by
              rintro _ rfl hn
              rw [insertPos_face_of_eq σ k hn, insertEmb_face_of_eq σ k hn, ← mul_assoc, ← pow_add]
              have : ((-1 : K) ^ ((k : ℕ) + (k : ℕ))) = 1 := by
                rw [← two_mul, pow_mul]; norm_num
              rw [this, one_mul]
            exact hdiag i₀ hk hnot
          · intro j _ hjk
            have hjmem : i₀ ∈ Set.range (face σ j) := by
              rw [range_face, ← hk]
              exact ⟨⟨k, rfl⟩, fun h => hjk (σ.injective h).symm⟩
            simp only [hjmem, ↓reduceDIte, mul_zero]
          · intro hk'; exact (hk' (Finset.mem_univ k)).elim
        · let τ := insertEmb i₀ σ hmem
          let p := insertPos i₀ σ hmem
          have hdc : ∑ r : Fin (q' + 3), ((-1 : K) ^ (r : ℕ)) *
              laurentCoeffAt (face τ r) e (c.1 (face τ r)) = 0 := by
            have h0 : laurentCoeffAt τ e (cechDiff M (q' + 1) c.1 τ) = laurentCoeffAt τ e 0 :=
              congrArg (laurentCoeffAt τ e) (congrFun c.2 τ)
            rw [laurentCoeffAt_zero] at h0
            have hsum : ∀ (s : Finset (Fin (q' + 3)))
                (g : Fin (q' + 3) → LocDegZero M τ),
                laurentCoeffAt τ e (∑ r ∈ s, g r) = ∑ r ∈ s, laurentCoeffAt τ e (g r) := by
              intro s g
              induction s using Finset.induction_on with
              | empty => simpa using laurentCoeffAt_zero τ e
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, laurentCoeffAt_add, ih, Finset.sum_insert ha]
            change laurentCoeffAt τ e
              (∑ r : Fin (q' + 3), ((-1 : K) ^ (r : ℕ)) •
                LocDegZero.resMap M τ r (c.1 (face τ r))) = 0 at h0
            rw [hsum] at h0
            dsimp only [M] at h0
            simp_rw [laurentCoeffAt_smul, laurentCoeffAt_resMap] at h0
            exact h0
          rw [Fin.sum_univ_succAbove _ p] at hdc
          have hterm : ∀ j : Fin (q' + 2),
              ((-1 : K) ^ (j : ℕ)) *
                (if h : i₀ ∈ Set.range (face σ j) then 0
                  else ((-1 : K) ^ (insertPos i₀ (face σ j) h : ℕ)) *
                    laurentCoeffAt (insertEmb i₀ (face σ j) h) e
                      (c.1 (insertEmb i₀ (face σ j) h))) =
                - (((-1 : K) ^ (p : ℕ)) * (((-1 : K) ^ (p.succAbove j : ℕ)) *
                  laurentCoeffAt (face τ (p.succAbove j)) e (c.1 (face τ (p.succAbove j))))) := by
            intro j
            have hnot : i₀ ∉ Set.range (face σ j) := by
              rw [range_face]; intro h; exact hmem h.1
            simp only [hnot, ↓reduceDIte]
            have hemb := insertEmb_face_of_notMem i₀ σ hmem j hnot
            have hcoeff : laurentCoeffAt (insertEmb i₀ (face σ j) hnot) e
                (c.1 (insertEmb i₀ (face σ j) hnot)) =
                laurentCoeffAt (face τ (p.succAbove j)) e (c.1 (face τ (p.succAbove j))) := by
              change laurentCoeffAt (insertEmb i₀ (face σ j) hnot) e
                (c.1 (insertEmb i₀ (face σ j) hnot)) =
                laurentCoeffAt (face (insertEmb i₀ σ hmem) (p.succAbove j)) e
                  (c.1 (face (insertEmb i₀ σ hmem) (p.succAbove j)))
              rw [hemb]
            rw [hcoeff, ← mul_assoc, sign_insertPos_face i₀ σ hmem j hnot]
            ring
          simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
          have hsum_eq : ∑ j : Fin (q' + 2),
              ((-1 : K) ^ (p.succAbove j : ℕ)) *
                laurentCoeffAt (face τ (p.succAbove j)) e (c.1 (face τ (p.succAbove j))) =
              - (((-1 : K) ^ (p : ℕ)) * laurentCoeffAt (face τ p) e (c.1 (face τ p))) := by
            linear_combination hdc
          rw [hsum_eq]
          have hface_p : face τ p = σ := face_insertEmb_insertPos i₀ σ hmem
          have hcp : laurentCoeffAt (face τ p) e (c.1 (face τ p)) = laurentCoeffAt σ e (c.1 σ) := by
            rw [hface_p]
          rw [hcp]
          have hsq : ((-1 : K) ^ (p : ℕ)) * ((-1 : K) ^ (p : ℕ)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc - (((-1 : K) ^ (p : ℕ)) * -(((-1 : K) ^ (p : ℕ)) * laurentCoeffAt σ e (c.1 σ)))
              = (((-1 : K) ^ (p : ℕ)) * ((-1 : K) ^ (p : ℕ))) * laurentCoeffAt σ e (c.1 σ) := by ring
            _ = laurentCoeffAt σ e (c.1 σ) := by rw [hsq, one_mul]
      · push Not at hgood
        rw [hbad σ e hgood]
        apply Finset.sum_eq_zero
        intro j _
        have hnotgood : ¬ ∃ i₀ : Fin (N + 1), 0 ≤ e.1 i₀ := by
          rintro ⟨i₀, hi₀⟩; exact not_lt.mpr hi₀ (hgood i₀)
        have hβ0 : β (face σ j) e = 0 := by simp [β, hnotgood]
        rw [hβ0, mul_zero]
    have hquot_ker_fin : Module.Finite K (LinearMap.ker (cechDiff M (q' + 1)) ⧸ LinearMap.ker Φ) :=
      Module.Finite.equiv (Φ.quotKerEquivRange).symm
    have hsurj_fac : Function.Surjective (Submodule.factor hker_le) :=
      Submodule.factor_surjective hker_le
    exact Module.Finite.of_surjective (Submodule.factor hker_le) hsurj_fac

/-- Finite-dimensionality of `CechH q` is preserved under finite products `∏ j : Fin r, Ms j`. -/
lemma cechH_pi_finite {r : ℕ} (Ms : Fin r → GradedSModule K N) (q : ℕ)
    (hfin : ∀ (j : Fin r) (t : ℕ), Module.Finite K (CechH t (Ms j))) :
    Module.Finite K (CechH q (GradedSModule.pi Ms)) := by
  induction r generalizing q with
  | zero =>
    have hsub : Subsingleton (CechH q (GradedSModule.pi Ms)) := by
      have hcarrier : Subsingleton (GradedSModule.pi Ms).carrier :=
        ⟨fun a b => funext fun j => Fin.elim0 j⟩
      have hloc : ∀ (t : ℕ) (σ : Simplex N t), Subsingleton (LocDegZero (GradedSModule.pi Ms) σ) := by
        intro t σ
        refine ⟨fun x y => ?_⟩
        ext
        rcases x.prop with ⟨k₁, m₁, _, hx⟩
        rcases y.prop with ⟨k₂, m₂, _, hy⟩
        rw [hx, hy, Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0,
          LocalizedModule.zero_mk, LocalizedModule.zero_mk]
      have hcoch : ∀ t, Subsingleton (CechCochain (GradedSModule.pi Ms) t) := fun t =>
        ⟨fun a b => funext fun σ => (hloc t σ).elim _ _⟩
      cases q with
      | zero => exact ⟨fun a b => Subtype.ext ((hcoch 0).elim _ _)⟩
      | succ q' =>
        exact ⟨fun a b => by
          induction a using cechH_succ_ind with
          | h x =>
            induction b using cechH_succ_ind with
            | h y => congr 1; exact Subtype.ext ((hcoch (q' + 1)).elim _ _)⟩
    exact finite_of_subsingleton
  | succ r ih =>
    let M0 := Ms 0
    let Mtail := GradedSModule.pi (fun j : Fin r => Ms j.succ)
    let f : GradedSHom M0 (GradedSModule.pi Ms) := {
      toLinearMap := {
        toFun := fun x j => Fin.cases x (fun _ => 0) j
        map_add' := fun x y => by
          funext j; refine Fin.cases ?_ ?_ j
          · rfl
          · intro i; change (0 : (Ms i.succ).carrier) = 0 + 0; simp
        map_smul' := fun s x => by
          funext j; refine Fin.cases ?_ ?_ j
          · rfl
          · intro i; change (0 : (Ms i.succ).carrier) = s • (0 : (Ms i.succ).carrier); simp
      }
      map_piece := fun d {x} hx j => by
        refine Fin.cases ?_ ?_ j
        · exact hx
        · intro _; exact ((Ms _).piece d).zero_mem
    }
    let g : GradedSHom (GradedSModule.pi Ms) Mtail := {
      toLinearMap := {
        toFun := fun x j => x j.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      map_piece := fun _ {_} hx j => hx j.succ
    }
    let p0 : GradedSHom (GradedSModule.pi Ms) M0 := {
      toLinearMap := LinearMap.proj 0
      map_piece := fun _ {_} hx => hx 0
    }
    let s : GradedSHom Mtail (GradedSModule.pi Ms) := {
      toLinearMap := {
        toFun := fun y j => Fin.cases (0 : M0.carrier) (fun i => y i) j
        map_add' := fun y₁ y₂ => by
          funext j; refine Fin.cases ?_ ?_ j
          · change (0 : M0.carrier) = 0 + 0; simp
          · intro _; rfl
        map_smul' := fun a y => by
          funext j; refine Fin.cases ?_ ?_ j
          · change (0 : M0.carrier) = a • (0 : M0.carrier); simp
          · intro _; rfl
      }
      map_piece := fun d {y} hy j => by
        refine Fin.cases ?_ ?_ j
        · exact ((Ms 0).piece d).zero_mem
        · intro i; exact hy i
    }
    have hsplit : ∀ (t : ℕ) (c : CechCochain (GradedSModule.pi Ms) t),
        cechMap f t (cechMap p0 t c) + cechMap s t (cechMap g t c) = c := by
      intro t c; funext σ; ext
      rcases (c σ).prop with ⟨k, m, _, hx⟩
      change LocDegZero.mapLoc f σ (LocDegZero.mapLoc p0 σ (c σ).val) +
          LocDegZero.mapLoc s σ (LocDegZero.mapLoc g σ (c σ).val) = (c σ).val
      rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk,
        LocDegZero.mapLoc_mk, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
      have hadd : f (p0 m) + s (g m) = m := by
        funext j; refine Fin.cases ?_ ?_ j
        · change m 0 + 0 = m 0; simp
        · intro i; change 0 + m i.succ = m i.succ; simp
      change (simplexProd K σ ^ k) • ((simplexProd K σ ^ k) • (f (p0 m)) +
          (simplexProd K σ ^ k) • (s (g m))) =
        (simplexProd K σ ^ k * simplexProd K σ ^ k) • m
      rw [← smul_add, hadd, ← mul_smul]
    let Φ : CechH q (GradedSModule.pi Ms) →ₗ[K] CechH q M0 × CechH q Mtail :=
      (cechHMap p0 q).prod (cechHMap g q)
    let Ψ : CechH q M0 × CechH q Mtail →ₗ[K] CechH q (GradedSModule.pi Ms) :=
      (cechHMap f q).coprod (cechHMap s q)
    have hΨΦ : ∀ x : CechH q (GradedSModule.pi Ms), Ψ (Φ x) = x := by
      intro x
      cases q with
      | zero =>
        apply Subtype.ext
        exact hsplit 0 x.1
      | succ q' =>
        induction x using cechH_succ_ind with
        | h c =>
          change cechHMk (cechCocycleMap f (q' + 1) (cechCocycleMap p0 (q' + 1) c)) +
              cechHMk (cechCocycleMap s (q' + 1) (cechCocycleMap g (q' + 1) c)) = cechHMk c
          change cechHMk (cechCocycleMap f (q' + 1) (cechCocycleMap p0 (q' + 1) c) +
              cechCocycleMap s (q' + 1) (cechCocycleMap g (q' + 1) c)) = cechHMk c
          congr 1
          exact Subtype.ext (hsplit (q' + 1) c.1)
    have : Module.Finite K (CechH q M0) := hfin 0 q
    have : Module.Finite K (CechH q Mtail) := ih (fun j => Ms j.succ) q (fun j t => hfin j.succ t)
    exact Module.Finite.of_surjective Ψ (fun x => ⟨Φ x, hΨΦ x⟩)

/-- **Serre's Finiteness Theorem (Hartshorne III.5.2(a)):**
For every finitely generated `ℤ`-graded `PolyRing K N`-module `M` and every `q : ℕ`,
the Čech cohomology group `CechH q M` is finite-dimensional over `K`. -/
theorem serre_finiteness (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier]
    (q : ℕ) : Module.Finite K (CechH q M) := by
  have hdesc : ∀ d : ℕ, ∀ (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier],
      ∀ q, N + 1 - d ≤ q → Module.Finite K (CechH q M) := by
    intro d
    induction d with
    | zero =>
      intro M _ q hq
      have : Subsingleton (CechH q M) := cechH_subsingleton_of_gt M (by omega)
      exact finite_of_subsingleton
    | succ d ih =>
      intro M _ q hq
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
      have : Module.Finite (PolyRing K N) KM.carrier :=
        Module.Finite.iff_fg.mpr (hNoethF.noetherian _)
      have : Module.Finite K (CechH q F) :=
        cechH_pi_finite (fun j : Fin r => (GradedSModule.polyModule K N).twist (-deg j)) q
          (fun j t => cechH_poly_twist_finite K N t (-deg j))
      have : Module.Finite K (CechH (q + 1) KM) :=
        ih KM (q + 1) (by omega)
      exact cechH_finite_of_ses (GradedSHom.kerIncl φ) φ
        Subtype.val_injective hφ_surj
        (fun m => ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨⟨_, hm'⟩, heq⟩ => heq ▸ hm'⟩) q
  exact hdesc (N + 1) M q (by omega)

instance instModuleFiniteCechH (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier]
    (q : ℕ) : Module.Finite K (CechH q M) :=
  serre_finiteness M q

/-- Serre finiteness for every twist `M.twist n` of a finitely generated graded `S`-module `M`. -/
theorem serre_finiteness_twist (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier]
    (n : ℤ) (q : ℕ) : Module.Finite K (CechH q (M.twist n)) :=
  serre_finiteness (M.twist n) q

end CechHAlgebra

/-! ### Section 2: Finite-Dimensional Quasi-Isomorphic Subcomplex (`projSubschemeComplex`) & SES -/

section SubcomplexMachinery

variable {K : Type u} [Field K] {N : ℕ}

/-- A bounded cochain complex `0 → C^0 → C^1 → ... → C^N → 0` of (possibly infinite-dimensional)
`K`-vector spaces. -/
structure BoundedComplex (K : Type u) [Field K] (N : ℕ) where
  obj : Fin (N + 1) → Type u
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [moduleK : ∀ i, Module K (obj i)]
  diff : ∀ i : Fin N, obj i.castSucc →ₗ[K] obj i.succ
  diff_comp : ∀ (i : ℕ) (hi : i + 1 < N),
    (diff ⟨i + 1, hi⟩).comp (diff ⟨i, Nat.lt_of_succ_lt hi⟩) = 0

attribute [instance] BoundedComplex.addCommGroup BoundedComplex.moduleK

/-- A short exact sequence of bounded `K`-vector space complexes. -/
structure BoundedComplexSES {K : Type u} [Field K] {N : ℕ}
    (A B C : BoundedComplex K N) where
  f : ∀ i : Fin (N + 1), A.obj i →ₗ[K] B.obj i
  g : ∀ i : Fin (N + 1), B.obj i →ₗ[K] C.obj i
  f_inj : ∀ i, Function.Injective (f i)
  g_surj : ∀ i, Function.Surjective (g i)
  exact : ∀ i, LinearMap.range (f i) = LinearMap.ker (g i)
  comm_f : ∀ i : Fin N, (B.diff i).comp (f i.castSucc) = (f i.succ).comp (A.diff i)
  comm_g : ∀ i : Fin N, (C.diff i).comp (g i.castSucc) = (g i.succ).comp (B.diff i)

def bcCocycles (C : BoundedComplex K N) : ∀ i : Fin (N + 1), Submodule K (C.obj i) :=
  Fin.lastCases ⊤ (fun j => LinearMap.ker (C.diff j))

def bcCoboundaries (C : BoundedComplex K N) : ∀ i : Fin (N + 1), Submodule K (C.obj i) :=
  Fin.cases ⊥ (fun j => LinearMap.range (C.diff j))

lemma bcCocycles_last (C : BoundedComplex K N) : bcCocycles C (Fin.last N) = ⊤ :=
  Fin.lastCases_last

lemma bcCocycles_castSucc (C : BoundedComplex K N) (j : Fin N) :
    bcCocycles C j.castSucc = LinearMap.ker (C.diff j) :=
  Fin.lastCases_castSucc j

lemma bcCoboundaries_zero (C : BoundedComplex K N) : bcCoboundaries C 0 = ⊥ := rfl

lemma bcCoboundaries_succ (C : BoundedComplex K N) (j : Fin N) :
    bcCoboundaries C j.succ = LinearMap.range (C.diff j) := rfl

def bcCohom (C : BoundedComplex K N) (i : Fin (N + 1)) : Type u :=
  (bcCocycles C i) ⧸ ((bcCoboundaries C i).comap (bcCocycles C i).subtype)

instance (C : BoundedComplex K N) (i : Fin (N + 1)) : AddCommGroup (bcCohom C i) :=
  Submodule.Quotient.addCommGroup _

instance (C : BoundedComplex K N) (i : Fin (N + 1)) : Module K (bcCohom C i) :=
  Submodule.Quotient.module _

def bcCohomMk {C : BoundedComplex K N} {i : Fin (N + 1)} (x : bcCocycles C i) : bcCohom C i :=
  Submodule.Quotient.mk x

lemma bcCohomMk_eq_zero {C : BoundedComplex K N} {i : Fin (N + 1)} (x : bcCocycles C i) :
    bcCohomMk x = 0 ↔ x.1 ∈ bcCoboundaries C i :=
  Submodule.Quotient.mk_eq_zero _

lemma bcCohomMk_eq_mk {C : BoundedComplex K N} {i : Fin (N + 1)} (x y : bcCocycles C i) :
    bcCohomMk x = bcCohomMk y ↔ x.1 - y.1 ∈ bcCoboundaries C i :=
  Submodule.Quotient.eq _

@[elab_as_elim]
lemma bcCohom_ind {C : BoundedComplex K N} {i : Fin (N + 1)} {p : bcCohom C i → Prop}
    (h : ∀ x : bcCocycles C i, p (bcCohomMk x)) (y : bcCohom C i) : p y :=
  Submodule.Quotient.induction_on _ y h

/-- The standard Čech complex of `M : GradedSModule K N` as a `BoundedComplex K N`. -/
def cechBoundedComplex (M : GradedSModule K N) : BoundedComplex K N where
  obj i := CechCochain M i
  diff j := cechDiff M j
  diff_comp i _hi := cechDiff_comp_cechDiff M i

/-- Canonical `K`-linear isomorphism `bcCohom (cechBoundedComplex M) i ≃ₗ[K] CechH i M`. -/
def cechBoundedComplex_cohom_equiv (M : GradedSModule K N) (i : Fin (N + 1)) :
    bcCohom (cechBoundedComplex M) i ≃ₗ[K] CechH i M := by
  have hcoc : bcCocycles (cechBoundedComplex M) i = LinearMap.ker (cechDiff M i) := by
    refine Fin.lastCases ?_ ?_ i
    · rw [bcCocycles_last]
      change (⊤ : Submodule K (CechCochain M (Fin.last N))) = LinearMap.ker (cechDiff M (Fin.last N))
      symm
      rw [LinearMap.ker_eq_top]
      ext c σ
      have hempty : IsEmpty (Simplex N (N + 1)) := ⟨fun τ => by
        have h := Fintype.card_le_of_injective τ τ.injective
        simp only [Fintype.card_fin] at h; omega⟩
      exact hempty.elim σ
    · intro j
      rw [bcCocycles_castSucc]
      rfl
  cases hi : (i : ℕ) with
  | zero =>
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    have hbot : (bcCoboundaries (cechBoundedComplex M) 0).comap
        (bcCocycles (cechBoundedComplex M) 0).subtype = ⊥ := by
      rw [bcCoboundaries_zero, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr Subtype.val_injective]
    let e1 : bcCohom (cechBoundedComplex M) 0 ≃ₗ[K] bcCocycles (cechBoundedComplex M) 0 :=
      Submodule.quotEquivOfEqBot _ hbot
    exact e1.trans (LinearEquiv.ofEq _ _ hcoc)
  | succ q' =>
    have hlt : q' < N := by omega
    have hi_eq : i = (⟨q', hlt⟩ : Fin N).succ := Fin.ext (by simp [hi])
    subst hi_eq
    have hcob : bcCoboundaries (cechBoundedComplex M) (⟨q', hlt⟩ : Fin N).succ =
        LinearMap.range (cechDiff M q') := by
      rw [bcCoboundaries_succ]; rfl
    let eZ : bcCocycles (cechBoundedComplex M) (⟨q', hlt⟩ : Fin N).succ ≃ₗ[K]
        LinearMap.ker (cechDiff M (q' + 1)) :=
      LinearEquiv.ofEq _ _ hcoc
    exact Submodule.Quotient.equiv _ _ eZ (by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eZ, hcob]
      constructor
      · rintro ⟨⟨y, hy⟩, hyb, hyx⟩
        have hxy : y = x := congrArg Subtype.val hyx
        rwa [← hxy]
      · intro hxb
        refine ⟨⟨x, hcoc.symm ▸ hx⟩, hxb, rfl⟩)

/-- Given a finite-dimensional subcomplex `U : ∀ i, Submodule K (C.obj i)` of `C : BoundedComplex K N`,
build the induced `BoundedFDComplex K N`. -/
def subcomplexToFD (C : BoundedComplex K N)
    (U : ∀ i : Fin (N + 1), Submodule K (C.obj i))
    [∀ i, Module.Finite K (U i)]
    (hclosed : ∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ) :
    BoundedFDComplex K N where
  obj i := U i
  diff j := {
    toFun := fun x => ⟨C.diff j x.1, hclosed j ⟨x.1, x.2, rfl⟩⟩
    map_add' := fun x y => Subtype.ext (map_add (C.diff j) x.1 y.1)
    map_smul' := fun a x => Subtype.ext (map_smul (C.diff j) a x.1)
  }
  diff_comp i hi := by
    ext x
    have h := LinearMap.ext_iff.mp (C.diff_comp i hi) x.1
    simpa [LinearMap.comp_apply] using h

/-- Inclusion map on cohomology `cohom (subcomplexToFD C U hclosed) i →ₗ[K] bcCohom C i`. -/
def subcomplexCohomIncl (C : BoundedComplex K N)
    (U : ∀ i : Fin (N + 1), Submodule K (C.obj i))
    [∀ i, Module.Finite K (U i)]
    (hclosed : ∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ)
    (i : Fin (N + 1)) :
    cohom (subcomplexToFD C U hclosed) i →ₗ[K] bcCohom C i :=
  let D := subcomplexToFD C U hclosed
  let fZ : cocycles D i →ₗ[K] bcCocycles C i := {
    toFun := fun x => ⟨x.1.1, by
      refine Fin.lastCases ?_ ?_ i x
      · intro _; rw [bcCocycles_last]; trivial
      · intro j x
        rw [bcCocycles_castSucc]
        let xv : D.obj j.castSucc := x.1
        have hx : xv ∈ cocycles D j.castSucc := x.2
        rw [cocycles_castSucc] at hx
        exact congrArg Subtype.val hx⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  Submodule.liftQ ((coboundaries D i).comap (cocycles D i).subtype)
    (((bcCoboundaries C i).comap (bcCocycles C i).subtype).mkQ.comp fZ)
    (fun x hx => by
      change bcCohomMk (fZ x) = 0
      rw [bcCohomMk_eq_zero]
      change x.1.1 ∈ bcCoboundaries C i
      have hxb : x.1 ∈ coboundaries D i := hx
      refine Fin.cases ?_ ?_ i x.1 hxb
      · intro u hu
        rw [coboundaries_zero] at hu
        rw [bcCoboundaries_zero]
        have h0 : u = 0 := (Submodule.mem_bot K).mp hu
        change u.1 = 0
        rw [h0]; rfl
      · intro j u hu
        rw [coboundaries_succ] at hu
        rw [bcCoboundaries_succ]
        rcases hu with ⟨y, hy⟩
        exact ⟨y.1, congrArg Subtype.val hy⟩)

lemma subcomplexCohomIncl_bijective (C : BoundedComplex K N)
    (U : ∀ i : Fin (N + 1), Submodule K (C.obj i))
    [∀ i, Module.Finite K (U i)]
    (hclosed : ∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ)
    (i : Fin (N + 1))
    (hsurj_Z : ∀ z : bcCocycles C i, ∃ u : U i, u.1 ∈ bcCocycles C i ∧ z.1 - u.1 ∈ bcCoboundaries C i)
    (hinj_B : ∀ (j : Fin N), j.succ = i →
      (U j.succ) ⊓ LinearMap.range (C.diff j) ≤ (U j.castSucc).map (C.diff j)) :
    Function.Bijective (subcomplexCohomIncl C U hclosed i) := by
  let D := subcomplexToFD C U hclosed
  constructor
  · -- Injective
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    induction y using cohom_ind with
    | h x =>
      rw [Submodule.mem_bot, cohomMk_eq_zero]
      change bcCohomMk _ = 0 at hy
      rw [bcCohomMk_eq_zero] at hy
      refine Fin.cases ?_ ?_ i x hy hinj_B
      · intro x hy _
        rw [bcCoboundaries_zero] at hy
        rw [coboundaries_zero]
        exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp hy))
      · intro j x hy hinj_j
        rw [bcCoboundaries_succ] at hy
        rw [coboundaries_succ]
        have hmem : x.1.1 ∈ (U j.succ) ⊓ LinearMap.range (C.diff j) := ⟨x.1.2, hy⟩
        rcases hinj_j j rfl hmem with ⟨u, hu, hdu⟩
        exact ⟨⟨u, hu⟩, Subtype.ext hdu⟩
  · -- Surjective
    intro y
    induction y using bcCohom_ind with
    | h z =>
      rcases hsurj_Z z with ⟨u, hu_coc, hdiff⟩
      have huD : u ∈ cocycles D i := by
        refine Fin.lastCases ?_ ?_ i u hu_coc
        · intro _ _; rw [cocycles_last]; trivial
        · intro j u hu_coc
          rw [bcCocycles_castSucc] at hu_coc
          rw [cocycles_castSucc]
          exact Subtype.ext hu_coc
      refine ⟨cohomMk ⟨u, huD⟩, ?_⟩
      change bcCohomMk ⟨u.1, hu_coc⟩ = bcCohomMk z
      rw [bcCohomMk_eq_mk]
      have hneg := (bcCoboundaries C i).neg_mem hdiff
      simpa using hneg

/-- Helper: given a finite-dimensional submodule `W ≤ LinearMap.range φ`, there exists a
finite-dimensional submodule `V ≤ dom` such that `V.map φ = W`. -/
lemma exists_fd_preimage {E F : Type u} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (φ : E →ₗ[K] F) (W : Submodule K F)
    [Module.Finite K W] (hW : W ≤ LinearMap.range φ) :
    ∃ V : Submodule K E, Module.Finite K V ∧ V.map φ = W := by
  classical
  rcases Module.Finite.exists_fin (R := K) (M := W) with ⟨n, v, hv⟩
  have hpre : ∀ i : Fin n, ∃ e : E, φ e = (v i).1 := fun i => hW (v i).2
  choose e he using hpre
  let V : Submodule K E := Submodule.span K (Set.range e)
  refine ⟨V, Module.Finite.span_of_finite K (Set.finite_range e), ?_⟩
  rw [Submodule.map_span, ← Set.range_comp]
  have hcomp : φ ∘ e = fun i => (v i).1 := funext he
  rw [hcomp]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  · intro x hx
    have hx' : (⟨x, hx⟩ : W) ∈ Submodule.span K (Set.range v) := by rw [hv]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    rcases hx' with ⟨c, hc⟩
    have hval : ∑ i : Fin n, c i • (v i).1 = x := by
      have h1 := congrArg Subtype.val hc
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    rw [← hval]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Helper: given finite-dimensional `bcCohom C i`, there exists a finite-dimensional submodule
`W ≤ bcCocycles C i` (viewed inside `C.obj i`) that surjects onto `bcCohom C i`. -/
lemma exists_fd_cocycle_span (C : BoundedComplex K N) (i : Fin (N + 1))
    [Module.Finite K (bcCohom C i)] :
    ∃ W : Submodule K (C.obj i), Module.Finite K W ∧ W ≤ bcCocycles C i ∧
      ∀ z : bcCocycles C i, ∃ u : W, u.1 ∈ bcCocycles C i ∧ z.1 - u.1 ∈ bcCoboundaries C i := by
  classical
  rcases Module.Finite.exists_fin (R := K) (M := bcCohom C i) with ⟨n, v, hv⟩
  have hlift : ∀ j : Fin n, ∃ z : bcCocycles C i, bcCohomMk z = v j :=
    fun j => Submodule.Quotient.mk_surjective _ (v j)
  choose z hz using hlift
  let W : Submodule K (C.obj i) := Submodule.span K (Set.range fun j => (z j).1)
  have hW_le : W ≤ bcCocycles C i := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (z j).2
  refine ⟨W, Module.Finite.span_of_finite K (Set.finite_range _), hW_le, fun y => ?_⟩
  have hy : bcCohomMk y ∈ Submodule.span K (Set.range v) := by rw [hv]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hy
  rcases hy with ⟨c, hc⟩
  let u : C.obj i := ∑ j : Fin n, c j • (z j).1
  have huW : u ∈ W := Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  have hu_coc : u ∈ bcCocycles C i := hW_le huW
  refine ⟨⟨u, huW⟩, hu_coc, ?_⟩
  have hmk : bcCohomMk y = bcCohomMk ⟨u, hu_coc⟩ := by
    rw [← hc]
    have h1 : ∀ j : Fin n, v j = bcCohomMk (z j) := fun j => (hz j).symm
    simp_rw [h1]
    let mkQ := ((bcCoboundaries C i).comap (bcCocycles C i).subtype).mkQ
    have hsum : ∑ j : Fin n, c j • mkQ (z j) = mkQ (∑ j : Fin n, c j • z j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_smul mkQ (c j) (z j)).symm
    change ∑ j : Fin n, c j • mkQ (z j) = mkQ ⟨u, hu_coc⟩
    rw [hsum]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  exact (bcCohomMk_eq_mk y ⟨u, hu_coc⟩).mp hmk

/-- **Existence of a Finite-Dimensional Quasi-Isomorphic Subcomplex (`exists_fd_quasiIso_subcomplex`):**
For any `BoundedComplex K N` with finite-dimensional cohomology in all degrees, there exists a
finite-dimensional subcomplex `C₀ : BoundedFDComplex K N` whose cohomology is canonically
isomorphic to `bcCohom C i` for every `i : Fin (N + 1)`. -/
theorem exists_fd_quasiIso_subcomplex (C : BoundedComplex K N)
    [∀ i : Fin (N + 1), Module.Finite K (bcCohom C i)] :
    ∃ (U : ∀ i : Fin (N + 1), Submodule K (C.obj i))
      (_ : ∀ i, Module.Finite K (U i))
      (hclosed : ∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ),
      ∀ i : Fin (N + 1), Function.Bijective (subcomplexCohomIncl C U hclosed i) := by
  classical
  have hW : ∀ i : Fin (N + 1), ∃ W : Submodule K (C.obj i), Module.Finite K W ∧ W ≤ bcCocycles C i ∧
      ∀ z : bcCocycles C i, ∃ u : W, u.1 ∈ bcCocycles C i ∧ z.1 - u.1 ∈ bcCoboundaries C i :=
    fun i => exists_fd_cocycle_span C i
  choose W hW_fin hW_coc hW_surj using hW
  have hbuild : ∀ k : ℕ, k ≤ N →
      ∃ (U : ∀ i : Fin (N + 1), Submodule K (C.obj i)),
        (∀ i, Module.Finite K (U i)) ∧
        (∀ i, W i ≤ U i) ∧
        (∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ) ∧
        (∀ j : Fin N, N - k ≤ j.val →
          (U j.succ) ⊓ LinearMap.range (C.diff j) ≤ (U j.castSucc).map (C.diff j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨W, hW_fin, fun _ => le_rfl, fun j => ?_, fun j hj => by omega⟩
      rintro _ ⟨x, hx, rfl⟩
      have h0 : C.diff j x = 0 := by
        have hcoc := hW_coc j.castSucc hx
        rw [bcCocycles_castSucc] at hcoc
        exact hcoc
      rw [h0]
      exact (W j.succ).zero_mem
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨U, hU_fin, hWU, hU_closed, hU_inj⟩
      have hj0_lt : N - (k + 1) < N := by omega
      let j₀ : Fin N := ⟨N - (k + 1), hj0_lt⟩
      have : Module.Finite K (U j₀.succ) := hU_fin j₀.succ
      let B₀ : Submodule K (C.obj j₀.succ) := (U j₀.succ) ⊓ LinearMap.range (C.diff j₀)
      have : Module.Finite K B₀ :=
        Module.Finite.of_injective
          ({ toFun := fun x => (⟨x.1, x.2.1⟩ : U j₀.succ)
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : B₀ →ₗ[K] U j₀.succ)
          (fun a b h => Subtype.ext (congrArg (Subtype.val : U j₀.succ → _) h))
      rcases exists_fd_preimage (C.diff j₀) B₀ inf_le_right with ⟨V, hV_fin, hV_map⟩
      let U' : ∀ i : Fin (N + 1), Submodule K (C.obj i) := fun i =>
        if h : i = j₀.castSucc then h ▸ (U j₀.castSucc ⊔ V) else U i
      have hU'_at : U' j₀.castSucc = U j₀.castSucc ⊔ V := by simp [U']
      have hU'_ne : ∀ i, i ≠ j₀.castSucc → U' i = U i := fun i hi => by simp [U', hi]
      have hU'_fin : ∀ i, Module.Finite K (U' i) := by
        intro i
        by_cases hi : i = j₀.castSucc
        · subst hi; rw [hU'_at]
          have := hU_fin j₀.castSucc; have := hV_fin
          exact Module.Finite.of_surjective
            ((U j₀.castSucc).subtype.coprod V.subtype |>.codRestrict (U j₀.castSucc ⊔ V)
              (fun p => Submodule.add_mem_sup p.1.2 p.2.2))
            (fun ⟨x, hx⟩ => by
              rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
        · rw [hU'_ne i hi]; exact hU_fin i
      have hU_le_U' : ∀ i, U i ≤ U' i := by
        intro i
        by_cases hi : i = j₀.castSucc
        · subst hi; rw [hU'_at]; exact le_sup_left
        · rw [hU'_ne i hi]
      refine ⟨U', hU'_fin, fun i => le_trans (hWU i) (hU_le_U' i), ?_, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          have hne : j₀.succ ≠ j₀.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this
          rw [hU'_at, hU'_ne j₀.succ hne, Submodule.map_sup, hV_map]
          exact sup_le (hU_closed j₀) inf_le_left
        · have hne : j.castSucc ≠ j₀.castSucc := fun h =>
            hj (Fin.ext (by simpa using congrArg Fin.val h))
          rw [hU'_ne j.castSucc hne]
          exact le_trans (hU_closed j) (hU_le_U' j.succ)
      · intro j hj
        by_cases hjeq : j = j₀
        · subst hjeq
          have hne : j₀.succ ≠ j₀.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this
          rw [hU'_ne j₀.succ hne, hU'_at, Submodule.map_sup, hV_map]
          exact le_sup_right
        · have hgt : N - k ≤ j.val := by
            have hne_val : j.val ≠ N - (k + 1) := fun h => hjeq (Fin.ext h)
            omega
          have hne_succ : j.succ ≠ j₀.castSucc := fun h => by
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc, j₀] at hv
            omega
          rw [hU'_ne j.succ hne_succ]
          exact le_trans (hU_inj j hgt) (Submodule.map_mono (hU_le_U' j.castSucc))
  rcases hbuild N le_rfl with ⟨U, hU_fin, hWU, hU_closed, hU_inj⟩
  refine ⟨U, hU_fin, hU_closed, fun i => ?_⟩
  apply subcomplexCohomIncl_bijective C U hU_closed i
  · intro z
    rcases hW_surj i z with ⟨u, hu_coc, hdiff⟩
    exact ⟨⟨u.1, hWU i u.2⟩, hu_coc, hdiff⟩
  · intro j _
    exact hU_inj j (by omega)

/-- **Required Definition 1 (`projSubschemeComplex`):**
For any finitely generated `ℤ`-graded `PolyRing K N`-module `M`, a finite-dimensional
quasi-isomorphic subcomplex `BoundedFDComplex K N` computing `CechH q M` for all `0 ≤ q ≤ N`. -/
def projSubschemeComplex (M : GradedSModule K N) [Module.Finite (PolyRing K N) M.carrier] :
    BoundedFDComplex K N :=
  have : ∀ i : Fin (N + 1), Module.Finite K (bcCohom (cechBoundedComplex M) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M i).symm
  let h := exists_fd_quasiIso_subcomplex (cechBoundedComplex M)
  letI : ∀ i, Module.Finite K (h.choose i) := h.choose_spec.choose
  subcomplexToFD (cechBoundedComplex M) h.choose h.choose_spec.choose_spec.choose

/-- `projSubschemeComplex M` computes `CechH i M` for all `i : Fin (N + 1)`. -/
def projSubschemeComplex_cohom_equiv (M : GradedSModule K N)
    [Module.Finite (PolyRing K N) M.carrier] (i : Fin (N + 1)) :
    cohom (projSubschemeComplex M) i ≃ₗ[K] CechH i M :=
  have : ∀ t : Fin (N + 1), Module.Finite K (bcCohom (cechBoundedComplex M) t) := fun t =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M t).symm
  let h := exists_fd_quasiIso_subcomplex (cechBoundedComplex M)
  letI : ∀ t, Module.Finite K (h.choose t) := h.choose_spec.choose
  let e1 : cohom (projSubschemeComplex M) i ≃ₗ[K] bcCohom (cechBoundedComplex M) i :=
    LinearEquiv.ofBijective
      (subcomplexCohomIncl (cechBoundedComplex M) h.choose h.choose_spec.choose_spec.choose i)
      (h.choose_spec.choose_spec.choose_spec i)
  e1.trans (cechBoundedComplex_cohom_equiv M i)

/-- Specialization of `projSubschemeComplex` to a homogeneous ideal `I ⊆ PolyRing K N` and twist `n`. -/
def projIdealComplex (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℤ) :
    BoundedFDComplex K N :=
  have : Module.Finite (PolyRing K N) (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
    Module.Finite.quotient (PolyRing K N) I
  projSubschemeComplex ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n)

/-- `projIdealComplex I hI n` computes `CechH i ((S ⧸ I)(n))` for all `i : Fin (N + 1)`. -/
def projIdealComplex_cohom_equiv (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℤ) (i : Fin (N + 1)) :
    cohom (projIdealComplex I hI n) i ≃ₗ[K]
      CechH i ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n) :=
  have : Module.Finite (PolyRing K N) (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
    Module.Finite.quotient (PolyRing K N) I
  projSubschemeComplex_cohom_equiv ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n) i

/-! #### Finite-Dimensional Quasi-Isomorphic Subcomplex of a Short Exact Sequence -/

lemma mem_bcCocycles_of_eq {B : BoundedComplex K N} {i₁ i₂ : Fin (N + 1)} (h : i₁ = i₂)
    (x : B.obj i₁) (hx : (h ▸ x) ∈ bcCocycles B i₂) : x ∈ bcCocycles B i₁ := by
  subst h; exact hx

lemma mem_bcCocycles_of_eq_last {B : BoundedComplex K N} {i : Fin (N + 1)} (h : i = Fin.last N)
    (x : B.obj i) : x ∈ bcCocycles B i := by
  subst h; rw [bcCocycles_last]; trivial

lemma mem_bcCoboundaries_map_g {A B C : BoundedComplex K N} (ses : BoundedComplexSES A B C)
    {i : Fin (N + 1)} {b : B.obj i} (hb : b ∈ bcCoboundaries B i) :
    ses.g i b ∈ bcCoboundaries C i := by
  refine Fin.cases ?_ ?_ i b hb
  · intro b hb
    rw [bcCoboundaries_zero] at hb ⊢
    rw [(Submodule.mem_bot K).mp hb, map_zero]
    exact Submodule.zero_mem _
  · intro j b hb
    rw [bcCoboundaries_succ] at hb ⊢
    rcases hb with ⟨b_prev, hb_prev⟩
    refine ⟨ses.g j.castSucc b_prev, ?_⟩
    have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b_prev
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hb_prev]

/-- Helper: `B.diff j x` is always a cocycle in `bcCocycles B j.succ`. -/
lemma diff_mem_bcCocycles (B : BoundedComplex K N) (j : Fin N) (x : B.obj j.castSucc) :
    B.diff j x ∈ bcCocycles B j.succ := by
  by_cases hlt : j.val + 1 < N
  · let j1 : Fin N := ⟨j.val + 1, hlt⟩
    have hj1 : j.succ = j1.castSucc := Fin.ext rfl
    apply mem_bcCocycles_of_eq hj1
    rw [bcCocycles_castSucc]
    have hdd := LinearMap.ext_iff.mp (B.diff_comp j.val hlt) x
    simpa [LinearMap.comp_apply, j1] using hdd
  · exact mem_bcCocycles_of_eq_last (Fin.ext (by simp [Fin.last]; omega)) _

/-- Helper: if `u ∈ U i` and `u ∈ bcCocycles C i`, then `⟨u, hu⟩ ∈ cocycles (subcomplexToFD C U hclosed) i`. -/
lemma mem_cocycles_subcomplex (C : BoundedComplex K N)
    (U : ∀ i : Fin (N + 1), Submodule K (C.obj i))
    [∀ i, Module.Finite K (U i)]
    (hclosed : ∀ j : Fin N, (U j.castSucc).map (C.diff j) ≤ U j.succ)
    (i : Fin (N + 1)) (u : U i) (hu : u.1 ∈ bcCocycles C i) :
    u ∈ cocycles (subcomplexToFD C U hclosed) i := by
  refine Fin.lastCases ?_ ?_ i u hu
  · intro _ _; rw [cocycles_last]; trivial
  · intro j u hu
    rw [bcCocycles_castSucc] at hu
    rw [cocycles_castSucc]
    exact Subtype.ext hu

/-- Direct diagram-chase proof that if `A₀ ↪ A` and `B₀ ↪ B` are quasi-isomorphisms in a SES of
subcomplexes `0 → A₀ → B₀ → C₀ → 0` inside `0 → A → B → C → 0` (with `A₀ = f⁻¹(B₀)` and
`C₀ = g(B₀)`), then `C₀ ↪ C` is ALSO a quasi-isomorphism! -/
lemma subcomplexCohomIncl_C_bijective {A B C : BoundedComplex K N}
    (ses : BoundedComplexSES A B C)
    (UB : ∀ i : Fin (N + 1), Submodule K (B.obj i))
    [∀ i, Module.Finite K (UB i)]
    (hUB_closed : ∀ j : Fin N, (UB j.castSucc).map (B.diff j) ≤ UB j.succ)
    (hUA_fin : ∀ i, Module.Finite K ((UB i).comap (ses.f i)))
    (hUC_fin : ∀ i, Module.Finite K ((UB i).map (ses.g i)))
    (hUA_closed : ∀ j : Fin N,
      (((UB j.castSucc).comap (ses.f j.castSucc)).map (A.diff j)) ≤
        (UB j.succ).comap (ses.f j.succ))
    (hUC_closed : ∀ j : Fin N,
      (((UB j.castSucc).map (ses.g j.castSucc)).map (C.diff j)) ≤
        (UB j.succ).map (ses.g j.succ))
    (hA_bij : ∀ i : Fin (N + 1),
      Function.Bijective (subcomplexCohomIncl A (fun t => (UB t).comap (ses.f t)) hUA_closed i))
    (hB_bij : ∀ i : Fin (N + 1),
      Function.Bijective (subcomplexCohomIncl B UB hUB_closed i))
    (i : Fin (N + 1)) :
    Function.Bijective (subcomplexCohomIncl C (fun t => (UB t).map (ses.g t)) hUC_closed i) := by
  let UA := fun t => (UB t).comap (ses.f t)
  let UC := fun t => (UB t).map (ses.g t)
  let A₀ := subcomplexToFD A UA hUA_closed
  let B₀ := subcomplexToFD B UB hUB_closed
  let C₀ := subcomplexToFD C UC hUC_closed
  have hf_coc : ∀ (t : Fin (N + 1)) (a : A.obj t),
      ses.f t a ∈ bcCocycles B t → a ∈ bcCocycles A t := by
    intro t a hfa
    refine Fin.lastCases ?_ ?_ t a hfa
    · intro _ _; rw [bcCocycles_last]; trivial
    · intro j a hfa
      rw [bcCocycles_castSucc] at hfa ⊢
      apply ses.f_inj j.succ
      have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, hfa, map_zero]
  have hf_maps_coc : ∀ (t : Fin (N + 1)) (a : A.obj t),
      a ∈ bcCocycles A t → ses.f t a ∈ bcCocycles B t := by
    intro t a ha
    refine Fin.lastCases ?_ ?_ t a ha
    · intro _ _; rw [bcCocycles_last]; trivial
    · intro j a ha
      rw [bcCocycles_castSucc] at ha ⊢
      have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
      simp only [LinearMap.comp_apply] at hcomm
      change B.diff j (ses.f j.castSucc a) = 0
      rw [hcomm, ha, map_zero]
  constructor
  · -- Injectivity of H^i(C₀) → H^i(C)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    induction y using cohom_ind with
    | h c₀ =>
      rw [Submodule.mem_bot, cohomMk_eq_zero]
      change bcCohomMk _ = 0 at hy
      rw [bcCohomMk_eq_zero] at hy
      rcases c₀.1.2 with ⟨b₀, hb₀, hgb₀⟩
      refine Fin.cases ?_ ?_ i c₀ hy b₀ hb₀ hgb₀
      · intro c₀ hy _ _ _
        rw [bcCoboundaries_zero] at hy
        rw [coboundaries_zero]
        exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp hy))
      · intro j c₀ hy b₀ hb₀ hgb₀
        rw [bcCoboundaries_succ] at hy
        rw [coboundaries_succ]
        rcases hy with ⟨c_prev, hc_prev⟩
        rcases ses.g_surj j.castSucc c_prev with ⟨b_prev, hgb_prev⟩
        have hc_prev' : C.diff j c_prev = c₀.1.1 := hc_prev
        have hker : b₀ - B.diff j b_prev ∈ LinearMap.ker (ses.g j.succ) := by
          change ses.g j.succ (b₀ - B.diff j b_prev) = 0
          rw [map_sub, hgb₀]
          have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b_prev
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm, hgb_prev, hc_prev', sub_self]
        rw [← ses.exact j.succ] at hker
        rcases hker with ⟨a, ha⟩
        by_cases hlt : j.val + 1 < N
        · let j1 : Fin N := ⟨j.val + 1, hlt⟩
          have hj1_cast : j1.castSucc = j.succ := Fin.ext rfl
          have hgb0_diff : ses.g j1.succ (B.diff j1 (hj1_cast ▸ b₀)) = 0 := by
            have hcomm := LinearMap.ext_iff.mp (ses.comm_g j1) (hj1_cast ▸ b₀)
            simp only [LinearMap.comp_apply] at hcomm
            rw [← hcomm]
            have h1 : C.diff j1 (hj1_cast ▸ c₀.1.1) = 0 := by
              let cv : C₀.obj j1.castSucc := hj1_cast ▸ c₀.1
              have hc0_coc : cv ∈ cocycles C₀ j1.castSucc := by cases hj1_cast; exact c₀.2
              rw [cocycles_castSucc] at hc0_coc
              exact congrArg Subtype.val hc0_coc
            have h2 : ses.g j1.castSucc (hj1_cast ▸ b₀) = hj1_cast ▸ c₀.1.1 := by
              cases hj1_cast; exact hgb₀
            rw [h2, h1]
          have hmem_f : B.diff j1 (hj1_cast ▸ b₀) ∈ LinearMap.range (ses.f j1.succ) := by
            rw [ses.exact j1.succ]; exact hgb0_diff
          rcases hmem_f with ⟨a1, ha1⟩
          have ha1_UA : a1 ∈ UA j1.succ := by
            change ses.f j1.succ a1 ∈ UB j1.succ
            rw [ha1]
            exact hUB_closed j1 ⟨hj1_cast ▸ b₀, by cases hj1_cast; exact hb₀, rfl⟩
          have ha1_eq_da : A.diff j1 (hj1_cast ▸ a) = a1 := by
            apply ses.f_inj j1.succ
            have hcomm := LinearMap.ext_iff.mp (ses.comm_f j1) (hj1_cast ▸ a)
            simp only [LinearMap.comp_apply] at hcomm
            rw [← hcomm, ha1]
            have hfa : ses.f j1.castSucc (hj1_cast ▸ a) = hj1_cast ▸ (b₀ - B.diff j b_prev) := by
              cases hj1_cast; exact ha
            rw [hfa]
            have hdd := LinearMap.ext_iff.mp (B.diff_comp j.val hlt) b_prev
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
            have hsub : B.diff j1 (hj1_cast ▸ (b₀ - B.diff j b_prev)) =
                B.diff j1 (hj1_cast ▸ b₀) - B.diff j1 (hj1_cast ▸ B.diff j b_prev) := by
              cases hj1_cast; exact map_sub (B.diff j1) b₀ (B.diff j b_prev)
            rw [hsub]
            have hzero : B.diff j1 (hj1_cast ▸ B.diff j b_prev) = 0 := by
              simpa [j1] using hdd
            rw [hzero, sub_zero]
          have ha1_cocA : a1 ∈ bcCocycles A j1.succ := by
            rw [← ha1_eq_da]
            exact diff_mem_bcCocycles A j1 (hj1_cast ▸ a)
          have ha1_cocA₀ : (⟨a1, ha1_UA⟩ : UA j1.succ) ∈ cocycles A₀ j1.succ :=
            mem_cocycles_subcomplex A UA hUA_closed j1.succ ⟨a1, ha1_UA⟩ ha1_cocA
          have ha1_zero_H : subcomplexCohomIncl A UA hUA_closed j1.succ
              (cohomMk ⟨⟨a1, ha1_UA⟩, ha1_cocA₀⟩) = 0 := by
            change bcCohomMk ⟨a1, ha1_cocA⟩ = 0
            rw [bcCohomMk_eq_zero, bcCoboundaries_succ]
            exact ⟨hj1_cast ▸ a, ha1_eq_da⟩
          have ha1_zero_H0 : cohomMk (D := A₀) ⟨⟨a1, ha1_UA⟩, ha1_cocA₀⟩ = 0 :=
            (hA_bij j1.succ).1 (ha1_zero_H.trans (map_zero _).symm)
          rw [cohomMk_eq_zero, coboundaries_succ] at ha1_zero_H0
          rcases ha1_zero_H0 with ⟨a₀, ha₀⟩
          let b₁ : B.obj j.succ := b₀ - ses.f j.succ (hj1_cast ▸ a₀.1)
          have hb₁_UB : b₁ ∈ UB j.succ := by
            refine (UB j.succ).sub_mem hb₀ ?_
            have h1 : ses.f j1.castSucc a₀.1 ∈ UB j1.castSucc := a₀.2
            cases hj1_cast; exact h1
          have hb₁_cocB : b₁ ∈ bcCocycles B j.succ := by
            apply mem_bcCocycles_of_eq hj1_cast.symm
            rw [bcCocycles_castSucc]
            have hcomm := LinearMap.ext_iff.mp (ses.comm_f j1) a₀.1
            simp only [LinearMap.comp_apply] at hcomm
            have ha₀_val : A.diff j1 a₀.1 = a1 := congrArg Subtype.val ha₀
            have h1 : B.diff j1 (hj1_cast.symm ▸ b₁) =
                B.diff j1 (hj1_cast.symm ▸ b₀) - B.diff j1 (ses.f j1.castSucc a₀.1) := by
              cases hj1_cast; exact map_sub (B.diff j1) b₀ (ses.f j1.castSucc a₀.1)
            change B.diff j1 (hj1_cast.symm ▸ b₁) = 0
            rw [h1, hcomm, ha₀_val, ha1, sub_self]
          have hb₁_cocB₀ : (⟨b₁, hb₁_UB⟩ : UB j.succ) ∈ cocycles B₀ j.succ :=
            mem_cocycles_subcomplex B UB hUB_closed j.succ ⟨b₁, hb₁_UB⟩ hb₁_cocB
          have hdiff_a_coc : a - (hj1_cast ▸ a₀.1) ∈ bcCocycles A j.succ := by
            apply mem_bcCocycles_of_eq hj1_cast.symm
            rw [bcCocycles_castSucc]
            have ha₀_val : A.diff j1 a₀.1 = a1 := congrArg Subtype.val ha₀
            have h1 : A.diff j1 (hj1_cast.symm ▸ (a - (hj1_cast ▸ a₀.1))) =
                A.diff j1 (hj1_cast.symm ▸ a) - A.diff j1 a₀.1 := by
              cases hj1_cast; exact map_sub (A.diff j1) a a₀.1
            change A.diff j1 (hj1_cast.symm ▸ (a - (hj1_cast ▸ a₀.1))) = 0
            rw [h1, ha1_eq_da, ha₀_val, sub_self]
          rcases (hA_bij j.succ).2 (bcCohomMk ⟨a - (hj1_cast ▸ a₀.1), hdiff_a_coc⟩) with ⟨yA, hyA⟩
          refine cohom_ind (fun a₂ ha₂ => ?_) yA hyA
          change bcCohomMk ⟨a₂.1.1, _⟩ = bcCohomMk ⟨a - (hj1_cast ▸ a₀.1), hdiff_a_coc⟩ at ha₂
          rw [bcCohomMk_eq_mk, bcCoboundaries_succ] at ha₂
          rcases ha₂ with ⟨a_prev, ha_prev⟩
          let b₂ : B.obj j.succ := b₁ - ses.f j.succ a₂.1.1
          have hb₂_UB : b₂ ∈ UB j.succ := (UB j.succ).sub_mem hb₁_UB a₂.1.2
          have hfa₂_cocB : ses.f j.succ a₂.1.1 ∈ bcCocycles B j.succ := by
            apply mem_bcCocycles_of_eq hj1_cast.symm
            rw [bcCocycles_castSucc]
            have hcomm := LinearMap.ext_iff.mp (ses.comm_f j1) (hj1_cast.symm ▸ a₂.1.1)
            simp only [LinearMap.comp_apply] at hcomm
            have h0 : A.diff j1 (hj1_cast.symm ▸ a₂.1.1) = 0 := by
              let av : A₀.obj j1.castSucc := hj1_cast.symm ▸ a₂.1
              have ha₂_c : av ∈ cocycles A₀ j1.castSucc := by cases hj1_cast; exact a₂.2
              rw [cocycles_castSucc] at ha₂_c
              exact congrArg Subtype.val ha₂_c
            have h1 : ses.f j1.castSucc (hj1_cast.symm ▸ a₂.1.1) =
                hj1_cast.symm ▸ ses.f j.succ a₂.1.1 := by
              cases hj1_cast; rfl
            change B.diff j1 (hj1_cast.symm ▸ ses.f j.succ a₂.1.1) = 0
            rw [← h1, hcomm, h0, map_zero]
          have hb₂_cocB : b₂ ∈ bcCocycles B j.succ := (bcCocycles B j.succ).sub_mem hb₁_cocB hfa₂_cocB
          have hb₂_cocB₀ : (⟨b₂, hb₂_UB⟩ : UB j.succ) ∈ cocycles B₀ j.succ :=
            mem_cocycles_subcomplex B UB hUB_closed j.succ ⟨b₂, hb₂_UB⟩ hb₂_cocB
          have hb₂_cobB : b₂ ∈ bcCoboundaries B j.succ := by
            rw [bcCoboundaries_succ]
            refine ⟨b_prev - ses.f j.castSucc a_prev, ?_⟩
            rw [map_sub]
            have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a_prev
            simp only [LinearMap.comp_apply] at hcomm
            rw [hcomm, ha_prev, map_sub, map_sub]
            have hfa_eq : ses.f j.succ a = b₀ - B.diff j b_prev := ha
            simp only [b₂, b₁]
            rw [hfa_eq]
            abel
          have hb₂_zero_H : subcomplexCohomIncl B UB hUB_closed j.succ
              (cohomMk ⟨⟨b₂, hb₂_UB⟩, hb₂_cocB₀⟩) = 0 := by
            change bcCohomMk ⟨b₂, hb₂_cocB⟩ = 0
            rw [bcCohomMk_eq_zero]; exact hb₂_cobB
          have hb₂_zero_H0 : cohomMk (D := B₀) ⟨⟨b₂, hb₂_UB⟩, hb₂_cocB₀⟩ = 0 :=
            (hB_bij j.succ).1 (hb₂_zero_H.trans (map_zero _).symm)
          rw [cohomMk_eq_zero, coboundaries_succ] at hb₂_zero_H0
          rcases hb₂_zero_H0 with ⟨b_u, hb_u⟩
          refine ⟨⟨ses.g j.castSucc b_u.1, ⟨b_u.1, b_u.2, rfl⟩⟩, Subtype.ext ?_⟩
          have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b_u.1
          simp only [LinearMap.comp_apply] at hcomm
          have hb_u_val : B.diff j b_u.1 = b₂ := congrArg Subtype.val hb_u
          change C.diff j (ses.g j.castSucc b_u.1) = c₀.1.1
          rw [hcomm, hb_u_val]
          have hgf1 : ses.g j.succ (ses.f j.succ (hj1_cast ▸ a₀.1)) = 0 := by
            have : ses.f j.succ (hj1_cast ▸ a₀.1) ∈ LinearMap.ker (ses.g j.succ) := by
              rw [← ses.exact j.succ]; exact ⟨_, rfl⟩
            exact this
          have hgf2 : ses.g j.succ (ses.f j.succ a₂.1.1) = 0 := by
            have : ses.f j.succ a₂.1.1 ∈ LinearMap.ker (ses.g j.succ) := by
              rw [← ses.exact j.succ]; exact ⟨_, rfl⟩
            exact this
          simp only [b₂, b₁, map_sub, hgf1, hgf2, sub_zero, hgb₀]
        · have hlast : j.succ = Fin.last N := Fin.ext (by simp [Fin.last]; omega)
          have ha_coc : a ∈ bcCocycles A j.succ := mem_bcCocycles_of_eq_last hlast a
          rcases (hA_bij j.succ).2 (bcCohomMk ⟨a, ha_coc⟩) with ⟨yA, hyA⟩
          refine cohom_ind (fun a₂ ha₂ => ?_) yA hyA
          change bcCohomMk ⟨a₂.1.1, _⟩ = bcCohomMk ⟨a, ha_coc⟩ at ha₂
          rw [bcCohomMk_eq_mk, bcCoboundaries_succ] at ha₂
          rcases ha₂ with ⟨a_prev, ha_prev⟩
          let b₂ : B.obj j.succ := b₀ - ses.f j.succ a₂.1.1
          have hb₂_UB : b₂ ∈ UB j.succ := (UB j.succ).sub_mem hb₀ a₂.1.2
          have hb₂_cocB : b₂ ∈ bcCocycles B j.succ := mem_bcCocycles_of_eq_last hlast b₂
          have hb₂_cocB₀ : (⟨b₂, hb₂_UB⟩ : UB j.succ) ∈ cocycles B₀ j.succ :=
            mem_cocycles_subcomplex B UB hUB_closed j.succ ⟨b₂, hb₂_UB⟩ hb₂_cocB
          have hb₂_cobB : b₂ ∈ bcCoboundaries B j.succ := by
            rw [bcCoboundaries_succ]
            refine ⟨b_prev - ses.f j.castSucc a_prev, ?_⟩
            rw [map_sub]
            have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a_prev
            simp only [LinearMap.comp_apply] at hcomm
            rw [hcomm, ha_prev, map_sub, ha]
            simp only [b₂]; abel
          have hb₂_zero_H : subcomplexCohomIncl B UB hUB_closed j.succ
              (cohomMk ⟨⟨b₂, hb₂_UB⟩, hb₂_cocB₀⟩) = 0 := by
            change bcCohomMk ⟨b₂, hb₂_cocB⟩ = 0
            rw [bcCohomMk_eq_zero]; exact hb₂_cobB
          have hb₂_zero_H0 : cohomMk (D := B₀) ⟨⟨b₂, hb₂_UB⟩, hb₂_cocB₀⟩ = 0 :=
            (hB_bij j.succ).1 (hb₂_zero_H.trans (map_zero _).symm)
          rw [cohomMk_eq_zero, coboundaries_succ] at hb₂_zero_H0
          rcases hb₂_zero_H0 with ⟨b_u, hb_u⟩
          refine ⟨⟨ses.g j.castSucc b_u.1, ⟨b_u.1, b_u.2, rfl⟩⟩, Subtype.ext ?_⟩
          have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b_u.1
          simp only [LinearMap.comp_apply] at hcomm
          have hb_u_val : B.diff j b_u.1 = b₂ := congrArg Subtype.val hb_u
          change C.diff j (ses.g j.castSucc b_u.1) = c₀.1.1
          rw [hcomm, hb_u_val]
          have hgf2 : ses.g j.succ (ses.f j.succ a₂.1.1) = 0 := by
            have : ses.f j.succ a₂.1.1 ∈ LinearMap.ker (ses.g j.succ) := by
              rw [← ses.exact j.succ]; exact ⟨_, rfl⟩
            exact this
          simp only [b₂, map_sub, hgf2, sub_zero, hgb₀]
  · -- Surjectivity of H^i(C₀) → H^i(C)
    intro y
    induction y using bcCohom_ind with
    | h c =>
      rcases ses.g_surj i c.1 with ⟨b, hgb⟩
      refine Fin.lastCases ?_ ?_ i c b hgb
      · intro c b hgb
        have hb_coc : b ∈ bcCocycles B (Fin.last N) := by rw [bcCocycles_last]; trivial
        rcases (hB_bij (Fin.last N)).2 (bcCohomMk ⟨b, hb_coc⟩) with ⟨yB, hyB⟩
        refine cohom_ind (fun b₀ hb₀ => ?_) yB hyB
        change bcCohomMk ⟨b₀.1.1, _⟩ = bcCohomMk ⟨b, hb_coc⟩ at hb₀
        rw [bcCohomMk_eq_mk] at hb₀
        have hc₀_coc : (⟨ses.g (Fin.last N) b₀.1.1, ⟨b₀.1.1, b₀.1.2, rfl⟩⟩ : UC (Fin.last N)) ∈
            cocycles C₀ (Fin.last N) := by rw [cocycles_last]; trivial
        refine ⟨cohomMk ⟨⟨ses.g (Fin.last N) b₀.1.1, ⟨b₀.1.1, b₀.1.2, rfl⟩⟩, hc₀_coc⟩, ?_⟩
        change bcCohomMk ⟨ses.g (Fin.last N) b₀.1.1, _⟩ = bcCohomMk c
        rw [bcCohomMk_eq_mk]
        have h1 : ses.g (Fin.last N) (b₀.1.1 - b) ∈ bcCoboundaries C (Fin.last N) :=
          mem_bcCoboundaries_map_g ses hb₀
        simpa [map_sub, hgb] using h1
      · intro j c b hgb
        have hgdb : ses.g j.succ (B.diff j b) = 0 := by
          have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm, hgb]
          let cv : C.obj j.castSucc := c.1
          have hc_c : cv ∈ bcCocycles C j.castSucc := c.2
          rw [bcCocycles_castSucc] at hc_c
          exact hc_c
        have hmem_f : B.diff j b ∈ LinearMap.range (ses.f j.succ) := by
          rw [ses.exact j.succ]; exact hgdb
        rcases hmem_f with ⟨a, ha⟩
        have ha_cocA : a ∈ bcCocycles A j.succ :=
          hf_coc j.succ a (ha.symm ▸ diff_mem_bcCocycles B j b)
        rcases (hA_bij j.succ).2 (bcCohomMk ⟨a, ha_cocA⟩) with ⟨yA, hyA⟩
        refine cohom_ind (fun a₀ ha₀ => ?_) yA hyA
        change bcCohomMk ⟨a₀.1.1, _⟩ = bcCohomMk ⟨a, ha_cocA⟩ at ha₀
        rw [bcCohomMk_eq_mk, bcCoboundaries_succ] at ha₀
        rcases ha₀ with ⟨a_prev, ha_prev⟩
        have hfa₀_UB : ses.f j.succ a₀.1.1 ∈ UB j.succ := a₀.1.2
        have ha₀_cocA : a₀.1.1 ∈ bcCocycles A j.succ := by
          by_cases hlt : j.val + 1 < N
          · let j1 : Fin N := ⟨j.val + 1, hlt⟩
            have hj1 : j.succ = j1.castSucc := Fin.ext rfl
            apply mem_bcCocycles_of_eq hj1
            rw [bcCocycles_castSucc]
            let av : A₀.obj j1.castSucc := hj1 ▸ a₀.1
            have ha₀_c : av ∈ cocycles A₀ j1.castSucc := by cases hj1; exact a₀.2
            rw [cocycles_castSucc] at ha₀_c
            exact congrArg Subtype.val ha₀_c
          · exact mem_bcCocycles_of_eq_last (Fin.ext (by simp [Fin.last]; omega)) _
        have hfa₀_cocB : ses.f j.succ a₀.1.1 ∈ bcCocycles B j.succ :=
          hf_maps_coc j.succ a₀.1.1 ha₀_cocA
        have hfa₀_cocB₀ : (⟨ses.f j.succ a₀.1.1, hfa₀_UB⟩ : UB j.succ) ∈ cocycles B₀ j.succ :=
          mem_cocycles_subcomplex B UB hUB_closed j.succ ⟨ses.f j.succ a₀.1.1, hfa₀_UB⟩ hfa₀_cocB
        have hfa₀_cobB : ses.f j.succ a₀.1.1 ∈ bcCoboundaries B j.succ := by
          rw [bcCoboundaries_succ]
          refine ⟨b + ses.f j.castSucc a_prev, ?_⟩
          rw [map_add]
          have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a_prev
          simp only [LinearMap.comp_apply] at hcomm
          rw [hcomm, ha_prev, map_sub, ha]
          abel
        have hfa₀_zero_H : subcomplexCohomIncl B UB hUB_closed j.succ
            (cohomMk ⟨⟨ses.f j.succ a₀.1.1, hfa₀_UB⟩, hfa₀_cocB₀⟩) = 0 := by
          change bcCohomMk ⟨ses.f j.succ a₀.1.1, hfa₀_cocB⟩ = 0
          rw [bcCohomMk_eq_zero]; exact hfa₀_cobB
        have hfa₀_zero_H0 : cohomMk (D := B₀) ⟨⟨ses.f j.succ a₀.1.1, hfa₀_UB⟩, hfa₀_cocB₀⟩ = 0 :=
          (hB_bij j.succ).1 (hfa₀_zero_H.trans (map_zero _).symm)
        rw [cohomMk_eq_zero, coboundaries_succ] at hfa₀_zero_H0
        rcases hfa₀_zero_H0 with ⟨b₁, hb₁⟩
        have hb₁_val : B.diff j b₁.1 = ses.f j.succ a₀.1.1 := congrArg Subtype.val hb₁
        have hb_coc : (b + ses.f j.castSucc a_prev) - b₁.1 ∈ bcCocycles B j.castSucc := by
          rw [bcCocycles_castSucc]
          change B.diff j ((b + ses.f j.castSucc a_prev) - b₁.1) = 0
          rw [map_sub, map_add]
          have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a_prev
          simp only [LinearMap.comp_apply] at hcomm
          rw [hcomm, ha_prev, map_sub, ha, hb₁_val]
          abel
        rcases (hB_bij j.castSucc).2 (bcCohomMk ⟨(b + ses.f j.castSucc a_prev) - b₁.1, hb_coc⟩) with
          ⟨yB, hyB⟩
        refine cohom_ind (fun b₂ hb₂ => ?_) yB hyB
        change bcCohomMk ⟨b₂.1.1, _⟩ =
          bcCohomMk ⟨(b + ses.f j.castSucc a_prev) - b₁.1, hb_coc⟩ at hb₂
        rw [bcCohomMk_eq_mk] at hb₂
        let b_tot : B.obj j.castSucc := b₁.1 + b₂.1.1
        have hb_tot_UB : b_tot ∈ UB j.castSucc := (UB j.castSucc).add_mem b₁.2 b₂.1.2
        have hc_tot_coc : (⟨ses.g j.castSucc b_tot, ⟨b_tot, hb_tot_UB, rfl⟩⟩ : UC j.castSucc) ∈
            cocycles C₀ j.castSucc := by
          rw [cocycles_castSucc]
          apply Subtype.ext
          change C.diff j (ses.g j.castSucc (b₁.1 + b₂.1.1)) = 0
          have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) (b₁.1 + b₂.1.1)
          simp only [LinearMap.comp_apply] at hcomm
          rw [hcomm, map_add, hb₁_val]
          have hb₂_val : B.diff j b₂.1.1 = 0 := by
            let bv : B₀.obj j.castSucc := b₂.1
            have hb₂_c : bv ∈ cocycles B₀ j.castSucc := b₂.2
            rw [cocycles_castSucc] at hb₂_c
            exact congrArg Subtype.val hb₂_c
          rw [hb₂_val, add_zero]
          have : ses.f j.succ a₀.1.1 ∈ LinearMap.ker (ses.g j.succ) := by
            rw [← ses.exact j.succ]; exact ⟨_, rfl⟩
          exact this
        refine ⟨cohomMk ⟨⟨ses.g j.castSucc b_tot, ⟨b_tot, hb_tot_UB, rfl⟩⟩, hc_tot_coc⟩, ?_⟩
        change bcCohomMk ⟨ses.g j.castSucc b_tot, _⟩ = bcCohomMk c
        rw [bcCohomMk_eq_mk]
        have hgf_prev : ses.g j.castSucc (ses.f j.castSucc a_prev) = 0 := by
          have : ses.f j.castSucc a_prev ∈ LinearMap.ker (ses.g j.castSucc) := by
            rw [← ses.exact j.castSucc]; exact ⟨_, rfl⟩
          exact this
        have hgb_eq : ses.g j.castSucc b_tot - c.1 =
            ses.g j.castSucc (b₂.1.1 - ((b + ses.f j.castSucc a_prev) - b₁.1)) := by
          simp only [b_tot, map_sub, map_add, hgf_prev, add_zero, hgb]
          abel
        rw [hgb_eq]
        exact mem_bcCoboundaries_map_g ses hb₂

/-- **Existence of a Finite-Dimensional Quasi-Isomorphic Subcomplex of a SES:**
For any short exact sequence `0 → A → B → C → 0` of `BoundedComplex K N` whose cohomology
is finite-dimensional in every degree, there exist finite-dimensional subcomplexes
`A₀, B₀, C₀ : BoundedFDComplex K N` and a `BoundedFDComplexSES A₀ B₀ C₀` such that the
inclusions into `A, B, C` induce `K`-linear isomorphisms on cohomology in every degree. -/
theorem exists_fd_quasiIso_subcomplex_ses {A B C : BoundedComplex K N}
    (ses : BoundedComplexSES A B C)
    [∀ i : Fin (N + 1), Module.Finite K (bcCohom A i)]
    [∀ i : Fin (N + 1), Module.Finite K (bcCohom B i)] :
    ∃ (UB : ∀ i : Fin (N + 1), Submodule K (B.obj i))
      (hUB_fin : ∀ i, Module.Finite K (UB i))
      (hUB_closed : ∀ j : Fin N, (UB j.castSucc).map (B.diff j) ≤ UB j.succ)
      (hUA_fin : ∀ i, Module.Finite K ((UB i).comap (ses.f i)))
      (hUC_fin : ∀ i, Module.Finite K ((UB i).map (ses.g i)))
      (hUA_closed : ∀ j : Fin N,
        (((UB j.castSucc).comap (ses.f j.castSucc)).map (A.diff j)) ≤
          (UB j.succ).comap (ses.f j.succ))
      (hUC_closed : ∀ j : Fin N,
        (((UB j.castSucc).map (ses.g j.castSucc)).map (C.diff j)) ≤
          (UB j.succ).map (ses.g j.succ)),
      letI := hUB_fin; letI := hUA_fin; letI := hUC_fin
      Nonempty (BoundedFDComplexSES
        (subcomplexToFD A (fun t => (UB t).comap (ses.f t)) hUA_closed)
        (subcomplexToFD B UB hUB_closed)
        (subcomplexToFD C (fun t => (UB t).map (ses.g t)) hUC_closed)) ∧
      (∀ i, Function.Bijective
        (subcomplexCohomIncl A (fun t => (UB t).comap (ses.f t)) hUA_closed i)) ∧
      (∀ i, Function.Bijective (subcomplexCohomIncl B UB hUB_closed i)) ∧
      (∀ i, Function.Bijective
        (subcomplexCohomIncl C (fun t => (UB t).map (ses.g t)) hUC_closed i)) := by
  classical
  have hWA : ∀ i : Fin (N + 1), ∃ W : Submodule K (A.obj i), Module.Finite K W ∧ W ≤ bcCocycles A i ∧
      ∀ z : bcCocycles A i, ∃ u : W, u.1 ∈ bcCocycles A i ∧ z.1 - u.1 ∈ bcCoboundaries A i :=
    fun i => exists_fd_cocycle_span A i
  have hWB : ∀ i : Fin (N + 1), ∃ W : Submodule K (B.obj i), Module.Finite K W ∧ W ≤ bcCocycles B i ∧
      ∀ z : bcCocycles B i, ∃ u : W, u.1 ∈ bcCocycles B i ∧ z.1 - u.1 ∈ bcCoboundaries B i :=
    fun i => exists_fd_cocycle_span B i
  choose WA hWA_fin hWA_coc hWA_surj using hWA
  choose WB hWB_fin hWB_coc hWB_surj using hWB
  let W0 : ∀ i : Fin (N + 1), Submodule K (B.obj i) := fun i => (WA i).map (ses.f i) ⊔ WB i
  have hW0_fin : ∀ i, Module.Finite K (W0 i) := by
    intro i
    have := hWA_fin i; have := hWB_fin i
    have : Module.Finite K ((WA i).map (ses.f i)) :=
      Module.Finite.of_surjective
        ({ toFun := fun (x : WA i) => (⟨ses.f i x.1, ⟨x.1, x.2, rfl⟩⟩ : (WA i).map (ses.f i))
           map_add' := fun a b => Subtype.ext (map_add (ses.f i) a.1 b.1)
           map_smul' := fun c a => Subtype.ext (map_smul (ses.f i) c a.1) } :
          WA i →ₗ[K] (WA i).map (ses.f i))
        (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
    exact Module.Finite.of_surjective
      ((((WA i).map (ses.f i)).subtype.coprod (WB i).subtype).codRestrict (W0 i)
        (fun p => Submodule.add_mem_sup p.1.2 p.2.2))
      (fun ⟨x, hx⟩ => by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  have hW0_coc : ∀ i, W0 i ≤ bcCocycles B i := by
    intro i
    apply sup_le _ (hWB_coc i)
    rintro _ ⟨a, ha, rfl⟩
    refine Fin.lastCases ?_ ?_ i a ha
    · intro _ _; rw [bcCocycles_last]; trivial
    · intro j a ha
      rw [bcCocycles_castSucc]
      have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
      simp only [LinearMap.comp_apply] at hcomm
      have hac := hWA_coc j.castSucc ha
      rw [bcCocycles_castSucc] at hac
      change B.diff j (ses.f j.castSucc a) = 0
      rw [hcomm, hac, map_zero]
  have hbuild : ∀ k : ℕ, k ≤ N →
      ∃ (UB : ∀ i : Fin (N + 1), Submodule K (B.obj i)),
        (∀ i, Module.Finite K (UB i)) ∧
        (∀ i, W0 i ≤ UB i) ∧
        (∀ j : Fin N, (UB j.castSucc).map (B.diff j) ≤ UB j.succ) ∧
        (∀ j : Fin N, N - k ≤ j.val →
          (((UB j.succ).comap (ses.f j.succ)) ⊓ LinearMap.range (A.diff j) ≤
            ((UB j.castSucc).comap (ses.f j.castSucc)).map (A.diff j)) ∧
          ((UB j.succ) ⊓ LinearMap.range (B.diff j) ≤ (UB j.castSucc).map (B.diff j))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨W0, hW0_fin, fun _ => le_rfl, fun j => ?_, fun j hj => by omega⟩
      rintro _ ⟨x, hx, rfl⟩
      have h0 : B.diff j x = 0 := by
        have hcoc := hW0_coc j.castSucc hx
        rw [bcCocycles_castSucc] at hcoc
        exact hcoc
      rw [h0]
      exact (W0 j.succ).zero_mem
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨UB, hUB_fin, hW0U, hUB_closed, hUB_inj⟩
      have hj0_lt : N - (k + 1) < N := by omega
      let j₀ : Fin N := ⟨N - (k + 1), hj0_lt⟩
      have : Module.Finite K (UB j₀.succ) := hUB_fin j₀.succ
      have : Module.Finite K ((UB j₀.succ).comap (ses.f j₀.succ)) :=
        Module.Finite.of_injective
          ({ toFun := fun x => (⟨ses.f j₀.succ x.1, x.2⟩ : UB j₀.succ)
             map_add' := fun a b => Subtype.ext (map_add (ses.f j₀.succ) a.1 b.1)
             map_smul' := fun c a => Subtype.ext (map_smul (ses.f j₀.succ) c a.1) } :
            ((UB j₀.succ).comap (ses.f j₀.succ)) →ₗ[K] UB j₀.succ)
          (fun a b h => Subtype.ext (ses.f_inj j₀.succ (congrArg (Subtype.val : UB j₀.succ → _) h)))
      let BA : Submodule K (A.obj j₀.succ) :=
        ((UB j₀.succ).comap (ses.f j₀.succ)) ⊓ LinearMap.range (A.diff j₀)
      let BB : Submodule K (B.obj j₀.succ) :=
        (UB j₀.succ) ⊓ LinearMap.range (B.diff j₀)
      have : Module.Finite K BA :=
        Module.Finite.of_injective
          ({ toFun := fun x => (⟨x.1, x.2.1⟩ : (UB j₀.succ).comap (ses.f j₀.succ))
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : BA →ₗ[K] (UB j₀.succ).comap (ses.f j₀.succ))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : (UB j₀.succ).comap (ses.f j₀.succ) → _) h))
      have : Module.Finite K BB :=
        Module.Finite.of_injective
          ({ toFun := fun x => (⟨x.1, x.2.1⟩ : UB j₀.succ)
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : BB →ₗ[K] UB j₀.succ)
          (fun a b h => Subtype.ext (congrArg (Subtype.val : UB j₀.succ → _) h))
      rcases exists_fd_preimage (A.diff j₀) BA inf_le_right with ⟨VA, hVA_fin, hVA_map⟩
      rcases exists_fd_preimage (B.diff j₀) BB inf_le_right with ⟨VB, hVB_fin, hVB_map⟩
      let V : Submodule K (B.obj j₀.castSucc) := VA.map (ses.f j₀.castSucc) ⊔ VB
      have : Module.Finite K (VA.map (ses.f j₀.castSucc)) :=
        Module.Finite.of_surjective
          ({ toFun := fun (x : VA) => (⟨ses.f j₀.castSucc x.1, ⟨x.1, x.2, rfl⟩⟩ : VA.map (ses.f j₀.castSucc))
             map_add' := fun a b => Subtype.ext (map_add (ses.f j₀.castSucc) a.1 b.1)
             map_smul' := fun c a => Subtype.ext (map_smul (ses.f j₀.castSucc) c a.1) } :
            VA →ₗ[K] VA.map (ses.f j₀.castSucc))
          (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
      have hV_fin : Module.Finite K V :=
        Module.Finite.of_surjective
          (((VA.map (ses.f j₀.castSucc)).subtype.coprod VB.subtype).codRestrict V
            (fun p => Submodule.add_mem_sup p.1.2 p.2.2))
          (fun ⟨x, hx⟩ => by
            rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
      let UB' : ∀ i : Fin (N + 1), Submodule K (B.obj i) := fun i =>
        if h : i = j₀.castSucc then h ▸ (UB j₀.castSucc ⊔ V) else UB i
      have hUB'_at : UB' j₀.castSucc = UB j₀.castSucc ⊔ V := by simp [UB']
      have hUB'_ne : ∀ i, i ≠ j₀.castSucc → UB' i = UB i := fun i hi => by simp [UB', hi]
      have hUB'_fin : ∀ i, Module.Finite K (UB' i) := by
        intro i
        by_cases hi : i = j₀.castSucc
        · subst hi; rw [hUB'_at]
          have := hUB_fin j₀.castSucc; have := hV_fin
          exact Module.Finite.of_surjective
            ((UB j₀.castSucc).subtype.coprod V.subtype |>.codRestrict (UB j₀.castSucc ⊔ V)
              (fun p => Submodule.add_mem_sup p.1.2 p.2.2))
            (fun ⟨x, hx⟩ => by
              rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
        · rw [hUB'_ne i hi]; exact hUB_fin i
      have hUB_le : ∀ i, UB i ≤ UB' i := by
        intro i
        by_cases hi : i = j₀.castSucc
        · subst hi; rw [hUB'_at]; exact le_sup_left
        · rw [hUB'_ne i hi]
      refine ⟨UB', hUB'_fin, fun i => le_trans (hW0U i) (hUB_le i), ?_, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · subst hj
          have hne : j₀.succ ≠ j₀.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this
          rw [hUB'_at, hUB'_ne j₀.succ hne, Submodule.map_sup]
          refine sup_le (hUB_closed j₀) ?_
          rw [Submodule.map_sup, hVB_map]
          refine sup_le ?_ inf_le_left
          rw [← Submodule.map_comp, ses.comm_f j₀, Submodule.map_comp, hVA_map]
          rintro _ ⟨a, ha, rfl⟩
          exact ha.1
        · have hne : j.castSucc ≠ j₀.castSucc := fun h =>
            hj (Fin.ext (by simpa using congrArg Fin.val h))
          rw [hUB'_ne j.castSucc hne]
          exact le_trans (hUB_closed j) (hUB_le j.succ)
      · intro j hj
        by_cases hjeq : j = j₀
        · subst hjeq
          have hne : j₀.succ ≠ j₀.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this
          rw [hUB'_ne j₀.succ hne, hUB'_at]
          constructor
          · change BA ≤ _
            rw [← hVA_map]
            apply Submodule.map_mono
            intro a ha
            exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨a, ha, rfl⟩)
          · rw [Submodule.map_sup, Submodule.map_sup, hVB_map]
            exact le_trans le_sup_right le_sup_right
        · have hgt : N - k ≤ j.val := by
            have hne_val : j.val ≠ N - (k + 1) := fun h => hjeq (Fin.ext h)
            omega
          have hne_succ : j.succ ≠ j₀.castSucc := fun h => by
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc, j₀] at hv
            omega
          rw [hUB'_ne j.succ hne_succ]
          refine ⟨le_trans (hUB_inj j hgt).1 (Submodule.map_mono (Submodule.comap_mono (hUB_le j.castSucc))),
            le_trans (hUB_inj j hgt).2 (Submodule.map_mono (hUB_le j.castSucc))⟩
  rcases hbuild N le_rfl with ⟨UB, hUB_fin, hW0U, hUB_closed, hUB_inj⟩
  have hUA_fin : ∀ i, Module.Finite K ((UB i).comap (ses.f i)) := fun i => by
    have := hUB_fin i
    exact Module.Finite.of_injective
      ({ toFun := fun x => (⟨ses.f i x.1, x.2⟩ : UB i)
         map_add' := fun a b => Subtype.ext (map_add (ses.f i) a.1 b.1)
         map_smul' := fun c a => Subtype.ext (map_smul (ses.f i) c a.1) } :
        ((UB i).comap (ses.f i)) →ₗ[K] UB i)
      (fun a b h => Subtype.ext (ses.f_inj i (congrArg (Subtype.val : UB i → _) h)))
  have hUC_fin : ∀ i, Module.Finite K ((UB i).map (ses.g i)) := fun i => by
    have := hUB_fin i
    exact Module.Finite.of_surjective
      ({ toFun := fun (x : UB i) => (⟨ses.g i x.1, ⟨x.1, x.2, rfl⟩⟩ : (UB i).map (ses.g i))
         map_add' := fun a b => Subtype.ext (map_add (ses.g i) a.1 b.1)
         map_smul' := fun c a => Subtype.ext (map_smul (ses.g i) c a.1) } :
        UB i →ₗ[K] (UB i).map (ses.g i))
      (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
  have hUA_closed : ∀ j : Fin N,
      (((UB j.castSucc).comap (ses.f j.castSucc)).map (A.diff j)) ≤
        (UB j.succ).comap (ses.f j.succ) := by
    rintro j _ ⟨a, ha, rfl⟩
    change ses.f j.succ (A.diff j a) ∈ UB j.succ
    have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    exact hUB_closed j ⟨ses.f j.castSucc a, ha, rfl⟩
  have hUC_closed : ∀ j : Fin N,
      (((UB j.castSucc).map (ses.g j.castSucc)).map (C.diff j)) ≤
        (UB j.succ).map (ses.g j.succ) := by
    rintro j _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    exact ⟨B.diff j b, hUB_closed j ⟨b, hb, rfl⟩, rfl⟩
  have hA_bij : ∀ i, Function.Bijective
      (subcomplexCohomIncl A (fun t => (UB t).comap (ses.f t)) hUA_closed i) := by
    intro i
    apply subcomplexCohomIncl_bijective A (fun t => (UB t).comap (ses.f t)) hUA_closed i
    · intro z
      rcases hWA_surj i z with ⟨u, hu_coc, hdiff⟩
      have hu_mem : u.1 ∈ (UB i).comap (ses.f i) :=
        hW0U i (Submodule.mem_sup_left ⟨u.1, u.2, rfl⟩)
      exact ⟨⟨u.1, hu_mem⟩, hu_coc, hdiff⟩
    · intro j _; exact (hUB_inj j (by omega)).1
  have hB_bij : ∀ i, Function.Bijective (subcomplexCohomIncl B UB hUB_closed i) := by
    intro i
    apply subcomplexCohomIncl_bijective B UB hUB_closed i
    · intro z
      rcases hWB_surj i z with ⟨u, hu_coc, hdiff⟩
      exact ⟨⟨u.1, hW0U i (Submodule.mem_sup_right u.2)⟩, hu_coc, hdiff⟩
    · intro j _; exact (hUB_inj j (by omega)).2
  have hC_bij : ∀ i, Function.Bijective
      (subcomplexCohomIncl C (fun t => (UB t).map (ses.g t)) hUC_closed i) :=
    fun i => subcomplexCohomIncl_C_bijective ses UB hUB_closed hUA_fin hUC_fin
      hUA_closed hUC_closed hA_bij hB_bij i
  let ses₀ : BoundedFDComplexSES
      (subcomplexToFD A (fun t => (UB t).comap (ses.f t)) hUA_closed)
      (subcomplexToFD B UB hUB_closed)
      (subcomplexToFD C (fun t => (UB t).map (ses.g t)) hUC_closed) := {
    f := fun i => {
      toFun := fun a => ⟨ses.f i a.1, a.2⟩
      map_add' := fun a₁ a₂ => Subtype.ext (map_add (ses.f i) a₁.1 a₂.1)
      map_smul' := fun c a => Subtype.ext (map_smul (ses.f i) c a.1)
    }
    g := fun i => {
      toFun := fun b => ⟨ses.g i b.1, ⟨b.1, b.2, rfl⟩⟩
      map_add' := fun b₁ b₂ => Subtype.ext (map_add (ses.g i) b₁.1 b₂.1)
      map_smul' := fun c b => Subtype.ext (map_smul (ses.g i) c b.1)
    }
    f_inj := fun i a₁ a₂ h => Subtype.ext (ses.f_inj i (congrArg Subtype.val h))
    g_surj := fun i ⟨_, b, hb, rfl⟩ => ⟨⟨b, hb⟩, rfl⟩
    exact := fun i => by
      ext ⟨b, hb⟩
      constructor
      · rintro ⟨⟨a, ha⟩, hfa⟩
        have h1 : ses.f i a = b := congrArg Subtype.val hfa
        apply Subtype.ext
        change ses.g i b = 0
        rw [← h1]
        have : ses.f i a ∈ LinearMap.ker (ses.g i) := by rw [← ses.exact i]; exact ⟨a, rfl⟩
        exact this
      · intro hgb
        have hgb' : b ∈ LinearMap.ker (ses.g i) := congrArg Subtype.val hgb
        rw [← ses.exact i] at hgb'
        rcases hgb' with ⟨a, ha⟩
        exact ⟨⟨a, by change ses.f i a ∈ UB i; rwa [ha]⟩, Subtype.ext ha⟩
    comm_f := fun j => by
      ext ⟨a, ha⟩
      exact Subtype.ext (LinearMap.ext_iff.mp (ses.comm_f j) a)
    comm_g := fun j => by
      ext ⟨b, hb⟩
      exact Subtype.ext (LinearMap.ext_iff.mp (ses.comm_g j) b)
  }
  exact ⟨UB, hUB_fin, hUB_closed, hUA_fin, hUC_fin, hUA_closed, hUC_closed,
    ⟨ses₀⟩, hA_bij, hB_bij, hC_bij⟩

end SubcomplexMachinery


/-! ### Section 3: Hyperplane Section Short Exact Sequence (`hyperplane_section_SES`) -/

section HyperplaneSection

variable {K : Type u} [Field K] {N : ℕ}

/-- The supremum of two graded submodules is a graded submodule. -/
lemma isGradedSubmodule_sup {M : GradedSModule K N}
    {N₁ N₂ : Submodule (PolyRing K N) M.carrier}
    (h₁ : IsGradedSubmodule M N₁) (h₂ : IsGradedSubmodule M N₂) :
    IsGradedSubmodule M (N₁ ⊔ N₂) := by
  intro d m hm
  rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ d ha) (h₂ d hb)

/-- If `I` is a homogeneous ideal and `s ∈ S_m` is homogeneous, then `I + ⟨s⟩` is homogeneous. -/
lemma isGradedSubmodule_sup_span_singleton (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {m : ℕ} {s : PolyRing K N} (hs : s.IsHomogeneous m) :
    IsGradedSubmodule (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s}) :=
  isGradedSubmodule_sup hI
    (isGradedSubmodule_ideal_span_homogeneous {s} (fun p hp => ⟨m, by simpa [Set.mem_singleton_iff.mp hp] using hs⟩))

/-- Multiplication by a homogeneous `s ∈ S_m` as a degree-0 homogeneous morphism
`(S/I)(n*m) → (S/I)((n+1)*m)`. -/
def hyperplaneMulS (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℤ) :
    GradedSHom
      ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (n * (m : ℤ)))
      ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n + 1) * (m : ℤ))) where
  toLinearMap := {
    toFun := fun x => s • x
    map_add' := fun x y => smul_add s x y
    map_smul' := fun r x => by
      simp only [RingHom.id_apply]
      exact smul_comm s r x
  }
  map_piece d {x} hx := by
    have h1 := (gradedQuotient (GradedSModule.polyModule K N) I hI).smul_homogeneous hs
      (d + n * (m : ℤ)) hx
    have heq : d + n * (m : ℤ) + (m : ℤ) = d + (n + 1) * (m : ℤ) := by ring
    rwa [heq] at h1

lemma hyperplaneMulS_injective (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℤ)
    (hnzd : ∀ x : PolyRing K N ⧸ I, s • x = 0 → x = 0) :
    Function.Injective (hyperplaneMulS I hI m s hs n) := by
  intro x y hxy
  have hsub : s • (x - y) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (hnzd (x - y) hsub)

/-- Canonical homogeneous quotient map `(S/I)((n+1)*m) ↠ (S/(I + ⟨s⟩))((n+1)*m)`. -/
def hyperplaneQuot (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℤ) :
    GradedSHom
      ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n + 1) * (m : ℤ)))
      ((gradedQuotient (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s})
        (isGradedSubmodule_sup_span_singleton I hI hs)).twist ((n + 1) * (m : ℤ))) where
  toLinearMap := Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {s})
  map_piece d {x} hx := by
    rcases hx with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

lemma hyperplaneQuot_surjective (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℤ) :
    Function.Surjective (hyperplaneQuot I hI m s hs n) :=
  Submodule.factor_surjective (le_sup_left : I ≤ I ⊔ Ideal.span {s})

/-- Exactness of `0 → (S/I)(n*m) →[·s] (S/I)((n+1)*m) → (S/(I + ⟨s⟩))((n+1)*m) → 0`. -/
lemma hyperplane_graded_exact (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m) (n : ℤ)
    (x : ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n + 1) * (m : ℤ))).carrier) :
    hyperplaneQuot I hI m s hs n x = 0 ↔
      ∃ y, hyperplaneMulS I hI m s hs n y = x := by
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    let p' : PolyRing K N := p
    constructor
    · intro hx
      have hp : p' ∈ I ⊔ Ideal.span {s} := (Submodule.Quotient.mk_eq_zero _).mp hx
      rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, hab⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨q, rfl⟩
      refine ⟨Submodule.Quotient.mk q, ?_⟩
      change (Submodule.Quotient.mk (s * q) : PolyRing K N ⧸ I) = Submodule.Quotient.mk p'
      rw [Submodule.Quotient.eq]
      have hdiff : s * q - p' = -a := by rw [← hab]; ring
      rw [hdiff]
      exact I.neg_mem ha
    · rintro ⟨y, hy⟩
      induction y using Submodule.Quotient.induction_on with
      | H q =>
        let q' : PolyRing K N := q
        have hsq : s * q' - p' ∈ I := (Submodule.Quotient.eq I).mp hy
        change (Submodule.Quotient.mk p' : PolyRing K N ⧸ (I ⊔ Ideal.span {s})) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hp_eq : p' = (-(s * q' - p')) + s * q' := by ring
        rw [hp_eq]
        exact Submodule.add_mem_sup (I.neg_mem hsq)
          (Ideal.mem_span_singleton.mpr ⟨q', rfl⟩)

/-- A short exact sequence of graded `S`-modules induces a `BoundedComplexSES` of Čech complexes. -/
def cechBoundedComplexSES {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m) :
    BoundedComplexSES (cechBoundedComplex M') (cechBoundedComplex M) (cechBoundedComplex M'') where
  f i := cechMap f i
  g i := cechMap g i
  f_inj i c₁ c₂ h := funext fun σ => locDegZero_map_injective f hf σ (congrFun h σ)
  g_surj i c'' := by
    have hlift : ∀ σ : Simplex N i, ∃ x : LocDegZero M σ, LocDegZero.map g σ x = c'' σ :=
      fun σ => locDegZero_map_surjective g hg σ (c'' σ)
    choose c hc using hlift
    exact ⟨c, funext hc⟩
  exact i := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact cechMap_g_f_eq_zero f g hexact i a
    · intro hgc
      have hpull : ∀ σ : Simplex N i, ∃ a : LocDegZero M' σ, LocDegZero.map f σ a = c σ :=
        fun σ => locDegZero_exact f g hexact σ (c σ) (congrFun hgc σ)
      choose a ha using hpull
      exact ⟨a, funext ha⟩
  comm_f j := by
    ext c; exact (cechMap_cechDiff f j c).symm
  comm_g j := by
    ext c; exact (cechMap_cechDiff g j c).symm

/-- **Required Theorem 2 (`hyperplane_section_SES`):**
Given a homogeneous ideal `I ⊆ PolyRing K N`, a homogeneous element `s ∈ S_m` which is a
non-zerodivisor on `S ⧸ I`, and any `n : ℤ`, there exist finite-dimensional quasi-isomorphic
Čech subcomplexes `A, B, C : BoundedFDComplex K N` and a `BoundedFDComplexSES A B C` such that:
- `cohom A i ≃ₗ[K] CechH i ((S ⧸ I)(n * m))`,
- `cohom B i ≃ₗ[K] CechH i ((S ⧸ I)((n + 1) * m))`,
- `cohom C i ≃ₗ[K] CechH i ((S ⧸ (I + ⟨s⟩))((n + 1) * m))`
for all `i : Fin (N + 1)`. -/
theorem hyperplane_section_SES (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (m : ℕ) (s : PolyRing K N) (hs : s.IsHomogeneous m)
    (hnzd : ∀ x : PolyRing K N ⧸ I, s • x = 0 → x = 0) (n : ℤ) :
    let hJ := isGradedSubmodule_sup_span_singleton I hI hs
    let M_A := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist (n * (m : ℤ))
    let M_B := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n + 1) * (m : ℤ))
    let M_C := (gradedQuotient (GradedSModule.polyModule K N) (I ⊔ Ideal.span {s}) hJ).twist
      ((n + 1) * (m : ℤ))
    ∃ (A B C : BoundedFDComplex K N) (_ses : BoundedFDComplexSES A B C),
      (∀ i : Fin (N + 1), Nonempty (cohom A i ≃ₗ[K] CechH i M_A)) ∧
      (∀ i : Fin (N + 1), Nonempty (cohom B i ≃ₗ[K] CechH i M_B)) ∧
      (∀ i : Fin (N + 1), Nonempty (cohom C i ≃ₗ[K] CechH i M_C)) := by
  intro hJ M_A M_B M_C
  have : Module.Finite (PolyRing K N) (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
    Module.Finite.quotient (PolyRing K N) I
  have : ∀ i : Fin (N + 1), Module.Finite K (bcCohom (cechBoundedComplex M_A) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_A i).symm
  have : ∀ i : Fin (N + 1), Module.Finite K (bcCohom (cechBoundedComplex M_B) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_B i).symm
  let cses := cechBoundedComplexSES
    (hyperplaneMulS I hI m s hs n) (hyperplaneQuot I hI m s hs n)
    (hyperplaneMulS_injective I hI m s hs n hnzd)
    (hyperplaneQuot_surjective I hI m s hs n)
    (hyperplane_graded_exact I hI m s hs n)
  rcases exists_fd_quasiIso_subcomplex_ses cses with
    ⟨UB, hUB_fin, hUB_closed, hUA_fin, hUC_fin, hUA_closed, hUC_closed,
      ⟨ses₀⟩, hA_bij, hB_bij, hC_bij⟩
  refine ⟨subcomplexToFD (cechBoundedComplex M_A) (fun t => (UB t).comap (cses.f t)) hUA_closed,
    subcomplexToFD (cechBoundedComplex M_B) UB hUB_closed,
    subcomplexToFD (cechBoundedComplex M_C) (fun t => (UB t).map (cses.g t)) hUC_closed,
    ses₀, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(LinearEquiv.ofBijective _ (hA_bij i)).trans (cechBoundedComplex_cohom_equiv M_A i)⟩
  · intro i
    exact ⟨(LinearEquiv.ofBijective _ (hB_bij i)).trans (cechBoundedComplex_cohom_equiv M_B i)⟩
  · intro i
    exact ⟨(LinearEquiv.ofBijective _ (hC_bij i)).trans (cechBoundedComplex_cohom_equiv M_C i)⟩

end HyperplaneSection

/-! ### Section 4: `PolarizedCohomVariety`, Zero-Dimensional Base Case, and `bpf_mul` -/

section ProjSubschemeVariety

variable {K : Type u} [Field K] {N : ℕ}

/-- `K`-rational projective points of `V(I) ⊂ ℙ^N_K` (represented by nonzero homogeneous
coordinate tuples vanishing on `I`). -/
abbrev ProjPoint (I : Ideal (PolyRing K N)) :=
  { x : Fin (N + 1) → K // (∃ i : Fin (N + 1), x i ≠ 0) ∧ ∀ p ∈ I, MvPolynomial.eval x p = 0 }

lemma eval_quot_well_def {I : Ideal (PolyRing K N)} (x : ProjPoint I)
    (i : Fin (N + 1)) (hi : x.1 i ≠ 0)
    {k₁ k₂ : ℕ} {p₁ p₂ : PolyRing K N}
    (heq : (LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I)
        (simplexPow K (vertexSimplex i) k₁) :
        LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) =
      LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I)
        (simplexPow K (vertexSimplex i) k₂)) :
    MvPolynomial.eval x.1 p₁ / (x.1 i) ^ k₁ = MvPolynomial.eval x.1 p₂ / (x.1 i) ^ k₂ := by
  rw [LocalizedModule.mk_eq] at heq
  rcases heq with ⟨⟨_, r, rfl⟩, hr⟩
  have hprod : simplexProd K (vertexSimplex i) = MvPolynomial.X i := by
    unfold simplexProd; rw [Fin.prod_univ_one]; rfl
  change (Submodule.Quotient.mk
      (simplexProd K (vertexSimplex i) ^ r *
        (simplexProd K (vertexSimplex i) ^ k₂ * p₁)) : PolyRing K N ⧸ I) =
    Submodule.Quotient.mk
      (simplexProd K (vertexSimplex i) ^ r *
        (simplexProd K (vertexSimplex i) ^ k₁ * p₂)) at hr
  rw [hprod, Submodule.Quotient.eq] at hr
  have hev : MvPolynomial.eval x.1
      ((MvPolynomial.X i : PolyRing K N) ^ r * ((MvPolynomial.X i : PolyRing K N) ^ k₂ * p₁) -
       (MvPolynomial.X i : PolyRing K N) ^ r * ((MvPolynomial.X i : PolyRing K N) ^ k₁ * p₂)) = 0 :=
    x.2.2 _ hr
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X] at hev
  have h1 : (x.1 i) ^ r * ((x.1 i) ^ k₂ * MvPolynomial.eval x.1 p₁ -
      (x.1 i) ^ k₁ * MvPolynomial.eval x.1 p₂) = 0 := by
    rw [mul_sub]; exact hev
  have h2 : (x.1 i) ^ k₂ * MvPolynomial.eval x.1 p₁ = (x.1 i) ^ k₁ * MvPolynomial.eval x.1 p₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero r hi))
  have hk₁ : (x.1 i) ^ k₁ ≠ 0 := pow_ne_zero k₁ hi
  have hk₂ : (x.1 i) ^ k₂ ≠ 0 := pow_ne_zero k₂ hi
  rw [div_eq_div_iff hk₁ hk₂]
  calc MvPolynomial.eval x.1 p₁ * (x.1 i) ^ k₂
      = (x.1 i) ^ k₂ * MvPolynomial.eval x.1 p₁ := mul_comm _ _
    _ = (x.1 i) ^ k₁ * MvPolynomial.eval x.1 p₂ := h2
    _ = MvPolynomial.eval x.1 p₂ * (x.1 i) ^ k₁ := mul_comm _ _

/-- Point evaluation `LocDegZero ((S/I)(n)) (vertexSimplex i) →ₗ[K] K` at a point `x ∈ V(I)`
with `x_i ≠ 0`. -/
def locDegZeroEvalAt {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (x : ProjPoint I) (i : Fin (N + 1)) (hi : x.1 i ≠ 0) (n : ℤ) :
    LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n) (vertexSimplex i) →ₗ[K] K where
  toFun u :=
    let k := u.prop.choose
    let m : PolyRing K N ⧸ I := u.prop.choose_spec.choose
    let p := (Submodule.Quotient.mk_surjective I m).choose
    MvPolynomial.eval x.1 p / (x.1 i) ^ k
  map_add' u₁ u₂ := by
    let M := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist n
    have hspec : ∀ (u : LocDegZero M (vertexSimplex i)) (k : ℕ) (p : PolyRing K N),
        u.val = LocalizedModule.mk (Submodule.Quotient.mk p : PolyRing K N ⧸ I)
          (simplexPow K (vertexSimplex i) k) →
        MvPolynomial.eval x.1 (Submodule.Quotient.mk_surjective I u.prop.choose_spec.choose).choose /
          (x.1 i) ^ u.prop.choose = MvPolynomial.eval x.1 p / (x.1 i) ^ k := by
      intro u k p hu
      apply eval_quot_well_def x i hi
      rw [(Submodule.Quotient.mk_surjective I u.prop.choose_spec.choose).choose_spec]
      exact u.prop.choose_spec.choose_spec.2.symm.trans hu
    rcases u₁.prop with ⟨k₁, m₁, _, hu₁⟩
    rcases u₂.prop with ⟨k₂, m₂, _, hu₂⟩
    rcases Submodule.Quotient.mk_surjective I m₁ with ⟨p₁, rfl⟩
    rcases Submodule.Quotient.mk_surjective I m₂ with ⟨p₂, rfl⟩
    have hprod : simplexProd K (vertexSimplex i) = MvPolynomial.X i := by
      unfold simplexProd; rw [Fin.prod_univ_one]; rfl
    have hu12 : (u₁ + u₂).val =
        LocalizedModule.mk
          (Submodule.Quotient.mk ((MvPolynomial.X i : PolyRing K N) ^ k₂ * p₁ +
            (MvPolynomial.X i : PolyRing K N) ^ k₁ * p₂) : PolyRing K N ⧸ I)
          (simplexPow K (vertexSimplex i) (k₁ + k₂)) := by
      change (u₁.val + u₂.val :
        LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) = _
      have hu₁' : (u₁.val : LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) =
          LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I) (simplexPow K (vertexSimplex i) k₁) := hu₁
      have hu₂' : (u₂.val : LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) =
          LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I) (simplexPow K (vertexSimplex i) k₂) := hu₂
      rw [hu₁', hu₂']
      refine (LocalizedModule.mk_add_mk (m1 := (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I))
        (m2 := (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I))
        (s1 := simplexPow K (vertexSimplex i) k₁) (s2 := simplexPow K (vertexSimplex i) k₂)).trans ?_
      have hnum : (simplexPow K (vertexSimplex i) k₂ : PolyRing K N) • (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I) +
          (simplexPow K (vertexSimplex i) k₁ : PolyRing K N) • (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I) =
          Submodule.Quotient.mk ((MvPolynomial.X i : PolyRing K N) ^ k₂ * p₁ +
            (MvPolynomial.X i : PolyRing K N) ^ k₁ * p₂) := by
        simp only [coe_simplexPow, hprod]; rfl
      have hden : simplexPow K (vertexSimplex i) k₁ * simplexPow K (vertexSimplex i) k₂ =
          simplexPow K (vertexSimplex i) (k₁ + k₂) := by
        ext; simp [pow_add]
      rw [hden]; exact congrArg (fun z => LocalizedModule.mk z _) hnum
    rw [hspec (u₁ + u₂) (k₁ + k₂) _ hu12, hspec u₁ k₁ p₁ hu₁, hspec u₂ k₂ p₂ hu₂]
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, pow_add]
    have hk₁ : (x.1 i) ^ k₁ ≠ 0 := pow_ne_zero k₁ hi
    have hk₂ : (x.1 i) ^ k₂ ≠ 0 := pow_ne_zero k₂ hi
    field_simp [hk₁, hk₂]
  map_smul' c u := by
    let M := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist n
    have hspec : ∀ (v : LocDegZero M (vertexSimplex i)) (k : ℕ) (p : PolyRing K N),
        v.val = LocalizedModule.mk (Submodule.Quotient.mk p : PolyRing K N ⧸ I)
          (simplexPow K (vertexSimplex i) k) →
        MvPolynomial.eval x.1 (Submodule.Quotient.mk_surjective I v.prop.choose_spec.choose).choose /
          (x.1 i) ^ v.prop.choose = MvPolynomial.eval x.1 p / (x.1 i) ^ k := by
      intro v k p hv
      apply eval_quot_well_def x i hi
      rw [(Submodule.Quotient.mk_surjective I v.prop.choose_spec.choose).choose_spec]
      exact v.prop.choose_spec.choose_spec.2.symm.trans hv
    rcases u.prop with ⟨k, m, _, hu⟩
    rcases Submodule.Quotient.mk_surjective I m with ⟨p, rfl⟩
    have hcu : (c • u).val =
        LocalizedModule.mk (Submodule.Quotient.mk (MvPolynomial.C c * p) : PolyRing K N ⧸ I)
          (simplexPow K (vertexSimplex i) k) := by
      change ((MvPolynomial.C c : PolyRing K N) • u.val :
        LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) = _
      have hu' : (u.val : LocalizedModule (Submonoid.powers (simplexProd K (vertexSimplex i))) (PolyRing K N ⧸ I)) =
          LocalizedModule.mk (Submodule.Quotient.mk p : PolyRing K N ⧸ I) (simplexPow K (vertexSimplex i) k) := hu
      rw [hu']
      exact LocalizedModule.smul'_mk (MvPolynomial.C c : PolyRing K N)
        (Submodule.Quotient.mk p : PolyRing K N ⧸ I) (simplexPow K (vertexSimplex i) k)
    rw [hspec (c • u) k (MvPolynomial.C c * p) hcu, hspec u k p hu]
    simp only [map_mul, MvPolynomial.eval_C, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

lemma locDegZeroEvalAt_mk {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (x : ProjPoint I) (i : Fin (N + 1)) (hi : x.1 i ≠ 0) (n : ℤ)
    (u : LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n) (vertexSimplex i))
    (k : ℕ) (p : PolyRing K N)
    (hu : u.val = LocalizedModule.mk (Submodule.Quotient.mk p : PolyRing K N ⧸ I)
      (simplexPow K (vertexSimplex i) k)) :
    locDegZeroEvalAt hI x i hi n u = MvPolynomial.eval x.1 p / (x.1 i) ^ k := by
  apply eval_quot_well_def x i hi
  rw [(Submodule.Quotient.mk_surjective I u.prop.choose_spec.choose).choose_spec]
  exact u.prop.choose_spec.choose_spec.2.symm.trans hu

/-- Evaluation of global sections `CechH 0 ((S/I)(n))` at all points of `V(I)`. -/
def projCechH0Eval (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℤ) :
    CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n) →ₗ[K]
      (ProjPoint I → K) where
  toFun t x := locDegZeroEvalAt hI x x.2.1.choose x.2.1.choose_spec n
    (t.1 (vertexSimplex x.2.1.choose))
  map_add' _ _ := funext fun x => map_add (locDegZeroEvalAt hI x _ _ n) _ _
  map_smul' c _ := funext fun x => map_smul (locDegZeroEvalAt hI x _ _ n) c _

/-- Multiplication on `LocDegZero` for the graded ring `S ⧸ I`. -/
def locDegZeroMul {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {q : ℕ} (σ : Simplex N q) {a b : ℤ}
    (u : LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist a) σ)
    (v : LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist b) σ) :
    LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (a + b)) σ :=
  let ku := u.prop.choose
  let hmu := u.prop.choose_spec.choose_spec.1
  let kv := v.prop.choose
  let hmv := v.prop.choose_spec.choose_spec.1
  let pu : PolyRing K N := hmu.choose
  let hpu_mem := hmu.choose_spec.1
  let pv : PolyRing K N := hmv.choose
  let hpv_mem := hmv.choose_spec.1
  have hprod_mem : (Submodule.Quotient.mk (pu * pv) : PolyRing K N ⧸ I) ∈
      ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (a + b)).piece
        (((ku + kv : ℕ) : ℤ) * (q + 1)) := by
    refine ⟨pu * pv, ?_, rfl⟩
    change pu * pv ∈ (GradedSModule.polyModule K N).piece
      (((ku + kv : ℕ) : ℤ) * (q + 1) + (a + b))
    have hpu' : pu ∈ (GradedSModule.polyModule K N).piece ((ku : ℤ) * (q + 1) + a) := hpu_mem
    have hpv' : pv ∈ (GradedSModule.polyModule K N).piece ((kv : ℤ) * (q + 1) + b) := hpv_mem
    by_cases h1 : 0 ≤ (ku : ℤ) * (q + 1) + a
    · simp only [GradedSModule.polyModule, h1, ↓reduceIte] at hpu'
      have hsm := (GradedSModule.polyModule K N).smul_homogeneous hpu'
        ((kv : ℤ) * (q + 1) + b) hpv'
      have heq : (kv : ℤ) * (q + 1) + b + (((ku : ℤ) * (q + 1) + a).toNat : ℤ) =
          ((ku + kv : ℕ) : ℤ) * (q + 1) + (a + b) := by
        rw [Int.toNat_of_nonneg h1]; push_cast; ring
      rwa [heq] at hsm
    · simp only [GradedSModule.polyModule, h1, ↓reduceIte] at hpu'
      have hpu0 : pu = 0 := hpu'
      rw [hpu0, zero_mul]
      exact ((GradedSModule.polyModule K N).piece _).zero_mem
  LocDegZero.mkFrac (ku + kv) (Submodule.Quotient.mk (pu * pv) : PolyRing K N ⧸ I) hprod_mem

lemma locDegZeroMul_eq_of_mk {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {q : ℕ} (σ : Simplex N q) {a b : ℤ}
    (u : LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist a) σ)
    (v : LocDegZero ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist b) σ)
    {k₁ k₂ : ℕ} {p₁ p₂ : PolyRing K N}
    (hu : u.val = LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I)
      (simplexPow K σ k₁))
    (hv : v.val = LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I)
      (simplexPow K σ k₂)) :
    (locDegZeroMul hI σ u v).val =
      LocalizedModule.mk (Submodule.Quotient.mk (p₁ * p₂) : PolyRing K N ⧸ I)
        (simplexPow K σ (k₁ + k₂)) := by
  let ku := u.prop.choose
  let hmu := u.prop.choose_spec.choose_spec.1
  let kv := v.prop.choose
  let hmv := v.prop.choose_spec.choose_spec.1
  let pu : PolyRing K N := hmu.choose
  let pv : PolyRing K N := hmv.choose
  have hpu_mk : (Submodule.Quotient.mk pu : PolyRing K N ⧸ I) = u.prop.choose_spec.choose :=
    hmu.choose_spec.2
  have hpv_mk : (Submodule.Quotient.mk pv : PolyRing K N ⧸ I) = v.prop.choose_spec.choose :=
    hmv.choose_spec.2
  have hu_eq : (LocalizedModule.mk (Submodule.Quotient.mk pu : PolyRing K N ⧸ I)
      (simplexPow K σ ku) :
      LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N ⧸ I)) =
      LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing K N ⧸ I) (simplexPow K σ k₁) := by
    rw [hpu_mk]; exact u.prop.choose_spec.choose_spec.2.symm.trans hu
  have hv_eq : (LocalizedModule.mk (Submodule.Quotient.mk pv : PolyRing K N ⧸ I)
      (simplexPow K σ kv) :
      LocalizedModule (Submonoid.powers (simplexProd K σ)) (PolyRing K N ⧸ I)) =
      LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing K N ⧸ I) (simplexPow K σ k₂) := by
    rw [hpv_mk]; exact v.prop.choose_spec.choose_spec.2.symm.trans hv
  rw [LocalizedModule.mk_eq] at hu_eq hv_eq
  rcases hu_eq with ⟨⟨_, r₁, rfl⟩, hr₁⟩
  rcases hv_eq with ⟨⟨_, r₂, rfl⟩, hr₂⟩
  change (Submodule.Quotient.mk (simplexProd K σ ^ r₁ * (simplexProd K σ ^ k₁ * pu)) :
      PolyRing K N ⧸ I) =
    Submodule.Quotient.mk (simplexProd K σ ^ r₁ * (simplexProd K σ ^ ku * p₁)) at hr₁
  change (Submodule.Quotient.mk (simplexProd K σ ^ r₂ * (simplexProd K σ ^ k₂ * pv)) :
      PolyRing K N ⧸ I) =
    Submodule.Quotient.mk (simplexProd K σ ^ r₂ * (simplexProd K σ ^ kv * p₂)) at hr₂
  rw [Submodule.Quotient.eq] at hr₁ hr₂
  change LocalizedModule.mk (Submodule.Quotient.mk (pu * pv) : PolyRing K N ⧸ I)
      (simplexPow K σ (ku + kv)) = _
  rw [LocalizedModule.mk_eq]
  refine ⟨simplexPow K σ (r₁ + r₂), ?_⟩
  change (Submodule.Quotient.mk
      (simplexProd K σ ^ (r₁ + r₂) * (simplexProd K σ ^ (k₁ + k₂) * (pu * pv))) :
      PolyRing K N ⧸ I) =
    Submodule.Quotient.mk
      (simplexProd K σ ^ (r₁ + r₂) * (simplexProd K σ ^ (ku + kv) * (p₁ * p₂)))
  rw [Submodule.Quotient.eq]
  have h1 : simplexProd K σ ^ (r₁ + r₂) * (simplexProd K σ ^ (k₁ + k₂) * (pu * pv)) -
      simplexProd K σ ^ (r₁ + r₂) * (simplexProd K σ ^ (ku + kv) * (p₁ * p₂)) =
      (simplexProd K σ ^ r₁ * (simplexProd K σ ^ k₁ * pu) -
        simplexProd K σ ^ r₁ * (simplexProd K σ ^ ku * p₁)) *
        (simplexProd K σ ^ r₂ * (simplexProd K σ ^ k₂ * pv)) +
      (simplexProd K σ ^ r₁ * (simplexProd K σ ^ ku * p₁)) *
        (simplexProd K σ ^ r₂ * (simplexProd K σ ^ k₂ * pv) -
          simplexProd K σ ^ r₂ * (simplexProd K σ ^ kv * p₂)) := by
    simp only [pow_add]; ring
  rw [h1]
  exact I.add_mem (I.mul_mem_right _ hr₁) (I.mul_mem_left _ hr₂)

/-- Product of two global sections `CechH 0 ((S/I)(a))` and `CechH 0 ((S/I)(b))`. -/
def cechH0Mul {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) {a b : ℤ}
    (t₁ : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist a))
    (t₂ : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist b)) :
    CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (a + b)) :=
  ⟨fun σ => locDegZeroMul hI σ (t₁.1 σ) (t₂.1 σ), by
    ext τ
    change (∑ j : Fin 2, ((-1 : K) ^ (j : ℕ)) •
      LocDegZero.resMap _ τ j (locDegZeroMul hI (face τ j) (t₁.1 (face τ j)) (t₂.1 (face τ j)))).val = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      LocDegZero.val_add, LocDegZero.val_neg]
    have hcoc₁ : LocDegZero.resMap _ τ 0 (t₁.1 (face τ 0)) = LocDegZero.resMap _ τ 1 (t₁.1 (face τ 1)) := by
      have h0 : cechDiff _ 0 t₁.1 τ = 0 := congrFun t₁.2 τ
      change ∑ j : Fin 2, ((-1 : K) ^ (j : ℕ)) • LocDegZero.resMap _ τ j (t₁.1 (face τ j)) = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have hcoc₂ : LocDegZero.resMap _ τ 0 (t₂.1 (face τ 0)) = LocDegZero.resMap _ τ 1 (t₂.1 (face τ 1)) := by
      have h0 : cechDiff _ 0 t₂.1 τ = 0 := congrFun t₂.2 τ
      change ∑ j : Fin 2, ((-1 : K) ^ (j : ℕ)) • LocDegZero.resMap _ τ j (t₂.1 (face τ j)) = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have hres_mul : ∀ j : Fin 2,
        (LocDegZero.resMap _ τ j
          (locDegZeroMul hI (face τ j) (t₁.1 (face τ j)) (t₂.1 (face τ j)))).val =
        (locDegZeroMul hI τ (LocDegZero.resMap _ τ j (t₁.1 (face τ j)))
          (LocDegZero.resMap _ τ j (t₂.1 (face τ j)))).val := by
      intro j
      rcases (t₁.1 (face τ j)).prop with ⟨k₁, m₁, _, hu₁⟩
      rcases (t₂.1 (face τ j)).prop with ⟨k₂, m₂, _, hu₂⟩
      rcases Submodule.Quotient.mk_surjective I m₁ with ⟨p₁, rfl⟩
      rcases Submodule.Quotient.mk_surjective I m₂ with ⟨p₂, rfl⟩
      have h1 := locDegZeroMul_eq_of_mk hI (face τ j) (t₁.1 (face τ j)) (t₂.1 (face τ j)) hu₁ hu₂
      let Ma := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist a
      let Mb := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist b
      let Mab := (gradedQuotient (GradedSModule.polyModule K N) I hI).twist (a + b)
      have hr₁ : (LocDegZero.resMap Ma τ j (t₁.1 (face τ j))).val =
          LocalizedModule.mk (Submodule.Quotient.mk ((MvPolynomial.X (τ j) : PolyRing K N) ^ k₁ * p₁) :
            PolyRing K N ⧸ I) (simplexPow K τ k₁) := by
        change LocDegZero.resLoc Ma τ j (t₁.1 (face τ j)).val = _
        rw [hu₁]
        exact LocDegZero.resLoc_mk Ma τ j k₁ (Submodule.Quotient.mk p₁ : Ma.carrier)
      have hr₂ : (LocDegZero.resMap Mb τ j (t₂.1 (face τ j))).val =
          LocalizedModule.mk (Submodule.Quotient.mk ((MvPolynomial.X (τ j) : PolyRing K N) ^ k₂ * p₂) :
            PolyRing K N ⧸ I) (simplexPow K τ k₂) := by
        change LocDegZero.resLoc Mb τ j (t₂.1 (face τ j)).val = _
        rw [hu₂]
        exact LocDegZero.resLoc_mk Mb τ j k₂ (Submodule.Quotient.mk p₂ : Mb.carrier)
      have h2 := locDegZeroMul_eq_of_mk hI τ (LocDegZero.resMap Ma τ j (t₁.1 (face τ j)))
        (LocDegZero.resMap Mb τ j (t₂.1 (face τ j))) hr₁ hr₂
      change LocDegZero.resLoc Mab τ j (locDegZeroMul hI (face τ j) _ _).val = _
      rw [h1, h2]
      refine (LocDegZero.resLoc_mk Mab τ j (k₁ + k₂) (Submodule.Quotient.mk (p₁ * p₂) : Mab.carrier)).trans ?_
      have hnum : ((MvPolynomial.X (τ j) : PolyRing K N) ^ (k₁ + k₂)) •
          (Submodule.Quotient.mk (p₁ * p₂) : PolyRing K N ⧸ I) =
          Submodule.Quotient.mk (((MvPolynomial.X (τ j) : PolyRing K N) ^ k₁ * p₁) *
            ((MvPolynomial.X (τ j) : PolyRing K N) ^ k₂ * p₂)) := by
        change (Submodule.Quotient.mk ((MvPolynomial.X (τ j) : PolyRing K N) ^ (k₁ + k₂) * (p₁ * p₂)) :
            PolyRing K N ⧸ I) = _
        congr 1; rw [pow_add]; ring
      exact congrArg (fun z => LocalizedModule.mk z (simplexPow K τ (k₁ + k₂))) hnum
    rw [hres_mul 0, hres_mul 1, hcoc₁, hcoc₂, add_neg_cancel]⟩

lemma projCechH0Eval_mul {I : Ideal (PolyRing K N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) {a b : ℤ}
    (t₁ : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist a))
    (t₂ : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist b))
    (x : ProjPoint I) :
    projCechH0Eval I hI (a + b) (cechH0Mul hI t₁ t₂) x =
      projCechH0Eval I hI a t₁ x * projCechH0Eval I hI b t₂ x := by
  let i := x.2.1.choose
  have hi : x.1 i ≠ 0 := x.2.1.choose_spec
  rcases (t₁.1 (vertexSimplex i)).prop with ⟨k₁, m₁, _, hu₁⟩
  rcases (t₂.1 (vertexSimplex i)).prop with ⟨k₂, m₂, _, hu₂⟩
  rcases Submodule.Quotient.mk_surjective I m₁ with ⟨p₁, rfl⟩
  rcases Submodule.Quotient.mk_surjective I m₂ with ⟨p₂, rfl⟩
  have hmul := locDegZeroMul_eq_of_mk hI (vertexSimplex i)
    (t₁.1 (vertexSimplex i)) (t₂.1 (vertexSimplex i)) hu₁ hu₂
  change locDegZeroEvalAt hI x i hi (a + b) (locDegZeroMul hI (vertexSimplex i) _ _) =
    locDegZeroEvalAt hI x i hi a (t₁.1 (vertexSimplex i)) *
    locDegZeroEvalAt hI x i hi b (t₂.1 (vertexSimplex i))
  rw [locDegZeroEvalAt_mk hI x i hi (a + b) _ (k₁ + k₂) (p₁ * p₂) hmul,
    locDegZeroEvalAt_mk hI x i hi a _ k₁ p₁ hu₁,
    locDegZeroEvalAt_mk hI x i hi b _ k₂ p₂ hu₂]
  simp only [map_mul, pow_add, div_mul_div_comm]

/-- The concrete `BlowupAmplenessBridge.PolarizedCohomVariety K N` attached to a closed
projective subscheme `V(I) ⊂ ℙ^N_K` of dimension `d`. -/
def projSubschemeVariety (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ) :
    PolarizedCohomVariety K N where
  dim := d
  Pt := ProjPoint I
  complex n := projIdealComplex I hI n
  ev n := (projCechH0Eval I hI n).comp (projIdealComplex_cohom_equiv I hI n 0).toLinearMap

/-- **Required Theorem 3a (`dim_zero_proj_vanishing`):**
Every closed projective subscheme `V(I) ⊂ ℙ^N_K` (in particular, every 0-dimensional closed
subscheme `V(I)`) satisfies `BlowupAmplenessBridge.HasHigherVanishing`. -/
theorem dim_zero_proj_vanishing (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) :
    HasHigherVanishing (projSubschemeVariety I hI 0) := by
  have : Module.Finite (PolyRing K N) (gradedQuotient (GradedSModule.polyModule K N) I hI).carrier :=
    Module.Finite.quotient (PolyRing K N) I
  rcases CechSerre.serre_vanishing (gradedQuotient (GradedSModule.polyModule K N) I hI) with
    ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn q hq => ?_⟩
  have hsub : Subsingleton
      (CechH (q : ℕ) ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n)) :=
    hn₀ n hn (q : ℕ) hq
  exact (projIdealComplex_cohom_equiv I hI n q).toEquiv.subsingleton

/-- For a 0-dimensional closed subscheme `V(I) ⊂ ℙ^N_K` whose global sections eventually have
constant dimension `degV`, the Euler characteristic stabilizes to `degV`. -/
theorem dim_zero_proj_eulerChar_eq (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (degV : ℕ)
    (hconst : ∃ n₁ : ℤ, ∀ n ≥ n₁,
      Module.finrank K
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n)) = degV) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀,
      eulerChar ((projSubschemeVariety I hI 0).complex n) = (degV : ℤ) := by
  rcases dim_zero_proj_vanishing I hI with ⟨n_v, hn_v⟩
  rcases hconst with ⟨n₁, hn₁⟩
  refine ⟨max n_v n₁, fun n hn => ?_⟩
  rw [eulerChar_eq_h0_of_higher_vanishing _ (hn_v n (le_trans (le_max_left _ _) hn))]
  have hfin : Module.finrank K (cohom ((projSubschemeVariety I hI 0).complex n) 0) =
      Module.finrank K (CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist n)) :=
    (projIdealComplex_cohom_equiv I hI n 0).finrank_eq
  rw [hfin, hn₁ n (le_trans (le_max_right _ _) hn)]

/-- **Required Theorem 3b (`dim_zero_proj_bpf`):**
`O(1)` is base-point-free on `projSubschemeVariety I hI d` (in particular for `d = 0`). -/
theorem dim_zero_proj_bpf (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ) :
    IsBasePointFree (projSubschemeVariety I hI d) 1 := by
  intro x
  let i := x.2.1.choose
  have hi : x.1 i ≠ 0 := x.2.1.choose_spec
  let pX : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩
  let t : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist 1) :=
    cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist 1)
      (polyDegToCechH0 K N 1 pX)
  refine ⟨(projIdealComplex_cohom_equiv I hI 1 0).symm t, ?_⟩
  have hcancel : (projIdealComplex_cohom_equiv I hI 1 0)
      ((projIdealComplex_cohom_equiv I hI 1 0).symm t) = t :=
    (projIdealComplex_cohom_equiv I hI 1 0).apply_symm_apply t
  change projCechH0Eval I hI 1 ((projIdealComplex_cohom_equiv I hI 1 0)
    ((projIdealComplex_cohom_equiv I hI 1 0).symm t)) x ≠ 0
  rw [hcancel]
  change locDegZeroEvalAt hI x i hi 1 (t.1 (vertexSimplex i)) ≠ 0
  have ht_mk : (t.1 (vertexSimplex i)).val =
      LocalizedModule.mk (Submodule.Quotient.mk (MvPolynomial.X i) : PolyRing K N ⧸ I)
        (simplexPow K (vertexSimplex i) 0) := by
    change LocDegZero.mapLoc ((gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist 1)
        (vertexSimplex i) (LocalizedModule.mk (MvPolynomial.X i) (simplexPow K (vertexSimplex i) 0)) = _
    exact LocDegZero.mapLoc_mk ((gradedQuotientMk (GradedSModule.polyModule K N) I hI).twist 1)
      (vertexSimplex i) (MvPolynomial.X i) (simplexPow K (vertexSimplex i) 0)
  rw [locDegZeroEvalAt_mk hI x i hi 1 _ 0 (MvPolynomial.X i) ht_mk]
  simpa using hi

/-- **Required Theorem 3c (`projSubscheme_bpf_mul`):**
Tensor powers of base-point-free line bundles on `projSubschemeVariety I hI d` remain
base-point-free (`bpf_mul` of `NakaiMoishezonSystem`). -/
theorem projSubscheme_bpf_mul (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ)
    {k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l)
    (hbpf : IsBasePointFree (projSubschemeVariety I hI d) (k : ℤ)) :
    IsBasePointFree (projSubschemeVariety I hI d) ((l * k : ℕ) : ℤ) := by
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ x : ProjPoint I,
      ∃ t : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist ((n * k : ℕ) : ℤ)),
        projCechH0Eval I hI ((n * k : ℕ) : ℤ) t x ≠ 0 := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ x
      cases n with
      | zero =>
        rcases hbpf x with ⟨s, hs⟩
        have h1k : (((0 + 1) * k : ℕ) : ℤ) = (k : ℤ) := by simp
        rw [h1k]
        exact ⟨(projIdealComplex_cohom_equiv I hI (k : ℤ) 0) s, hs⟩
      | succ n' =>
        rcases ih (Nat.succ_pos n') x with ⟨t₁, ht₁⟩
        rcases hbpf x with ⟨s₂, hs₂⟩
        let t₂ := (projIdealComplex_cohom_equiv I hI (k : ℤ) 0) s₂
        have ht₂ : projCechH0Eval I hI (k : ℤ) t₂ x ≠ 0 := hs₂
        have heq : (((n' + 1) * k : ℕ) : ℤ) + (k : ℤ) = (((n' + 2) * k : ℕ) : ℤ) := by
          push_cast; ring
        have hmul_ne : projCechH0Eval I hI (((n' + 1) * k : ℕ) : ℤ) t₁ x *
            projCechH0Eval I hI (k : ℤ) t₂ x ≠ 0 := mul_ne_zero ht₁ ht₂
        rw [← projCechH0Eval_mul hI t₁ t₂ x] at hmul_ne
        rw [← heq]
        exact ⟨cechH0Mul hI t₁ t₂, hmul_ne⟩
  intro x
  rcases hpow l hl x with ⟨t, ht⟩
  refine ⟨(projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0).symm t, ?_⟩
  have hcancel : (projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0)
      ((projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0).symm t) = t :=
    (projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0).apply_symm_apply t
  change projCechH0Eval I hI ((l * k : ℕ) : ℤ)
    ((projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0)
      ((projIdealComplex_cohom_equiv I hI ((l * k : ℕ) : ℤ) 0).symm t)) x ≠ 0
  rw [hcancel]
  exact ht

end ProjSubschemeVariety


/-! ### Section 5: Finite Pushforward Graded Modules & Cover-Independence Cohomology Comparison -/

section FinitePushforward

variable {K : Type u} [Field K] {N : ℕ}

/-! #### 5.1 Graded Pushforward Homomorphism and Finiteness over `PolyRing K r` -/

/-- The `K`-algebra homomorphism `PolyRing K r →ₐ[K] PolyRing K N ⧸ I` sending `Y_l ↦ [s_l]`. -/
def pushforwardAlgHom (I : Ideal (PolyRing K N)) {r : ℕ} (s : Fin (r + 1) → PolyRing K N) :
    PolyRing K r →ₐ[K] PolyRing K N ⧸ I :=
  (Ideal.Quotient.mkₐ K I).comp (MvPolynomial.aeval s)

lemma pushforwardAlgHom_X (I : Ideal (PolyRing K N)) {r : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (l : Fin (r + 1)) :
    pushforwardAlgHom I s (MvPolynomial.X l) = Ideal.Quotient.mk I (s l) := by
  simp [pushforwardAlgHom]

/-- Homogeneous component of a product `c * q` where `q` is homogeneous of degree `k`. -/
lemma homogeneousComponent_mul_homogeneous {c q : PolyRing K N} {k : ℕ}
    (hq : q.IsHomogeneous k) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (c * q) =
      if k ≤ d then MvPolynomial.homogeneousComponent (d - k) c * q else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent c]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ i ∈ Finset.range (c.totalDegree + 1),
      MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i c * q) =
        if d = i + k then MvPolynomial.homogeneousComponent i c * q else 0 := by
    intro i _
    have hhom : (MvPolynomial.homogeneousComponent i c * q).IsHomogeneous (i + k) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i c).mul hq
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hkd
  · by_cases hmem : d - k ∈ Finset.range (c.totalDegree + 1)
    · rw [Finset.sum_eq_single (d - k)]
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
      · intro i _ hne
        have hne' : d ≠ i + k := by omega
        simp [hne']
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · have hzero : MvPolynomial.homogeneousComponent (d - k) c = 0 := by
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
          split_ifs with hdeg
          · by_contra hne
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have hsum : (e.sum fun _ a => a) = d - k := hdeg
            exact hmem (Finset.mem_range.mpr (by omega))
          · rfl
        rw [hzero, zero_mul]
      · intro i hi
        have hlt : i < c.totalDegree + 1 := Finset.mem_range.mp hi
        have hge : c.totalDegree + 1 ≤ d - k := by
          rw [Finset.mem_range] at hmem; omega
        have hne' : d ≠ i + k := by omega
        simp [hne']
  · apply Finset.sum_eq_zero
    intro i _
    have hne' : d ≠ i + k := by omega
    simp [hne']

/-- `pushforwardAlgHom I s` maps degree-`d` homogeneous polynomials in `PolyRing K r` into
the `(d * k)`-th graded piece of `S ⧸ I`. -/
lemma pushforwardAlgHom_mem_piece (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (s : Fin (r + 1) → PolyRing K N) (hs : ∀ l, (s l).IsHomogeneous k)
    {d : ℕ} {P : PolyRing K r} (hP : P.IsHomogeneous d) :
    pushforwardAlgHom I s P ∈
      (gradedQuotient (GradedSModule.polyModule K N) I hI).piece ((d * k : ℕ) : ℤ) := by
  have haeval : (MvPolynomial.aeval s P).IsHomogeneous (d * k) := by
    rw [P.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro α hα
    have hdeg : ∑ l ∈ α.support, α l = d := by
      have h1 := hP (MvPolynomial.mem_support_iff.mp hα)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    have hC : (MvPolynomial.aeval s (MvPolynomial.C (P.coeff α))).IsHomogeneous 0 := by
      simpa [MvPolynomial.algebraMap_eq] using MvPolynomial.isHomogeneous_C (Fin (N + 1)) (P.coeff α)
    have hprod : (∏ l ∈ α.support, MvPolynomial.aeval s ((MvPolynomial.X l : PolyRing K r) ^ α l)).IsHomogeneous
        (∑ l ∈ α.support, α l * k) := by
      apply MvPolynomial.IsHomogeneous.prod
      intro l _
      rw [map_pow, MvPolynomial.aeval_X]
      simpa [Nat.mul_comm] using (hs l).pow (α l)
    rw [← Finset.sum_mul, hdeg] at hprod
    simpa using hC.mul hprod
  refine ⟨MvPolynomial.aeval s P, ?_, rfl⟩
  change MvPolynomial.aeval s P ∈
    (if 0 ≤ ((d * k : ℕ) : ℤ) then
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((d * k : ℕ) : ℤ).toNat else ⊥)
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact haeval

/-- **Finiteness of `S ⧸ I` over `PolyRing K r` (`finite_quotient_over_polyRing`):**
If `s_0, ..., s_r ∈ S_k` (`k ≥ 1`) have no common zeros on `V(I)` (i.e. `∀ i, X_i^e ∈ I + ⟨s⟩`),
then `S ⧸ I` is a finitely generated `PolyRing K r`-module via `pushforwardAlgHom I s`. -/
theorem finite_quotient_over_polyRing (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s)) :
    @Module.Finite (PolyRing K r) (PolyRing K N ⧸ I) _ _
      (Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom) := by
  classical
  let : Module (PolyRing K r) (PolyRing K N ⧸ I) :=
    Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom
  rcases hncz with ⟨e, he⟩
  let e' : ℕ := e + 1
  have he' : ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e' ∈ I ⊔ Ideal.span (Set.range s) := fun i => by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ (he i)
  let D : ℕ := (N + 1) * e'
  have hmem_high : ∀ (d : ℕ) (p : PolyRing K N), D ≤ d → p.IsHomogeneous d →
      p ∈ I ⊔ Ideal.span (Set.range s) := by
    intro d p hd hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro α hα
    have hdeg : ∑ i : Fin (N + 1), α i = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hα)
      rw [Finsupp.weight_apply] at h1
      have hsum : (α.sum fun _ b => b) = ∑ i : Fin (N + 1), α i :=
        Finsupp.sum_fintype α (fun _ b => b) (fun _ => rfl)
      simpa [hsum] using h1
    have hex : ∃ i : Fin (N + 1), e' ≤ α i := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ i : Fin (N + 1), α i ≤ ∑ _i : Fin (N + 1), e :=
        Finset.sum_le_sum fun i _ => by have := hall i; omega
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
      have : (N + 1) * e < (N + 1) * e' := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self e) (Nat.succ_pos N)
      omega
    rcases hex with ⟨i, hi⟩
    have hmon : MvPolynomial.monomial α (p.coeff α) =
        MvPolynomial.monomial (α - Finsupp.single i e') (p.coeff α) *
          (MvPolynomial.X i : PolyRing K N) ^ e' := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun β => MvPolynomial.monomial β (p.coeff α)) ?_
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji, add_zero, Nat.sub_zero]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (he' i)
  have hgen_d : ∀ d : Fin D, ∃ (n : ℕ) (v : Fin n → MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d.val),
      Submodule.span K (Set.range v) = ⊤ :=
    fun d => Module.Finite.exists_fin
  choose ng vg hvg using hgen_d
  let G : Set (PolyRing K N ⧸ I) :=
    Set.range (fun p : (d : Fin D) × Fin (ng d) =>
      (Ideal.Quotient.mk I (vg p.1 p.2).1 : PolyRing K N ⧸ I))
  have hG_fin : G.Finite := Set.finite_range _
  let L : Submodule (PolyRing K r) (PolyRing K N ⧸ I) := Submodule.span (PolyRing K r) G
  have hlow : ∀ (d : ℕ) (hd : d < D) (p : PolyRing K N) (hp : p.IsHomogeneous d),
      (Ideal.Quotient.mk I p : PolyRing K N ⧸ I) ∈ L := by
    intro d hd p hp
    let d' : Fin D := ⟨d, hd⟩
    have hmem : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K d'.val) ∈
        Submodule.span K (Set.range (vg d')) := by rw [hvg d']; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hpeq : ∑ i : Fin (ng d'), MvPolynomial.C (c i) * (vg d' i).1 = p := by
      have h1 := congrArg Subtype.val hc
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      simpa [MvPolynomial.smul_eq_C_mul] using h1
    rw [← hpeq, map_sum]
    apply Submodule.sum_mem
    intro i _
    have hsm : (Ideal.Quotient.mk I (MvPolynomial.C (c i) * (vg d' i).1) : PolyRing K N ⧸ I) =
        (MvPolynomial.C (c i) : PolyRing K r) •
          (Ideal.Quotient.mk I (vg d' i).1 : PolyRing K N ⧸ I) := by
      change Ideal.Quotient.mk I (MvPolynomial.C (c i) * (vg d' i).1) =
        pushforwardAlgHom I s (MvPolynomial.C (c i)) * Ideal.Quotient.mk I (vg d' i).1
      rw [map_mul]
      congr 1
      simp only [pushforwardAlgHom, AlgHom.comp_apply, MvPolynomial.aeval_C,
        Ideal.Quotient.mkₐ_eq_mk]; rfl
    rw [hsm]
    exact L.smul_mem _ (Submodule.subset_span ⟨⟨d', i⟩, rfl⟩)
  have hall_deg : ∀ (d : ℕ) (p : PolyRing K N), p.IsHomogeneous d →
      (Ideal.Quotient.mk I p : PolyRing K N ⧸ I) ∈ L := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hp
      by_cases hlt : d < D
      · exact hlow d hlt p hp
      · have hge : D ≤ d := Nat.le_of_not_lt hlt
        have hp_mem := hmem_high d p hge hp
        rcases Submodule.mem_sup.mp hp_mem with ⟨a, ha, b, hb, hab⟩
        rw [Ideal.mem_span_range_iff_exists_fun] at hb
        rcases hb with ⟨c, hc⟩
        have hcomp := congrArg (MvPolynomial.homogeneousComponent d) (hab.symm.trans (by rw [← hc]))
        rw [MvPolynomial.homogeneousComponent_of_mem hp] at hcomp
        simp only [↓reduceIte, map_add, map_sum] at hcomp
        have ha_d : MvPolynomial.homogeneousComponent d a ∈ I := by
          have := hI (d : ℤ) ha
          simp only [GradedSModule.polyModule, Int.natCast_nonneg, ↓reduceIte,
            Int.toNat_natCast] at this
          exact this
        have hq_eq : (Ideal.Quotient.mk I p : PolyRing K N ⧸ I) =
            ∑ l : Fin (r + 1), Ideal.Quotient.mk I
              (MvPolynomial.homogeneousComponent d (c l * s l)) := by
          rw [hcomp, map_add, map_sum, (Ideal.Quotient.eq_zero_iff_mem).mpr ha_d, zero_add]
        rw [hq_eq]
        apply Submodule.sum_mem
        intro l _
        rw [homogeneousComponent_mul_homogeneous (hs l) d]
        split_ifs with hkd
        · have hsm : (Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (d - k) (c l) * s l) :
              PolyRing K N ⧸ I) =
              (MvPolynomial.X l : PolyRing K r) •
                (Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (d - k) (c l)) :
                  PolyRing K N ⧸ I) := by
            change Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (d - k) (c l) * s l) =
              pushforwardAlgHom I s (MvPolynomial.X l) *
                Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent (d - k) (c l))
            rw [pushforwardAlgHom_X, ← map_mul, mul_comm]
          rw [hsm]
          exact L.smul_mem _ (ih (d - k) (by omega) _
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - k) (c l)))
        · rw [map_zero]; exact L.zero_mem
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using Submodule.Quotient.induction_on with
    | H p =>
      change (Ideal.Quotient.mk I p : PolyRing K N ⧸ I) ∈ L
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      exact Submodule.sum_mem _ fun d _ =>
        hall_deg d _ (MvPolynomial.homogeneousComponent_isHomogeneous d p)
  exact Module.finite_def.mpr (hL_top ▸ Submodule.fg_span hG_fin)

/-! #### 5.2 The `k` Residue-Class Pushforward Graded Modules `M j` (`j : Fin k`) -/

/-- Carrier of the `j`-th pushforward graded `PolyRing K r`-module: elements of `S ⧸ I`
supported in degrees `≡ j (mod k)`. -/
def pushforwardSubmodule (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (s : Fin (r + 1) → PolyRing K N) (hs : ∀ l, (s l).IsHomogeneous k)
    (j : Fin k) :
    @Submodule (PolyRing K r) (PolyRing K N ⧸ I) _ _
      (Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom) :=
  letI : Module (PolyRing K r) (PolyRing K N ⧸ I) :=
    Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom
  let M := gradedQuotient (GradedSModule.polyModule K N) I hI
  { carrier := { x : PolyRing K N ⧸ I | ∀ d : ℤ, M.proj d x ≠ 0 → ∃ n : ℤ, d = n * (k : ℤ) + (j : ℤ) }
    zero_mem' := fun d h => absurd (map_zero (M.proj d)) h
    add_mem' := fun {x y} hx hy d hd => by
      have hadd : M.proj d (x + y) = M.proj d x + M.proj d y := map_add (M.proj d) x y
      rw [hadd] at hd
      by_cases h1 : M.proj d x = 0
      · rw [h1, zero_add] at hd; exact hy d hd
      · exact hx d h1
    smul_mem' := fun P {x} hx d hd => by
      let projQ : ℤ → (PolyRing K N ⧸ I) → (PolyRing K N ⧸ I) := fun e y => M.proj e y
      change M.proj d (pushforwardAlgHom I s P * x) ≠ 0 at hd
      have hx_sum : x = ∑ e ∈ (M.proj_support x).toFinset, projQ e x :=
        (M.sum_proj_eq_self x).symm
      have hdecomp : pushforwardAlgHom I s P * x =
          ∑ m ∈ Finset.range (P.totalDegree + 1),
            ∑ e ∈ (M.proj_support x).toFinset,
              pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) * projQ e x := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [hx_sum]
        rw [Finset.mul_sum]
      have hms1 : M.proj d (pushforwardAlgHom I s P * x) =
          ∑ m ∈ Finset.range (P.totalDegree + 1),
            M.proj d (∑ e ∈ (M.proj_support x).toFinset,
              pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) * projQ e x) := by
        rw [hdecomp]; exact map_sum (M.proj d) _ _
      rw [hms1] at hd
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have hms2 : M.proj d (∑ e ∈ (M.proj_support x).toFinset,
            pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) * projQ e x) =
          ∑ e ∈ (M.proj_support x).toFinset,
            M.proj d (pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) * projQ e x) :=
        map_sum (M.proj d) _ _
      rw [hms2] at hm
      obtain ⟨e, he, hme⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have he_ne : M.proj e x ≠ 0 := (Set.Finite.mem_toFinset _).mp he
      rcases hx e he_ne with ⟨n, rfl⟩
      have hP_mem := pushforwardAlgHom_mem_piece I hI s hs
        (MvPolynomial.homogeneousComponent_isHomogeneous m P)
      have hprod_mem : (pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) *
            projQ (n * (k : ℤ) + (j : ℤ)) x : M.carrier) ∈
          M.piece ((n + (m : ℤ)) * (k : ℤ) + (j : ℤ)) := by
        rcases hP_mem with ⟨p_h, hp_h, hp_eq⟩
        let p_h' : PolyRing K N := p_h
        have hmx : M.proj (n * (k : ℤ) + (j : ℤ)) x ∈ M.piece (n * (k : ℤ) + (j : ℤ)) := M.proj_mem _ _
        have hhom_p : p_h'.IsHomogeneous (m * k) := by
          have hnn : (0 : ℤ) ≤ ((m * k : ℕ) : ℤ) := Int.natCast_nonneg _
          change p_h' ∈ (if 0 ≤ ((m * k : ℕ) : ℤ) then
            MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K ((m * k : ℕ) : ℤ).toNat else ⊥) at hp_h
          simp only [hnn, ↓reduceIte, Int.toNat_natCast] at hp_h
          exact hp_h
        have h1 := M.smul_homogeneous hhom_p (n * (k : ℤ) + (j : ℤ)) hmx
        have heq_deg : n * (k : ℤ) + (j : ℤ) + ((m * k : ℕ) : ℤ) = (n + (m : ℤ)) * (k : ℤ) + (j : ℤ) := by
          push_cast; ring
        rw [heq_deg] at h1
        have hmul_eq : (pushforwardAlgHom I s (MvPolynomial.homogeneousComponent m P) *
            projQ (n * (k : ℤ) + (j : ℤ)) x : PolyRing K N ⧸ I) =
            p_h' • M.proj (n * (k : ℤ) + (j : ℤ)) x := by
          rw [← hp_eq]
          rcases Ideal.Quotient.mk_surjective (projQ (n * (k : ℤ) + (j : ℤ)) x) with ⟨q, hq⟩
          change Ideal.Quotient.mk I p_h' * projQ (n * (k : ℤ) + (j : ℤ)) x =
            p_h' • (projQ (n * (k : ℤ) + (j : ℤ)) x : M.carrier)
          rw [← hq]; rfl
        rw [hmul_eq]; exact h1
      have hpm := M.proj_of_mem (d' := d) hprod_mem
      rw [hpm] at hme
      by_cases hdeq : d = (n + (m : ℤ)) * (k : ℤ) + (j : ℤ)
      · exact ⟨n + (m : ℤ), hdeq⟩
      · simp [hdeq] at hme }

/-- **Required Definition 3 (`finite_pushforward_graded_module`):**
For a homogeneous ideal `I ⊆ S`, `k ≥ 1`, homogeneous `s_0, ..., s_r ∈ S_k`, and residue
class `j : Fin k`, the `ℤ`-graded `PolyRing K r`-module `M j` with `(M j)_n = (S ⧸ I)_{n*k + j}`. -/
def finite_pushforward_graded_module (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (j : Fin k) :
    GradedSModule K r :=
  letI : Module (PolyRing K r) (PolyRing K N ⧸ I) :=
    Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom
  letI : IsScalarTower K (PolyRing K r) (PolyRing K N ⧸ I) := {
    smul_assoc := fun c P x => by
      change pushforwardAlgHom I s (c • P) * x = c • (pushforwardAlgHom I s P * x)
      rw [map_smul]
      induction x using Submodule.Quotient.induction_on with
      | H q =>
        induction pushforwardAlgHom I s P using Submodule.Quotient.induction_on with
        | H p =>
          change Ideal.Quotient.mk I ((c • p) * q) = Ideal.Quotient.mk I (c • (p * q))
          rw [smul_mul_assoc]
  }
  let M := gradedQuotient (GradedSModule.polyModule K N) I hI
  let Sub := pushforwardSubmodule I hI s hs j
  { carrier := Sub
    addCommGroup := inferInstance
    moduleK := inferInstance
    moduleS := inferInstance
    isScalarTower := inferInstance
    piece := fun n => {
      carrier := { x : Sub | x.1 ∈ M.piece (n * (k : ℤ) + (j : ℤ)) }
      zero_mem' := (M.piece _).zero_mem
      add_mem' := fun hx hy => (M.piece _).add_mem hx hy
      smul_mem' := fun c _ hx => (M.piece _).smul_mem c hx
    }
    proj := fun n => {
      toFun := fun x => ⟨M.proj (n * (k : ℤ) + (j : ℤ)) x.1, fun d hd => by
        have hpm : M.proj d (M.proj (n * (k : ℤ) + (j : ℤ)) x.1) =
            if d = n * (k : ℤ) + (j : ℤ) then M.proj (n * (k : ℤ) + (j : ℤ)) x.1 else 0 :=
          M.proj_of_mem (M.proj_mem (n * (k : ℤ) + (j : ℤ)) x.1)
        rw [hpm] at hd
        split_ifs at hd with hdeq
        · exact ⟨n, hdeq⟩
        · exact absurd rfl hd⟩
      map_add' := fun x y => Subtype.ext (map_add (M.proj _) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (M.proj _) c x.1)
    }
    proj_mem := fun n x => M.proj_mem (n * (k : ℤ) + (j : ℤ)) x.1
    proj_of_mem := fun {d d' x} hx => by
      apply Subtype.ext
      change M.proj (d' * (k : ℤ) + (j : ℤ)) x.1 = (if d' = d then x else 0).1
      rw [M.proj_of_mem hx]
      have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have hiff : d' * (k : ℤ) + (j : ℤ) = d * (k : ℤ) + (j : ℤ) ↔ d' = d := by
        constructor
        · intro h; exact mul_right_cancel₀ hk0 (add_right_cancel h)
        · rintro rfl; rfl
      by_cases h2 : d' = d
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, mt hiff.mp h2, ↓reduceIte]; rfl
    proj_support := fun x => by
      have hinj : Function.Injective (fun n : ℤ => n * (k : ℤ) + (j : ℤ)) := by
        intro a b h
        exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) (add_right_cancel h)
      refine ((M.proj_support x.1).preimage hinj.injOn).subset ?_
      intro n hn h0
      exact hn (Subtype.ext h0)
    sum_proj := fun x S hS => by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change (∑ n ∈ S, M.proj (n * (k : ℤ) + (j : ℤ)) x.1 : M.carrier) = (x.1 : M.carrier)
      have hshift : (∑ n ∈ S, M.proj (n * (k : ℤ) + (j : ℤ)) x.1 : M.carrier) =
          ∑ d ∈ S.image (fun n : ℤ => n * (k : ℤ) + (j : ℤ)), M.proj d x.1 := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (by omega)) (add_right_cancel h)
      rw [hshift]
      apply M.sum_proj
      intro d hd
      rcases x.2 d hd with ⟨n, rfl⟩
      simp only [Finset.coe_image, Set.mem_image]
      refine ⟨n, hS ?_, rfl⟩
      intro h0
      exact hd (congrArg Subtype.val h0)
    smul_X := fun l n {x} hx => by
      show (pushforwardAlgHom I s (MvPolynomial.X l) * x.1 : PolyRing K N ⧸ I) ∈
        M.piece ((n + 1) * (k : ℤ) + (j : ℤ))
      rw [pushforwardAlgHom_X]
      have h1 : (s l) • (x.1 : M.carrier) ∈ M.piece (n * (k : ℤ) + (j : ℤ) + (k : ℤ)) :=
        M.smul_homogeneous (hs l) (n * (k : ℤ) + (j : ℤ)) hx
      have heq : n * (k : ℤ) + (j : ℤ) + (k : ℤ) = (n + 1) * (k : ℤ) + (j : ℤ) := by ring
      rw [heq] at h1
      have hmul : (Ideal.Quotient.mk I (s l) * x.1 : PolyRing K N ⧸ I) = (s l) • (x.1 : M.carrier) := by
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨q, hq⟩
        rw [← hq]; rfl
      rw [hmul]; exact h1 }

/-- Each pushforward graded module `finite_pushforward_graded_module I hI hk s hs j` is finitely
generated over `PolyRing K r`. -/
theorem finite_pushforward_graded_module_finite (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    (j : Fin k) :
    Module.Finite (PolyRing K r) (finite_pushforward_graded_module I hI hk s hs j).carrier := by
  let : Module (PolyRing K r) (PolyRing K N ⧸ I) :=
    Module.compHom (PolyRing K N ⧸ I) (pushforwardAlgHom I s).toRingHom
  have hfinQ : Module.Finite (PolyRing K r) (PolyRing K N ⧸ I) :=
    finite_quotient_over_polyRing I hI hk s hs hncz
  have hNoethQ : IsNoetherian (PolyRing K r) (PolyRing K N ⧸ I) :=
    isNoetherian_of_isNoetherianRing_of_finite (PolyRing K r) (PolyRing K N ⧸ I)
  exact Module.Finite.iff_fg.mpr (hNoethQ.noetherian (pushforwardSubmodule I hI s hs j))

/-! #### 5.3 Partition of Unity & Unified Affine Čech Acyclicity -/

/-- For any nonempty finite set `s`, `(∑ l ∈ s, u l)^(s.card * b) ∈ Ideal.span { u l ^ b | l ∈ s }`. -/
lemma sum_pow_mem_span_pows {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (u : ι → R) (b : ℕ) :
    (∑ l ∈ s, u l) ^ (s.card * b) ∈ Ideal.span ((fun l => u l ^ b) '' (s : Set ι)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sum_singleton, Finset.card_singleton, one_mul, Finset.coe_singleton,
      Set.image_singleton]
    exact Ideal.subset_span (Set.mem_singleton _)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.succ_mul, add_pow]
    apply Ideal.sum_mem
    intro j _
    by_cases hjb : b ≤ j
    · have hpow : u a ^ j = u a ^ (j - b) * u a ^ b := by
        rw [← pow_add, Nat.sub_add_cancel hjb]
      rw [hpow]
      have hmem : u a ^ b ∈ Ideal.span ((fun l => u l ^ b) '' (Finset.cons a s ha : Set ι)) :=
        Ideal.subset_span ⟨a, by simp, rfl⟩
      have hmul : u a ^ (j - b) * u a ^ b * (∑ x ∈ s, u x) ^ (s.card * b + b - j) *
          ↑((s.card * b + b).choose j) =
          (u a ^ (j - b) * (∑ x ∈ s, u x) ^ (s.card * b + b - j) *
            ↑((s.card * b + b).choose j)) * u a ^ b := by ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hmem
    · have hge : s.card * b ≤ s.card * b + b - j := by omega
      have hpow : (∑ x ∈ s, u x) ^ (s.card * b + b - j) =
          (∑ x ∈ s, u x) ^ (s.card * b + b - j - s.card * b) * (∑ x ∈ s, u x) ^ (s.card * b) := by
        rw [← pow_add, Nat.sub_add_cancel hge]
      rw [hpow]
      have hsub : Ideal.span ((fun l => u l ^ b) '' (s : Set ι)) ≤
          Ideal.span ((fun l => u l ^ b) '' (Finset.cons a s ha : Set ι)) :=
        Ideal.span_mono (Set.image_mono (by intro x hx; simp [hx]))
      have hmem := hsub ih
      have hmul : u a ^ j * ((∑ x ∈ s, u x) ^ (s.card * b + b - j - s.card * b) *
          (∑ x ∈ s, u x) ^ (s.card * b)) * ↑((s.card * b + b).choose j) =
          (u a ^ j * (∑ x ∈ s, u x) ^ (s.card * b + b - j - s.card * b) *
            ↑((s.card * b + b).choose j)) * (∑ x ∈ s, u x) ^ (s.card * b) := by ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hmem

/-- **Homogeneous Partition of Unity Power Lemma (`exists_pow_mem_span_pows`):**
If `g` is homogeneous of degree `dg ≥ 1`, `f : Fin (m + 1) → PolyRing K N` are homogeneous of
degree `df`, and `g ^ e ∈ I ⊔ Ideal.span (Set.range f)`, then for any `b : ℕ` there exist `E : ℕ`
and homogeneous polynomials `B l` of degree `E * dg - b * df` such that
`g ^ E - ∑ l, B l * (f l) ^ b ∈ I`. -/
lemma exists_pow_mem_span_pows (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {m dg df e : ℕ} (hdg : 1 ≤ dg)
    {g : PolyRing K N} (hg : g.IsHomogeneous dg)
    {f : Fin (m + 1) → PolyRing K N} (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g ^ e ∈ I ⊔ Ideal.span (Set.range f)) (b : ℕ) :
    ∃ (E : ℕ) (B : Fin (m + 1) → PolyRing K N),
      b * df ≤ E * dg ∧
      (∀ l : Fin (m + 1), (B l).IsHomogeneous (E * dg - b * df)) ∧
      g ^ E - ∑ l : Fin (m + 1), B l * (f l) ^ b ∈ I := by
  classical
  rcases Submodule.mem_sup.mp he with ⟨a, ha, u, hu, hab⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hu
  rcases hu with ⟨c, hc⟩
  let M : ℕ := (m + 1) * b
  have hsum_pow := sum_pow_mem_span_pows (Finset.univ : Finset (Fin (m + 1)))
    ⟨0, Finset.mem_univ 0⟩ (fun l => c l * f l) b
  simp only [Finset.card_fin, Finset.coe_univ, Set.image_univ] at hsum_pow
  have hspan_le : Ideal.span (Set.range fun l : Fin (m + 1) => (c l * f l) ^ b) ≤
      Ideal.span (Set.range fun l : Fin (m + 1) => (f l) ^ b) := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    change (c l * f l) ^ b ∈ _
    rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  have huM : u ^ M ∈ Ideal.span (Set.range fun l : Fin (m + 1) => (f l) ^ b) := by
    rw [← hc]; exact hspan_le hsum_pow
  have hgeM : g ^ (e * M) - u ^ M ∈ I := by
    rw [pow_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hgu : (Ideal.Quotient.mk I (g ^ e) : PolyRing K N ⧸ I) = Ideal.Quotient.mk I u := by
      rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, zero_add]
    rw [map_pow (Ideal.Quotient.mk I) (g ^ e) M, map_pow (Ideal.Quotient.mk I) u M, hgu, sub_self]
  let E : ℕ := e * M + b * df
  have hEdg : b * df ≤ E * dg := by
    calc b * df = b * df * 1 := (Nat.mul_one _).symm
      _ ≤ E * dg := Nat.mul_le_mul (Nat.le_add_left _ _) hdg
  have hgE_mem : g ^ E ∈ I ⊔ Ideal.span (Set.range fun l : Fin (m + 1) => (f l) ^ b) := by
    have h1 : g ^ (e * M) ∈ I ⊔ Ideal.span (Set.range fun l : Fin (m + 1) => (f l) ^ b) := by
      have : g ^ (e * M) = (g ^ (e * M) - u ^ M) + u ^ M := by ring
      rw [this]
      exact Submodule.add_mem_sup hgeM huM
    rw [show g ^ E = g ^ (b * df) * g ^ (e * M) by simp only [E, pow_add, mul_comm]]
    exact Ideal.mul_mem_left _ _ h1
  rcases Submodule.mem_sup.mp hgE_mem with ⟨a', ha', v, hv, hab'⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨B', hB'⟩
  let B : Fin (m + 1) → PolyRing K N :=
    fun l => MvPolynomial.homogeneousComponent (E * dg - b * df) (B' l)
  refine ⟨E, B, hEdg, fun l => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hcomp := congrArg (MvPolynomial.homogeneousComponent (E * dg))
    (hab'.symm.trans (by rw [← hB']))
  have hgE_hom : (g ^ E).IsHomogeneous (E * dg) := by
    simpa [Nat.mul_comm] using hg.pow E
  rw [MvPolynomial.homogeneousComponent_of_mem hgE_hom] at hcomp
  simp only [↓reduceIte, map_add, map_sum] at hcomp
  have hsum_eq : ∑ l : Fin (m + 1), MvPolynomial.homogeneousComponent (E * dg) (B' l * (f l) ^ b) =
      ∑ l : Fin (m + 1), B l * (f l) ^ b := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hfl : ((f l) ^ b).IsHomogeneous (b * df) := by
      simpa [Nat.mul_comm] using (hf l).pow b
    rw [homogeneousComponent_mul_homogeneous hfl (E * dg)]
    simp [hEdg, B]
  rw [hsum_eq] at hcomp
  have ha'_d : MvPolynomial.homogeneousComponent (E * dg) a' ∈ I := by
    have := hI ((E * dg : ℕ) : ℤ) ha'
    simp only [GradedSModule.polyModule, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast] at this
    exact this
  have hdiff : g ^ E - ∑ l : Fin (m + 1), B l * (f l) ^ b =
      MvPolynomial.homogeneousComponent (E * dg) a' := by
    rw [hcomp]; ring
  rw [hdiff]
  exact ha'_d

/-- Product `∏ i : Fin (q + 1), f (σ i)` for a family `f : Fin (m + 1) → PolyRing K N`. -/
def famProd {m q : ℕ} (f : Fin (m + 1) → PolyRing K N) (σ : Simplex m q) : PolyRing K N :=
  ∏ i : Fin (q + 1), f (σ i)

lemma famProd_eq_mul_face {m q : ℕ} (f : Fin (m + 1) → PolyRing K N)
    (σ : Simplex m (q + 1)) (j : Fin (q + 2)) :
    famProd f σ = f (σ j) * famProd f (face σ j) :=
  Fin.prod_univ_succAbove (fun i => f (σ i)) j

lemma famProd_isHomogeneous {m q df : ℕ} {f : Fin (m + 1) → PolyRing K N}
    (hf : ∀ l, (f l).IsHomogeneous df) (σ : Simplex m q) :
    (famProd f σ).IsHomogeneous ((q + 1) * df) := by
  have h : (∏ i ∈ (Finset.univ : Finset (Fin (q + 1))), f (σ i)).IsHomogeneous
      (∑ _i ∈ (Finset.univ : Finset (Fin (q + 1))), df) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => hf (σ i))
  simpa [famProd] using h

/-- Canonical element `g ^ a` of `Submonoid.powers g`. -/
def monPow (g : PolyRing K N) (a : ℕ) : Submonoid.powers g := ⟨g ^ a, ⟨a, rfl⟩⟩

@[simp] lemma coe_monPow (g : PolyRing K N) (a : ℕ) : ((monPow g a : Submonoid.powers g) : PolyRing K N) = g ^ a := rfl

/-- Generalized degree-`d₀` piece `(M_g)_{d₀}` of the localization of `M` at a homogeneous
polynomial `g` of degree `dg`. -/
structure GenLocDeg (M : GradedSModule K N) (d₀ : ℤ) (g : PolyRing K N) (dg : ℕ) where
  val : LocalizedModule (Submonoid.powers g) M.carrier
  prop : ∃ (a : ℕ) (m : M.carrier),
    m ∈ M.piece (d₀ + (a : ℤ) * (dg : ℤ)) ∧
    val = LocalizedModule.mk m (monPow g a)

namespace GenLocDeg

variable {M : GradedSModule K N} {d₀ : ℤ} {g : PolyRing K N} {dg : ℕ}

@[ext]
lemma ext {x y : GenLocDeg M d₀ g dg} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def mkFrac (a : ℕ) (m : M.carrier) (hm : m ∈ M.piece (d₀ + (a : ℤ) * (dg : ℤ))) :
    GenLocDeg M d₀ g dg :=
  ⟨LocalizedModule.mk m (monPow g a), ⟨a, m, hm, rfl⟩⟩

def mkZero (M : GradedSModule K N) (d₀ : ℤ) (g : PolyRing K N) (dg : ℕ) :
    GenLocDeg M d₀ g dg :=
  ⟨0, ⟨0, 0, by simp, (LocalizedModule.zero_mk 1).symm⟩⟩

def mkAdd (hg : g.IsHomogeneous dg) (x y : GenLocDeg M d₀ g dg) : GenLocDeg M d₀ g dg :=
  ⟨x.val + y.val, by
    rcases x.prop with ⟨a₁, m₁, hm₁, hx⟩
    rcases y.prop with ⟨a₂, m₂, hm₂, hy⟩
    refine ⟨a₁ + a₂, (g ^ a₂) • m₁ + (g ^ a₁) • m₂, ?_, ?_⟩
    · have h1 := M.smul_homogeneous (hg.pow a₂) (d₀ + (a₁ : ℤ) * (dg : ℤ)) hm₁
      have h2 := M.smul_homogeneous (hg.pow a₁) (d₀ + (a₂ : ℤ) * (dg : ℤ)) hm₂
      have heq1 : d₀ + (a₁ : ℤ) * (dg : ℤ) + ((dg * a₂ : ℕ) : ℤ) =
          d₀ + ((a₁ + a₂ : ℕ) : ℤ) * (dg : ℤ) := by push_cast; ring
      have heq2 : d₀ + (a₂ : ℤ) * (dg : ℤ) + ((dg * a₁ : ℕ) : ℤ) =
          d₀ + ((a₁ + a₂ : ℕ) : ℤ) * (dg : ℤ) := by push_cast; ring
      rw [heq1] at h1; rw [heq2] at h2
      exact (M.piece _).add_mem h1 h2
    · rw [hx, hy, LocalizedModule.mk_add_mk]
      congr 1; ext; simp [pow_add]⟩

def mkNeg (x : GenLocDeg M d₀ g dg) : GenLocDeg M d₀ g dg :=
  ⟨-x.val, by
    rcases x.prop with ⟨a, m, hm, hx⟩
    exact ⟨a, -m, (M.piece _).neg_mem hm, by rw [hx, LocalizedModule.mk_neg]⟩⟩

def mkSmul (c : K) (x : GenLocDeg M d₀ g dg) : GenLocDeg M d₀ g dg :=
  ⟨(MvPolynomial.C c : PolyRing K N) • x.val, by
    rcases x.prop with ⟨a, m, hm, hx⟩
    exact ⟨a, c • m, (M.piece _).smul_mem c hm, by
      rw [hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]⟩⟩

lemma isUnit_left_pow (M : GradedSModule K N) (g₁ h : PolyRing K N) (a : ℕ) :
    IsUnit ((algebraMap (PolyRing K N)
      (Module.End (PolyRing K N)
        (LocalizedModule (Submonoid.powers (g₁ * h)) M.carrier)))
      (g₁ ^ a)) := by
  let φ := algebraMap (PolyRing K N)
    (Module.End (PolyRing K N)
      (LocalizedModule (Submonoid.powers (g₁ * h)) M.carrier))
  rcases IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Submonoid.powers (g₁ * h)) M.carrier)
    (monPow (g₁ * h) a) with ⟨u, hu⟩
  have hmul : φ (g₁ ^ a) * φ (h ^ a) = (u : Module.End _ _) := by
    rw [← map_mul, ← mul_pow]; exact hu.symm
  have hcomm : Commute (φ (g₁ ^ a)) (u : Module.End _ _) := by
    rw [hu]; exact Commute.map (Commute.all _ _) φ
  refine ⟨⟨φ (g₁ ^ a), φ (h ^ a) * (u⁻¹ : _), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hmul, Units.mul_inv]
  · have hcomm_inv : Commute (φ (g₁ ^ a)) (u⁻¹ : _) := hcomm.units_inv_right
    have hcomm_ab : Commute (φ (h ^ a)) (φ (g₁ ^ a)) := Commute.map (Commute.all _ _) φ
    calc φ (h ^ a) * (u⁻¹ : _) * φ (g₁ ^ a)
        = φ (h ^ a) * (φ (g₁ ^ a) * (u⁻¹ : _)) := by rw [mul_assoc, hcomm_inv.eq]
      _ = (φ (g₁ ^ a) * φ (h ^ a)) * (u⁻¹ : _) := by rw [← mul_assoc, hcomm_ab.eq]
      _ = 1 := by rw [hmul, Units.mul_inv]

def resLocMul (M : GradedSModule K N) (g₁ h : PolyRing K N) :
    LocalizedModule (Submonoid.powers g₁) M.carrier →ₗ[PolyRing K N]
      LocalizedModule (Submonoid.powers (g₁ * h)) M.carrier :=
  IsLocalizedModule.lift (Submonoid.powers g₁)
    (LocalizedModule.mkLinearMap (Submonoid.powers g₁) M.carrier)
    (LocalizedModule.mkLinearMap (Submonoid.powers (g₁ * h)) M.carrier)
    (by rintro ⟨_, a, rfl⟩; exact isUnit_left_pow M g₁ h a)

lemma resLocMul_mk (M : GradedSModule K N) (g₁ h : PolyRing K N) (a : ℕ) (m : M.carrier) :
    resLocMul M g₁ h (LocalizedModule.mk m (monPow g₁ a)) =
      LocalizedModule.mk ((h ^ a) • m) (monPow (g₁ * h) a) := by
  rcases isUnit_left_pow M g₁ h a with ⟨u, hu⟩
  have hact : u.1 (resLocMul M g₁ h (LocalizedModule.mk m (monPow g₁ a))) =
      u.1 (LocalizedModule.mk ((h ^ a) • m) (monPow (g₁ * h) a)) := by
    rw [hu]
    change (g₁ ^ a) • resLocMul M g₁ h (LocalizedModule.mk m (monPow g₁ a)) =
      (g₁ ^ a) • LocalizedModule.mk ((h ^ a) • m) (monPow (g₁ * h) a)
    rw [← map_smul, LocalizedModule.smul'_mk]
    have hcancel : LocalizedModule.mk ((g₁ ^ a) • m) ((monPow g₁ a) : Submonoid.powers g₁) =
        LocalizedModule.mk m 1 := by
      rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def, coe_monPow]⟩
    rw [hcancel]
    have hbase : resLocMul M g₁ h (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
      change ((resLocMul M g₁ h).comp (LocalizedModule.mkLinearMap _ M.carrier)) m =
        LocalizedModule.mkLinearMap _ M.carrier m
      rw [resLocMul, IsLocalizedModule.lift_comp]
    rw [hbase, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_monPow, one_smul, ← mul_smul, ← mul_pow]
  have hinv := congrArg u.inv hact
  change (u.inv * u.val) _ = (u.inv * u.val) _ at hinv
  simpa [u.inv_val] using hinv

end GenLocDeg

/-- Bundled homogeneous polynomial `⟨g, deg, isHom⟩` for canonical `AddCommGroup`/`Module K`
instances on `HLoc`. -/
structure HomogElem (K : Type u) [Field K] (N : ℕ) where
  poly : PolyRing K N
  deg : ℕ
  isHom : poly.IsHomogeneous deg

def HomogElem.mul (a b : HomogElem K N) : HomogElem K N :=
  ⟨a.poly * b.poly, a.deg + b.deg, a.isHom.mul b.isHom⟩

abbrev HLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) : Type u :=
  GenLocDeg M d₀ g.poly g.deg

instance instZeroHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    Zero (HLoc M d₀ g) := ⟨GenLocDeg.mkZero M d₀ g.poly g.deg⟩

instance instAddHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    Add (HLoc M d₀ g) := ⟨GenLocDeg.mkAdd g.isHom⟩

instance instNegHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    Neg (HLoc M d₀ g) := ⟨GenLocDeg.mkNeg⟩

instance instSubHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    Sub (HLoc M d₀ g) := ⟨fun x y => GenLocDeg.mkAdd g.isHom x (GenLocDeg.mkNeg y)⟩

instance instSMulHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    SMul K (HLoc M d₀ g) := ⟨GenLocDeg.mkSmul⟩

@[simp] lemma HLoc.val_zero {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N} :
    ((0 : HLoc M d₀ g)).val = 0 := rfl

@[simp] lemma HLoc.val_add {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N}
    (x y : HLoc M d₀ g) : (x + y).val = x.val + y.val := rfl

@[simp] lemma HLoc.val_neg {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N}
    (x : HLoc M d₀ g) : (-x).val = -x.val := rfl

@[simp] lemma HLoc.val_sub {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N}
    (x y : HLoc M d₀ g) : (x - y).val = x.val - y.val := sub_eq_add_neg x.val y.val |>.symm

@[simp] lemma HLoc.val_smul {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N}
    (c : K) (x : HLoc M d₀ g) : (c • x).val = (MvPolynomial.C c : PolyRing K N) • x.val := rfl

instance instAddCommGroupHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    AddCommGroup (HLoc M d₀ g) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm a.val b.val

instance instModuleHLoc (M : GradedSModule K N) (d₀ : ℤ) (g : HomogElem K N) :
    Module K (HLoc M d₀ g) where
  one_smul x := by ext; simp
  mul_smul a b x := by ext; simp [map_mul, mul_smul]
  smul_zero a := by ext; simp
  smul_add a x y := by ext; simp [smul_add]
  add_smul a b x := by ext; simp [map_add, add_smul]
  zero_smul x := by ext; simp

def hlocResMul (M : GradedSModule K N) (d₀ : ℤ) (g₁ h : HomogElem K N) :
    HLoc M d₀ g₁ →ₗ[K] HLoc M d₀ (g₁.mul h) where
  toFun x := ⟨GenLocDeg.resLocMul M g₁.poly h.poly x.val, by
    rcases x.prop with ⟨a, m, hm, hx⟩
    refine ⟨a, (h.poly ^ a) • m, ?_, ?_⟩
    · have h1 := M.smul_homogeneous (by simpa [Nat.mul_comm] using h.isHom.pow a)
        (d₀ + (a : ℤ) * (g₁.deg : ℤ)) hm
      have heq : d₀ + (a : ℤ) * (g₁.deg : ℤ) + ((a * h.deg : ℕ) : ℤ) =
          d₀ + (a : ℤ) * ((g₁.deg + h.deg : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at h1
    · rw [hx, GenLocDeg.resLocMul_mk]; rfl⟩
  map_add' x y := by ext; exact map_add (GenLocDeg.resLocMul M g₁.poly h.poly) x.val y.val
  map_smul' c x := by
    ext; exact map_smul (GenLocDeg.resLocMul M g₁.poly h.poly) (MvPolynomial.C c) x.val

def hlocCast {M : GradedSModule K N} {d₀ : ℤ} {g₁ g₂ : HomogElem K N}
    (hp : g₁.poly = g₂.poly) (hd : g₁.deg = g₂.deg) :
    HLoc M d₀ g₁ ≃ₗ[K] HLoc M d₀ g₂ := by
  have heq : g₁ = g₂ := by
    cases g₁; cases g₂; simp only at hp hd; subst hp; subst hd; rfl
  subst heq
  exact LinearEquiv.refl K _

def famHomog {m df : ℕ} (g : HomogElem K N) (f : Fin (m + 1) → PolyRing K N)
    (hf : ∀ l, (f l).IsHomogeneous df) {q : ℕ} (σ : Simplex m q) : HomogElem K N :=
  ⟨g.poly * famProd f σ, g.deg + (q + 1) * df, g.isHom.mul (famProd_isHomogeneous hf σ)⟩

def famRes (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    {q : ℕ} (σ : Simplex m (q + 1)) (j : Fin (q + 2)) :
    HLoc M d₀ (famHomog g f hf (face σ j)) →ₗ[K] HLoc M d₀ (famHomog g f hf σ) :=
  (hlocCast
    (by
      change g.poly * famProd f (face σ j) * f (σ j) = g.poly * famProd f σ
      rw [famProd_eq_mul_face f σ j]; ring)
    (by
      change g.deg + (q + 1) * df + df = g.deg + (q + 1 + 1) * df
      ring)).toLinearMap.comp
    (hlocResMul M d₀ (famHomog g f hf (face σ j)) ⟨f (σ j), df, hf (σ j)⟩)

lemma famRes_mk (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    {q : ℕ} (σ : Simplex m (q + 1)) (j : Fin (q + 2))
    (x : HLoc M d₀ (famHomog g f hf (face σ j))) (a : ℕ) (u : M.carrier)
    (hx : x.val = LocalizedModule.mk u (monPow (famHomog g f hf (face σ j)).poly a)) :
    (famRes M d₀ g f hf σ j x).val =
      LocalizedModule.mk ((f (σ j) ^ a) • u) (monPow (famHomog g f hf σ).poly a) := by
  have hcast : ∀ (g₁ g₂ : HomogElem K N) (hp : g₁.poly = g₂.poly) (hd : g₁.deg = g₂.deg)
      (z : HLoc M d₀ g₁) (w : M.carrier),
      z.val = LocalizedModule.mk w (monPow g₁.poly a) →
      (hlocCast hp hd z).val = LocalizedModule.mk w (monPow g₂.poly a) := by
    intro g₁ g₂ hp hd z w hz
    have heq : g₁ = g₂ := by cases g₁; cases g₂; simp only at hp hd; subst hp; subst hd; rfl
    subst heq; exact hz
  exact hcast _ _ _ _ (hlocResMul M d₀ (famHomog g f hf (face σ j)) ⟨f (σ j), df, hf (σ j)⟩ x) _ (by
    change GenLocDeg.resLocMul M (famHomog g f hf (face σ j)).poly (f (σ j)) x.val = _
    rw [hx, GenLocDeg.resLocMul_mk]; rfl)

abbrev FamCochain (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df) (q : ℕ) :=
  ∀ σ : Simplex m q, HLoc M d₀ (famHomog g f hf σ)

def famCechDiff (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df) (q : ℕ) :
    FamCochain M d₀ g f hf q →ₗ[K] FamCochain M d₀ g f hf (q + 1) where
  toFun c σ := ∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) • famRes M d₀ g f hf σ j (c (face σ j))
  map_add' c₁ c₂ := by
    funext σ; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext σ; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_comm a, Finset.smul_sum]

def famAug (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df) :
    HLoc M d₀ g →ₗ[K] FamCochain M d₀ g f hf 0 where
  toFun x σ :=
    (hlocCast
      (by
        change g.poly * f (σ 0) = g.poly * famProd f σ
        unfold famProd; rw [Fin.prod_univ_one])
      (by change g.deg + df = g.deg + 1 * df; ring)).toLinearMap
      (hlocResMul M d₀ g ⟨f (σ 0), df, hf (σ 0)⟩ x)
  map_add' x y := funext fun σ => by simp [map_add]
  map_smul' c x := funext fun σ => by simp [map_smul]

lemma famAug_mk (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (x : HLoc M d₀ g) (σ : Simplex m 0) (a : ℕ) (u : M.carrier)
    (hx : x.val = LocalizedModule.mk u (monPow g.poly a)) :
    (famAug M d₀ g f hf x σ).val =
      LocalizedModule.mk ((f (σ 0) ^ a) • u) (monPow (famHomog g f hf σ).poly a) := by
  have hcast : ∀ (g₁ g₂ : HomogElem K N) (hp : g₁.poly = g₂.poly) (hd : g₁.deg = g₂.deg)
      (z : HLoc M d₀ g₁) (w : M.carrier),
      z.val = LocalizedModule.mk w (monPow g₁.poly a) →
      (hlocCast hp hd z).val = LocalizedModule.mk w (monPow g₂.poly a) := by
    intro g₁ g₂ hp hd z w hz
    have heq : g₁ = g₂ := by cases g₁; cases g₂; simp only at hp hd; subst hp; subst hd; rfl
    subst heq; exact hz
  exact hcast _ _ _ _ (hlocResMul M d₀ g ⟨f (σ 0), df, hf (σ 0)⟩ x) _ (by
    change GenLocDeg.resLocMul M g.poly (f (σ 0)) x.val = _
    rw [hx, GenLocDeg.resLocMul_mk]; rfl)

lemma famRes_famRes_of_lt (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    {q : ℕ} (σ : Simplex m (q + 2)) (i : Fin (q + 2)) (j : Fin (q + 3))
    (hij : i.castSucc < j) (x : HLoc M d₀ (famHomog g f hf (face (face σ j) i))) :
    famRes M d₀ g f hf σ j (famRes M d₀ g f hf (face σ j) i x) =
      famRes M d₀ g f hf σ i.castSucc
        (famRes M d₀ g f hf (face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt hij))
          (cast (congrArg (fun τ => HLoc M d₀ (famHomog g f hf τ)) (face_face_of_lt σ i j hij)) x)) := by
  ext
  rcases x.prop with ⟨a, u, _, hx⟩
  have hcast_val : ∀ {τ₁ τ₂ : Simplex m q} (h : τ₁ = τ₂)
      (z : HLoc M d₀ (famHomog g f hf τ₁)),
      z.val = LocalizedModule.mk u (monPow (famHomog g f hf τ₁).poly a) →
      (cast (congrArg (fun τ => HLoc M d₀ (famHomog g f hf τ)) h) z).val =
        LocalizedModule.mk u (monPow (famHomog g f hf τ₂).poly a) := by
    rintro τ₁ _ rfl z hz; exact hz
  have h1 := famRes_mk M d₀ g f hf (face σ j) i x a u hx
  have h2 := famRes_mk M d₀ g f hf σ j _ a _ h1
  have h3 := famRes_mk M d₀ g f hf (face σ i.castSucc) (j.pred (Fin.ne_zero_of_lt hij))
    _ a u (hcast_val (face_face_of_lt σ i j hij) x hx)
  have h4 := famRes_mk M d₀ g f hf σ i.castSucc _ a _ h3
  rw [h2, h4]
  have hf1 : face σ j i = σ i.castSucc := by
    simp only [face_apply, Fin.succAbove, hij, ↓reduceIte]
  have hf2 : face σ i.castSucc (j.pred (Fin.ne_zero_of_lt hij)) = σ j := by
    simp only [face_apply, Fin.succAbove]
    have hnot : ¬ (j.pred (Fin.ne_zero_of_lt hij)).castSucc < i.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
      have : i.val < j.val := hij; omega
    simp only [hnot, ↓reduceIte, Fin.succ_pred]
  rw [hf1, hf2, ← mul_smul, ← mul_smul, mul_comm]

lemma famCechDiff_comp_famCechDiff (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df) (q : ℕ) :
    (famCechDiff M d₀ g f hf (q + 1)).comp (famCechDiff M d₀ g f hf q) = 0 := by
  ext c σ
  change (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) •
    famRes M d₀ g f hf σ j
      (∑ i : Fin (q + 2), ((-1 : K) ^ (i : ℕ)) •
        famRes M d₀ g f hf (face σ j) i (c (face (face σ j) i)))).val = 0
  have hsum : (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) •
      famRes M d₀ g f hf σ j
        (∑ i : Fin (q + 2), ((-1 : K) ^ (i : ℕ)) •
          famRes M d₀ g f hf (face σ j) i (c (face (face σ j) i)))) = 0 := by
    simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add]
    let F : Fin (q + 3) × Fin (q + 2) → HLoc M d₀ (famHomog g f hf σ) := fun p =>
      ((-1 : K) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
        famRes M d₀ g f hf σ p.1 (famRes M d₀ g f hf (face σ p.1) p.2 (c (face (face σ p.1) p.2)))
    change ∑ j : Fin (q + 3), ∑ i : Fin (q + 2), F (j, i) = 0
    rw [← Fintype.sum_prod_type']
    let S₁ : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter (fun p => p.2.castSucc < p.1)
    let S₂ : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter (fun p => ¬ p.2.castSucc < p.1)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (q + 3) × Fin (q + 2) => p.2.castSucc < p.1) F]
    have hbij : ∑ p ∈ S₁, F p = ∑ p ∈ S₂, (-F p) := by
      refine Finset.sum_nbij'
        (fun p => if h : p.2.castSucc < p.1 then (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h)) else p)
        (fun p => if h : p.1 ≤ p.2.castSucc then (p.2.succ, p.1.castPred (by
          intro hlast
          have h1 : p.1.val ≤ p.2.val := h
          have h2 : p.1.val = q + 2 := congrArg Fin.val hlast; omega)) else p)
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨j, i⟩ hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
        simp only [hp, ↓reduceDIte, Fin.le_def, Fin.val_castSucc, Fin.val_pred]
        have : i.val < j.val := hp; omega
      · intro ⟨j, i⟩ hp
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
        simp only [hp, ↓reduceDIte, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
        have : j.val ≤ i.val := hp; omega
      · intro ⟨j, i⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [hp, ↓reduceDIte]
        have hle : i.castSucc ≤ (j.pred (Fin.ne_zero_of_lt hp)).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
          have : i.val < j.val := hp; omega
        simp only [hle, ↓reduceDIte]; ext <;> simp
      · intro ⟨j, i⟩ hp
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
        simp only [hp, ↓reduceDIte]
        have hlt : (j.castPred (by intro hlast; have : j.val ≤ i.val := hp; have h2 := congrArg Fin.val hlast; simp at h2; omega)).castSucc < i.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
          have : j.val ≤ i.val := hp; omega
        simp only [hlt, ↓reduceDIte]; ext <;> simp
      · intro ⟨j, i⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [hp, ↓reduceDIte, F]
        have hres := famRes_famRes_of_lt M d₀ g f hf σ i j hp (c (face (face σ j) i))
        have hcast_c : ∀ {τ₁ τ₂ : Simplex m q} (h : τ₁ = τ₂),
            cast (congrArg (fun τ => HLoc M d₀ (famHomog g f hf τ)) h) (c τ₁) = c τ₂ := by
          rintro τ₁ _ rfl; rfl
        rw [hcast_c (face_face_of_lt σ i j hp)] at hres
        rw [hres, ← neg_smul]
        congr 1
        have hpow : (j : ℕ) + (i : ℕ) = (i.castSucc : ℕ) + (j.pred (Fin.ne_zero_of_lt hp) : ℕ) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_pred]
          have : i.val < j.val := hp; omega
        rw [hpow, pow_succ]; ring
    change (∑ p ∈ S₁, F p) + (∑ p ∈ S₂, F p) = 0
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
  rw [hsum]; rfl

lemma famRes_famAug_eq (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (x : HLoc M d₀ g) (τ : Simplex m 1) :
    famRes M d₀ g f hf τ 0 (famAug M d₀ g f hf x (face τ 0)) =
      famRes M d₀ g f hf τ 1 (famAug M d₀ g f hf x (face τ 1)) := by
  ext
  rcases x.prop with ⟨a, u, _, hx⟩
  rw [famRes_mk M d₀ g f hf τ 0 _ a _ (famAug_mk M d₀ g f hf x (face τ 0) a u hx),
    famRes_mk M d₀ g f hf τ 1 _ a _ (famAug_mk M d₀ g f hf x (face τ 1) a u hx),
    ← mul_smul, ← mul_smul]
  have hface0 : face τ 0 0 = τ 1 := by simp [face_apply, Fin.succAbove]
  have hface1 : face τ 1 0 = τ 0 := by simp [face_apply, Fin.succAbove]
  rw [hface0, hface1, mul_comm]

lemma sum_fin02_alt_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (G : Fin (0 + 2) → V) (h : G 0 = G 1) :
    ∑ j : Fin (0 + 2), ((-1 : K) ^ (j : ℕ)) • G j = 0 := by
  rw [Fin.sum_univ_two]
  simp [h]

lemma eq_of_sum_fin02_alt_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (G : Fin (0 + 2) → V) (h : ∑ j : Fin (0 + 2), ((-1 : K) ^ (j : ℕ)) • G j = 0) :
    G 0 = G 1 := by
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul] at h
  exact add_neg_eq_zero.mp h

lemma famCechDiff_apply (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (q : ℕ) (c : FamCochain M d₀ g f hf q) (σ : Simplex m (q + 1)) :
    famCechDiff M d₀ g f hf q c σ =
      ∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) • famRes M d₀ g f hf σ j (c (face σ j)) := rfl

lemma famCechDiff_zero_eq_zero_of_eq (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (α : FamCochain M d₀ g f hf 0) (τ : Simplex m (0 + 1))
    (h : famRes M d₀ g f hf τ 0 (α (face τ 0)) = famRes M d₀ g f hf τ 1 (α (face τ 1))) :
    famCechDiff M d₀ g f hf 0 α τ = 0 :=
  (famCechDiff_apply M d₀ g f hf 0 α τ).trans
    (sum_fin02_alt_eq_zero (fun j : Fin (0 + 2) => famRes M d₀ g f hf τ j (α (face τ j))) h)

lemma famCechDiff_zero_eq_of_eq_zero (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (α : FamCochain M d₀ g f hf 0) (τ : Simplex m (0 + 1))
    (h : famCechDiff M d₀ g f hf 0 α τ = 0) :
    famRes M d₀ g f hf τ 0 (α (face τ 0)) = famRes M d₀ g f hf τ 1 (α (face τ 1)) :=
  eq_of_sum_fin02_alt_eq_zero (fun j : Fin (0 + 2) => famRes M d₀ g f hf τ j (α (face τ j)))
    ((famCechDiff_apply M d₀ g f hf 0 α τ).symm.trans h)

lemma famCechDiff_famAug_apply (M : GradedSModule K N) (d₀ : ℤ) {m df : ℕ} (g : HomogElem K N)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (x : HLoc M d₀ g) (τ : Simplex m (0 + 1)) :
    famCechDiff M d₀ g f hf 0 (famAug M d₀ g f hf x) τ = 0 :=
  famCechDiff_zero_eq_zero_of_eq M d₀ g f hf (famAug M d₀ g f hf x) τ
    (famRes_famAug_eq M d₀ g f hf x τ)

lemma graded_affine_cech_pou (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {m df e : ℕ} (g : HomogElem K N) (hdg : 1 ≤ g.deg)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g.poly ^ e ∈ I ⊔ Ideal.span (Set.range f)) (b : ℕ) :
    let M := gradedQuotient (GradedSModule.polyModule K N) I hI
    ∃ (E : ℕ) (B : Fin (m + 1) → PolyRing K N),
      b * df ≤ E * g.deg ∧
      (∀ l : Fin (m + 1), (B l).IsHomogeneous (E * g.deg - b * df)) ∧
      ∀ u : M.carrier, (g.poly ^ E) • u = ∑ l : Fin (m + 1), (B l * f l ^ b) • u := by
  intro M
  have hkill_I : ∀ (p : PolyRing K N) (u : M.carrier), p ∈ I → p • u = 0 := by
    intro p u hp
    induction u using Submodule.Quotient.induction_on with
    | H q =>
      let q' : PolyRing K N := q
      change (Submodule.Quotient.mk (p * q') : PolyRing K N ⧸ I) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right q' hp
  rcases exists_pow_mem_span_pows I hI hdg g.isHom hf he b with ⟨E, B, hle, hB, hmem⟩
  refine ⟨E, B, hle, hB, fun u => ?_⟩
  have h0 := hkill_I _ u hmem
  rw [sub_smul, Finset.sum_smul] at h0
  exact sub_eq_zero.mp h0

lemma graded_affine_cech_inj (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (d₀ : ℤ) {m df e : ℕ} (g : HomogElem K N) (hdg : 1 ≤ g.deg)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g.poly ^ e ∈ I ⊔ Ideal.span (Set.range f)) :
    let M := gradedQuotient (GradedSModule.polyModule K N) I hI
    Function.Injective (famAug M d₀ g f hf) := by
  classical
  intro M
  have hpou := graded_affine_cech_pou I hI g hdg f hf he
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext
  rcases x.prop with ⟨a, u, _, hxv⟩
  have hzero_l : ∀ l : Fin (m + 1), ∃ r : ℕ, (g.poly ^ r * f l ^ (r + a)) • u = 0 := by
    intro l
    have hl0 : (famAug M d₀ g f hf x (vertexSimplex l)).val = 0 :=
      congrArg GenLocDeg.val (congrFun hx (vertexSimplex l))
    rw [famAug_mk M d₀ g f hf x (vertexSimplex l) a u hxv] at hl0
    have h0' : LocalizedModule.mk ((f l ^ a) • u)
        (monPow (famHomog g f hf (vertexSimplex l)).poly a) =
        LocalizedModule.mk (0 : M.carrier) (1 : Submonoid.powers _) :=
      hl0.trans (LocalizedModule.zero_mk 1).symm
    rw [LocalizedModule.mk_eq] at h0'
    rcases h0' with ⟨⟨_, r, rfl⟩, hr⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hr
    have hprod : (famHomog g f hf (vertexSimplex l)).poly = g.poly * f l := by
      change g.poly * famProd f (vertexSimplex l) = g.poly * f l
      unfold famProd; rw [Fin.prod_univ_one]; rfl
    rw [hprod, mul_pow, ← mul_smul] at hr
    refine ⟨r, ?_⟩
    simpa [mul_assoc, pow_add] using hr
  choose rs hrs using hzero_l
  let R : ℕ := Finset.univ.sup rs
  rcases hpou (R + a) with ⟨E, B, _, _, hE⟩
  rw [hxv]
  change LocalizedModule.mk u (monPow g.poly a) = 0
  rw [← LocalizedModule.zero_mk (1 : Submonoid.powers g.poly), LocalizedModule.mk_eq]
  refine ⟨(monPow g.poly (E + R)), ?_⟩
  simp only [Submonoid.smul_def, coe_monPow, one_smul, smul_zero]
  rw [pow_add, mul_smul, hE]
  apply Finset.sum_eq_zero
  intro l _
  have hle : rs l ≤ R := Finset.le_sup (Finset.mem_univ l)
  have hfac : B l * f l ^ (R + a) * g.poly ^ R =
      (B l * g.poly ^ (R - rs l) * f l ^ (R - rs l)) * (g.poly ^ rs l * f l ^ (rs l + a)) := by
    have h1 : R - rs l + rs l = R := Nat.sub_add_cancel hle
    have h2 : R - rs l + (rs l + a) = R + a := by omega
    calc B l * f l ^ (R + a) * g.poly ^ R
        = B l * f l ^ (R - rs l + (rs l + a)) * g.poly ^ (R - rs l + rs l) := by rw [h1, h2]
      _ = (B l * g.poly ^ (R - rs l) * f l ^ (R - rs l)) * (g.poly ^ rs l * f l ^ (rs l + a)) := by
          simp only [pow_add]; ring
  rw [← mul_smul, hfac, mul_smul, hrs l, smul_zero]

set_option maxHeartbeats 800000 in
lemma graded_affine_cech_exact_0 (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (d₀ : ℤ) {m df e : ℕ} (g : HomogElem K N) (hdg : 1 ≤ g.deg)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g.poly ^ e ∈ I ⊔ Ideal.span (Set.range f)) :
    let M := gradedQuotient (GradedSModule.polyModule K N) I hI
    LinearMap.range (famAug M d₀ g f hf) = LinearMap.ker (famCechDiff M d₀ g f hf 0) := by
  classical
  intro M
  have hpou := graded_affine_cech_pou I hI g hdg f hf he
  ext α
  constructor
  · rintro ⟨x, rfl⟩
    exact funext fun τ => famCechDiff_famAug_apply M d₀ g f hf x τ
  · intro hα
    have hrep : ∀ l : Fin (m + 1), ∃ (a : ℕ) (u : M.carrier),
        u ∈ M.piece (d₀ + (a : ℤ) * ((famHomog g f hf (vertexSimplex l)).deg : ℤ)) ∧
        (α (vertexSimplex l)).val =
          LocalizedModule.mk u (monPow (famHomog g f hf (vertexSimplex l)).poly a) :=
      fun l => (α (vertexSimplex l)).prop
    choose al ul hul hval using hrep
    let A : ℕ := Finset.univ.sup al
    let ulA : Fin (m + 1) → M.carrier := fun l =>
      ((famHomog g f hf (vertexSimplex l)).poly ^ (A - al l)) • ul l
    have hulA_mem : ∀ l : Fin (m + 1),
        ulA l ∈ M.piece (d₀ + (A : ℤ) * ((g.deg + df : ℕ) : ℤ)) := by
      intro l
      have hle : al l ≤ A := Finset.le_sup (Finset.mem_univ l)
      have h1 := M.smul_homogeneous
        (by simpa [Nat.mul_comm] using (famHomog g f hf (vertexSimplex l)).isHom.pow (A - al l))
        (d₀ + (al l : ℤ) * ((famHomog g f hf (vertexSimplex l)).deg : ℤ)) (hul l)
      have hdeg : (famHomog g f hf (vertexSimplex l)).deg = g.deg + df := by
        change g.deg + (0 + 1) * df = g.deg + df; ring
      have heq : d₀ + (al l : ℤ) * ((famHomog g f hf (vertexSimplex l)).deg : ℤ) +
          (((A - al l) * (famHomog g f hf (vertexSimplex l)).deg : ℕ) : ℤ) =
          d₀ + (A : ℤ) * ((g.deg + df : ℕ) : ℤ) := by
        rw [hdeg]; push_cast
        have : (al l : ℤ) + ((A - al l : ℕ) : ℤ) = (A : ℤ) := by omega
        nlinarith
      rwa [heq] at h1
    have hvalA : ∀ l : Fin (m + 1), (α (vertexSimplex l)).val =
        LocalizedModule.mk (ulA l) (monPow (famHomog g f hf (vertexSimplex l)).poly A) := by
      intro l
      rw [hval l, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      have hle : al l ≤ A := Finset.le_sup (f := al) (Finset.mem_univ l)
      simp only [Submonoid.smul_def, coe_monPow, one_smul, ulA, ← mul_smul, ← pow_add,
        Nat.add_sub_of_le hle]
    have hpair : ∀ l₁ l₂ : Fin (m + 1), ∃ r : ℕ,
        ((g.poly * f l₁ * f l₂) ^ r * f l₁ ^ A) • ulA l₂ =
        ((g.poly * f l₁ * f l₂) ^ r * f l₂ ^ A) • ulA l₁ := by
      intro l₁ l₂
      rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
      · let τ : Simplex m (0 + 1) := pairSimplex hlt
        have heq_res : (famRes M d₀ g f hf τ (0 : Fin (0 + 2)) (α (face τ (0 : Fin (0 + 2))))).val =
            (famRes M d₀ g f hf τ (1 : Fin (0 + 2)) (α (face τ (1 : Fin (0 + 2))))).val :=
          congrArg GenLocDeg.val (famCechDiff_zero_eq_of_eq_zero M d₀ g f hf α τ (congrFun hα τ))
        have hα_eq : ∀ {σ₁ σ₂ : Simplex m 0}, σ₁ = σ₂ → ∀ u : M.carrier,
            (α σ₂).val = LocalizedModule.mk u (monPow (famHomog g f hf σ₂).poly A) →
            (α σ₁).val = LocalizedModule.mk u (monPow (famHomog g f hf σ₁).poly A) := by
          rintro _ _ rfl _ h; exact h
        have h0_eq : (α (face τ (0 : Fin (0 + 2)))).val =
            LocalizedModule.mk (ulA l₂) (monPow (famHomog g f hf (face τ (0 : Fin (0 + 2)))).poly A) :=
          hα_eq (face_pairSimplex_zero hlt) (ulA l₂) (hvalA l₂)
        have h1_eq : (α (face τ (1 : Fin (0 + 2)))).val =
            LocalizedModule.mk (ulA l₁) (monPow (famHomog g f hf (face τ (1 : Fin (0 + 2)))).poly A) :=
          hα_eq (face_pairSimplex_one hlt) (ulA l₁) (hvalA l₁)
        rw [famRes_mk M d₀ g f hf τ (0 : Fin (0 + 2)) _ A _ h0_eq,
          famRes_mk M d₀ g f hf τ (1 : Fin (0 + 2)) _ A _ h1_eq, LocalizedModule.mk_eq] at heq_res
        rcases heq_res with ⟨⟨_, r, rfl⟩, hr⟩
        have hτ_poly : (famHomog g f hf τ).poly = g.poly * f l₁ * f l₂ := by
          change g.poly * famProd f τ = _
          unfold famProd; rw [Fin.prod_univ_two]
          change g.poly * (f l₁ * f l₂) = _; ring
        refine ⟨r + A, ?_⟩
        simp only [Submonoid.smul_def, coe_monPow, ← mul_smul] at hr
        have hτ0 : τ 0 = l₁ := rfl
        have hτ1 : τ 1 = l₂ := rfl
        rw [hτ_poly, hτ0, hτ1] at hr
        simpa [pow_add, mul_assoc] using hr
      · exact ⟨0, rfl⟩
      · let τ : Simplex m (0 + 1) := pairSimplex hgt
        have heq_res : (famRes M d₀ g f hf τ (0 : Fin (0 + 2)) (α (face τ (0 : Fin (0 + 2))))).val =
            (famRes M d₀ g f hf τ (1 : Fin (0 + 2)) (α (face τ (1 : Fin (0 + 2))))).val :=
          congrArg GenLocDeg.val (famCechDiff_zero_eq_of_eq_zero M d₀ g f hf α τ (congrFun hα τ))
        have hα_eq : ∀ {σ₁ σ₂ : Simplex m 0}, σ₁ = σ₂ → ∀ u : M.carrier,
            (α σ₂).val = LocalizedModule.mk u (monPow (famHomog g f hf σ₂).poly A) →
            (α σ₁).val = LocalizedModule.mk u (monPow (famHomog g f hf σ₁).poly A) := by
          rintro _ _ rfl _ h; exact h
        have h0_eq : (α (face τ (0 : Fin (0 + 2)))).val =
            LocalizedModule.mk (ulA l₁) (monPow (famHomog g f hf (face τ (0 : Fin (0 + 2)))).poly A) :=
          hα_eq (face_pairSimplex_zero hgt) (ulA l₁) (hvalA l₁)
        have h1_eq : (α (face τ (1 : Fin (0 + 2)))).val =
            LocalizedModule.mk (ulA l₂) (monPow (famHomog g f hf (face τ (1 : Fin (0 + 2)))).poly A) :=
          hα_eq (face_pairSimplex_one hgt) (ulA l₂) (hvalA l₂)
        rw [famRes_mk M d₀ g f hf τ (0 : Fin (0 + 2)) _ A _ h0_eq,
          famRes_mk M d₀ g f hf τ (1 : Fin (0 + 2)) _ A _ h1_eq, LocalizedModule.mk_eq] at heq_res
        rcases heq_res with ⟨⟨_, r, rfl⟩, hr⟩
        have hτ_poly : (famHomog g f hf τ).poly = g.poly * f l₁ * f l₂ := by
          change g.poly * famProd f τ = _
          unfold famProd; rw [Fin.prod_univ_two]
          change g.poly * (f l₂ * f l₁) = _; ring
        refine ⟨r + A, ?_⟩
        simp only [Submonoid.smul_def, coe_monPow, ← mul_smul] at hr
        have hτ0 : τ 0 = l₂ := rfl
        have hτ1 : τ 1 = l₁ := rfl
        rw [hτ_poly, hτ0, hτ1] at hr
        simpa [pow_add, mul_assoc] using hr.symm
    choose rp hrp using hpair
    let R : ℕ := Finset.univ.sup (fun p : Fin (m + 1) × Fin (m + 1) => rp p.1 p.2)
    let a' : ℕ := A + R
    let vl : Fin (m + 1) → M.carrier := fun l => ((g.poly * f l) ^ R) • ulA l
    have hvl_mem : ∀ l : Fin (m + 1), vl l ∈ M.piece (d₀ + (a' : ℤ) * ((g.deg + df : ℕ) : ℤ)) := by
      intro l
      have h1 := M.smul_homogeneous
        ((g.isHom.mul (hf l)).pow R)
        (d₀ + (A : ℤ) * ((g.deg + df : ℕ) : ℤ)) (hulA_mem l)
      have heq : d₀ + (A : ℤ) * ((g.deg + df : ℕ) : ℤ) + (((g.deg + df) * R : ℕ) : ℤ) =
          d₀ + (a' : ℤ) * ((g.deg + df : ℕ) : ℤ) := by
        simp only [a']; push_cast; ring
      rwa [heq] at h1
    have hvl_pair : ∀ l₁ l₂ : Fin (m + 1), (f l₁ ^ a') • vl l₂ = (f l₂ ^ a') • vl l₁ := by
      intro l₁ l₂
      have hle : rp l₁ l₂ ≤ R := Finset.le_sup (f := fun p : Fin (m + 1) × Fin (m + 1) => rp p.1 p.2) (Finset.mem_univ (l₁, l₂))
      have h1 := congrArg (fun z : M.carrier =>
        ((g.poly * f l₁ * f l₂) ^ (R - rp l₁ l₂)) • z) (hrp l₁ l₂)
      dsimp only [vl]
      simp only [← mul_smul] at h1 ⊢
      have hL : f l₁ ^ a' * (g.poly * f l₂) ^ R =
          (g.poly * f l₁ * f l₂) ^ (R - rp l₁ l₂) * ((g.poly * f l₁ * f l₂) ^ rp l₁ l₂ * f l₁ ^ A) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        simp only [a', mul_pow, pow_add]; ring
      have hR : f l₂ ^ a' * (g.poly * f l₁) ^ R =
          (g.poly * f l₁ * f l₂) ^ (R - rp l₁ l₂) * ((g.poly * f l₁ * f l₂) ^ rp l₁ l₂ * f l₂ ^ A) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        simp only [a', mul_pow, pow_add]; ring
      rw [hL, hR]
      exact h1
    rcases hpou a' with ⟨E, B, hEdg, hB, hE⟩
    let u_tot : M.carrier := ∑ l : Fin (m + 1), B l • vl l
    have hu_tot_mem : u_tot ∈ M.piece (d₀ + ((a' + E : ℕ) : ℤ) * (g.deg : ℤ)) := by
      apply Submodule.sum_mem
      intro l _
      have h1 := M.smul_homogeneous (hB l) (d₀ + (a' : ℤ) * ((g.deg + df : ℕ) : ℤ)) (hvl_mem l)
      have heq : d₀ + (a' : ℤ) * ((g.deg + df : ℕ) : ℤ) + ((E * g.deg - a' * df : ℕ) : ℤ) =
          d₀ + ((a' + E : ℕ) : ℤ) * (g.deg : ℤ) := by
        have : ((E * g.deg - a' * df : ℕ) : ℤ) = (E : ℤ) * (g.deg : ℤ) - (a' : ℤ) * (df : ℤ) := by
          omega
        push_cast; linarith
      rwa [heq] at h1
    let x : HLoc M d₀ g := GenLocDeg.mkFrac (a' + E) u_tot hu_tot_mem
    refine ⟨x, ?_⟩
    funext σ
    have hσ : σ = vertexSimplex (σ 0) := simplex_zero_eq_vertexSimplex σ
    rw [hσ]
    ext
    rw [famAug_mk M d₀ g f hf x (vertexSimplex (σ 0)) (a' + E) u_tot rfl, hvalA (σ 0),
      LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_monPow, one_smul]
    have hprod : (famHomog g f hf (vertexSimplex (σ 0))).poly = g.poly * f (σ 0) := by
      change g.poly * famProd f (vertexSimplex (σ 0)) = _; unfold famProd
      rw [Fin.prod_univ_one]; rfl
    rw [hprod]
    have hsum_calc : (f (σ 0) ^ a') • u_tot = (g.poly ^ E) • vl (σ 0) := by
      simp only [u_tot, Finset.smul_sum]
      have hterm : ∀ l : Fin (m + 1), (f (σ 0) ^ a') • (B l • vl l) =
          (B l * f l ^ a') • vl (σ 0) := by
        intro l
        rw [smul_comm, hvl_pair (σ 0) l, ← mul_smul]
      rw [Finset.sum_congr rfl fun l _ => hterm l, ← hE (vl (σ 0))]
    have hL : ((g.poly * f (σ 0)) ^ A) • ((f (σ 0) ^ (a' + E)) • u_tot) =
        ((g.poly * f (σ 0)) ^ A * f (σ 0) ^ E) • ((f (σ 0) ^ a') • u_tot) := by
      rw [← mul_smul, ← mul_smul, pow_add]; congr 1; ring
    simp only [vertexSimplex_apply]
    rw [hL, hsum_calc]
    simp only [vl, ← mul_smul]
    congr 1
    simp only [a', mul_pow, pow_add]; ring

set_option maxHeartbeats 800000 in
lemma graded_affine_cech_exact_pos (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (d₀ : ℤ) {m df e : ℕ} (g : HomogElem K N) (hdg : 1 ≤ g.deg)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g.poly ^ e ∈ I ⊔ Ideal.span (Set.range f)) :
    let M := gradedQuotient (GradedSModule.polyModule K N) I hI
    ∀ q : ℕ, LinearMap.range (famCechDiff M d₀ g f hf q) =
      LinearMap.ker (famCechDiff M d₀ g f hf (q + 1)) := by
  classical
  intro M
  have hpou := graded_affine_cech_pou I hI g hdg f hf he
  intro q
  ext α
  constructor
  · rintro ⟨β, rfl⟩
    exact LinearMap.ext_iff.mp (famCechDiff_comp_famCechDiff M d₀ g f hf q) β
  · intro hα
    have hrep : ∀ σ : Simplex m (q + 1), ∃ (a : ℕ) (u : M.carrier),
        u ∈ M.piece (d₀ + (a : ℤ) * ((famHomog g f hf σ).deg : ℤ)) ∧
        (α σ).val = LocalizedModule.mk u (monPow (famHomog g f hf σ).poly a) :=
      fun σ => (α σ).prop
    choose aσ uσ huσ hvalσ using hrep
    let A : ℕ := Finset.univ.sup aσ
    let uA : Simplex m (q + 1) → M.carrier := fun σ =>
      ((famHomog g f hf σ).poly ^ (A - aσ σ)) • uσ σ
    have huA_mem : ∀ σ : Simplex m (q + 1),
        uA σ ∈ M.piece (d₀ + (A : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ)) := by
      intro σ
      have hle : aσ σ ≤ A := Finset.le_sup (Finset.mem_univ σ)
      have h1 := M.smul_homogeneous
        (by simpa [Nat.mul_comm] using (famHomog g f hf σ).isHom.pow (A - aσ σ))
        (d₀ + (aσ σ : ℤ) * ((famHomog g f hf σ).deg : ℤ)) (huσ σ)
      have hdeg : (famHomog g f hf σ).deg = g.deg + (q + 2) * df := rfl
      have heq : d₀ + (aσ σ : ℤ) * ((famHomog g f hf σ).deg : ℤ) +
          (((A - aσ σ) * (famHomog g f hf σ).deg : ℕ) : ℤ) =
          d₀ + (A : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ) := by
        rw [hdeg]; push_cast
        have : (aσ σ : ℤ) + ((A - aσ σ : ℕ) : ℤ) = (A : ℤ) := by omega
        nlinarith
      rwa [heq] at h1
    have hvalA : ∀ σ : Simplex m (q + 1), (α σ).val =
        LocalizedModule.mk (uA σ) (monPow (famHomog g f hf σ).poly A) := by
      intro σ
      rw [hvalσ σ, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      have hle : aσ σ ≤ A := Finset.le_sup (f := aσ) (Finset.mem_univ σ)
      simp only [Submonoid.smul_def, coe_monPow, one_smul, uA, ← mul_smul, ← pow_add,
        Nat.add_sub_of_le hle]
    have hcoc_r : ∀ τ : Simplex m (q + 2), ∃ r : ℕ,
        ((famHomog g f hf τ).poly ^ r) •
          (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) • ((f (τ j) ^ A) • uA (face τ j))) = 0 := by
      intro τ
      have h0 : (famCechDiff M d₀ g f hf (q + 1) α τ).val = 0 :=
        congrArg GenLocDeg.val (congrFun hα τ)
      have hsum_mk : ∀ (S : Finset (Fin (q + 3)))
          (v : Fin (q + 3) → HLoc M d₀ (famHomog g f hf τ))
          (w : Fin (q + 3) → M.carrier),
          (∀ j ∈ S, (v j).val = LocalizedModule.mk (w j) (monPow (famHomog g f hf τ).poly A)) →
          (∑ j ∈ S, v j).val =
            LocalizedModule.mk (∑ j ∈ S, w j) (monPow (famHomog g f hf τ).poly A) := by
        intro S v w hvw
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          change (0 : LocalizedModule _ _) = LocalizedModule.mk 0 _
          exact (LocalizedModule.zero_mk _).symm
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          change (v j).val + (∑ i ∈ S, v i).val = _
          rw [hvw j (Finset.mem_insert_self _ _), ih (fun i hi => hvw i (Finset.mem_insert_of_mem hi)),
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, coe_monPow, one_smul, smul_add, mul_smul]
      have hterm_mk : ∀ j ∈ (Finset.univ : Finset (Fin (q + 3))),
          (((-1 : K) ^ (j : ℕ)) • famRes M d₀ g f hf τ j (α (face τ j))).val =
            LocalizedModule.mk (((-1 : K) ^ (j : ℕ)) • ((f (τ j) ^ A) • uA (face τ j)))
              (monPow (famHomog g f hf τ).poly A) := by
        intro j _
        change (MvPolynomial.C ((-1 : K) ^ (j : ℕ)) : PolyRing K N) •
            (famRes M d₀ g f hf τ j (α (face τ j))).val = _
        rw [famRes_mk M d₀ g f hf τ j _ A _ (hvalA (face τ j)), LocalizedModule.smul'_mk,
          ← MvPolynomial.algebraMap_eq, algebraMap_smul]
      have hval0 := hsum_mk Finset.univ _ _ hterm_mk
      change (∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) • famRes M d₀ g f hf τ j (α (face τ j))).val = 0 at h0
      rw [hval0, ← LocalizedModule.zero_mk (1 : Submonoid.powers _), LocalizedModule.mk_eq] at h0
      rcases h0 with ⟨⟨_, r, rfl⟩, hr⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero] at hr
      exact ⟨r, hr⟩
    choose rτ hrτ using hcoc_r
    let R : ℕ := Finset.univ.sup rτ
    let a' : ℕ := A + R
    let v : Simplex m (q + 1) → M.carrier := fun σ => ((famHomog g f hf σ).poly ^ R) • uA σ
    have hv_mem : ∀ σ : Simplex m (q + 1),
        v σ ∈ M.piece (d₀ + (a' : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ)) := by
      intro σ
      have h1 := M.smul_homogeneous
        (by simpa [Nat.mul_comm] using (famHomog g f hf σ).isHom.pow R)
        (d₀ + (A : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ)) (huA_mem σ)
      have hdeg : (famHomog g f hf σ).deg = g.deg + (q + 2) * df := rfl
      have heq : d₀ + (A : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ) +
          ((R * (famHomog g f hf σ).deg : ℕ) : ℤ) =
          d₀ + (a' : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ) := by
        rw [hdeg]; simp only [a']; push_cast; ring
      rwa [heq] at h1
    have hval_v : ∀ σ : Simplex m (q + 1), (α σ).val =
        LocalizedModule.mk (v σ) (monPow (famHomog g f hf σ).poly a') := by
      intro σ
      rw [hvalA σ, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, coe_monPow, one_smul, v, a', ← mul_smul, pow_add]
    have hv_coc : ∀ τ : Simplex m (q + 2),
        ∑ j : Fin (q + 3), ((-1 : K) ^ (j : ℕ)) • ((f (τ j) ^ a') • v (face τ j)) = 0 := by
      intro τ
      have hle : rτ τ ≤ R := Finset.le_sup (Finset.mem_univ τ)
      have h1 := congrArg (fun z : M.carrier => ((famHomog g f hf τ).poly ^ (R - rτ τ)) • z) (hrτ τ)
      rw [smul_zero, ← mul_smul, ← pow_add, Nat.sub_add_cancel hle, Finset.smul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm ((famHomog g f hf τ).poly ^ R)]
      congr 1
      dsimp only [v, a']
      rw [← mul_smul (f (τ j) ^ (A + R)), ← mul_smul ((famHomog g f hf τ).poly ^ R)]
      have hpoly : (famHomog g f hf τ).poly = f (τ j) * (famHomog g f hf (face τ j)).poly := by
        change g.poly * famProd f τ = f (τ j) * (g.poly * famProd f (face τ j))
        rw [famProd_eq_mul_face f τ j]; ring
      have hpol : f (τ j) ^ (A + R) * (famHomog g f hf (face τ j)).poly ^ R =
          (famHomog g f hf τ).poly ^ R * f (τ j) ^ A := by
        rw [hpoly, mul_pow, pow_add]; ring
      rw [hpol]
    rcases hpou a' with ⟨E, B, hEdg, hB, hE⟩
    let w : Simplex m q → M.carrier := fun ρ =>
      (famProd f ρ ^ E) •
        ∑ l : Fin (m + 1),
          if h : l ∈ Set.range ρ then 0
          else ((-1 : K) ^ (insertPos l ρ h : ℕ)) • (B l • v (insertEmb l ρ h))
    have hw_mem : ∀ ρ : Simplex m q,
        w ρ ∈ M.piece (d₀ + ((a' + E : ℕ) : ℤ) * ((famHomog g f hf ρ).deg : ℤ)) := by
      intro ρ
      have hsum_mem : (∑ l : Fin (m + 1),
          if h : l ∈ Set.range ρ then (0 : M.carrier)
          else ((-1 : K) ^ (insertPos l ρ h : ℕ)) • (B l • v (insertEmb l ρ h))) ∈
          M.piece (d₀ + ((a' + E : ℕ) : ℤ) * (g.deg : ℤ) + (a' : ℤ) * (((q + 1) * df : ℕ) : ℤ)) := by
        apply Submodule.sum_mem
        intro l _
        split_ifs with hmem
        · exact (M.piece _).zero_mem
        · apply (M.piece _).smul_mem
          have h1 := M.smul_homogeneous (hB l)
            (d₀ + (a' : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ)) (hv_mem (insertEmb l ρ hmem))
          have heq : d₀ + (a' : ℤ) * ((g.deg + (q + 2) * df : ℕ) : ℤ) +
              ((E * g.deg - a' * df : ℕ) : ℤ) =
              d₀ + ((a' + E : ℕ) : ℤ) * (g.deg : ℤ) + (a' : ℤ) * (((q + 1) * df : ℕ) : ℤ) := by
            have : ((E * g.deg - a' * df : ℕ) : ℤ) = (E : ℤ) * (g.deg : ℤ) - (a' : ℤ) * (df : ℤ) := by
              omega
            push_cast; linarith
          rwa [heq] at h1
      have h2 := M.smul_homogeneous ((famProd_isHomogeneous hf ρ).pow E) _ hsum_mem
      have heq2 : d₀ + ((a' + E : ℕ) : ℤ) * (g.deg : ℤ) + (a' : ℤ) * (((q + 1) * df : ℕ) : ℤ) +
          ((((q + 1) * df) * E : ℕ) : ℤ) =
          d₀ + ((a' + E : ℕ) : ℤ) * ((famHomog g f hf ρ).deg : ℤ) := by
        change _ = d₀ + ((a' + E : ℕ) : ℤ) * ((g.deg + (q + 1) * df : ℕ) : ℤ)
        push_cast; ring
      rwa [heq2] at h2
    let β : FamCochain M d₀ g f hf q := fun ρ =>
      GenLocDeg.mkFrac (a' + E) (w ρ) (hw_mem ρ)
    refine ⟨β, ?_⟩
    funext σ
    ext
    have hsum_mk : ∀ (S : Finset (Fin (q + 2)))
        (u_fn : Fin (q + 2) → HLoc M d₀ (famHomog g f hf σ))
        (w_fn : Fin (q + 2) → M.carrier),
        (∀ j ∈ S, (u_fn j).val = LocalizedModule.mk (w_fn j) (monPow (famHomog g f hf σ).poly (a' + E))) →
        (∑ j ∈ S, u_fn j).val =
          LocalizedModule.mk (∑ j ∈ S, w_fn j) (monPow (famHomog g f hf σ).poly (a' + E)) := by
      intro S u_fn w_fn hvw
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change (0 : LocalizedModule _ _) = LocalizedModule.mk 0 _
        exact (LocalizedModule.zero_mk _).symm
      | @insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        change (u_fn j).val + (∑ i ∈ S, u_fn i).val = _
        rw [hvw j (Finset.mem_insert_self _ _), ih (fun i hi => hvw i (Finset.mem_insert_of_mem hi)),
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, coe_monPow, one_smul, smul_add, pow_add, mul_smul]
    have hdb_val : (famCechDiff M d₀ g f hf q β σ).val =
        LocalizedModule.mk
          (∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) • ((f (σ j) ^ (a' + E)) • w (face σ j)))
          (monPow (famHomog g f hf σ).poly (a' + E)) := by
      apply hsum_mk Finset.univ
      intro j _
      change (MvPolynomial.C ((-1 : K) ^ (j : ℕ)) : PolyRing K N) •
          (famRes M d₀ g f hf σ j (β (face σ j))).val = _
      rw [famRes_mk M d₀ g f hf σ j (β (face σ j)) (a' + E) (w (face σ j)) rfl,
        LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rw [hdb_val, hval_v σ]
    have hnum_eq : ∑ j : Fin (q + 2), ((-1 : K) ^ (j : ℕ)) • ((f (σ j) ^ (a' + E)) • w (face σ j)) =
        ((famHomog g f hf σ).poly ^ E) • v σ := by
      have hstep1 : ∀ j : Fin (q + 2),
          ((-1 : K) ^ (j : ℕ)) • ((f (σ j) ^ (a' + E)) • w (face σ j)) =
          (famProd f σ ^ E) • ∑ l : Fin (m + 1),
            if h : l ∈ Set.range (face σ j) then (0 : M.carrier)
            else (((-1 : K) ^ (j : ℕ)) * ((-1 : K) ^ (insertPos l (face σ j) h : ℕ))) •
              ((f (σ j) ^ a' * B l) • v (insertEmb l (face σ j) h)) := by
        intro j
        simp only [w, ← mul_smul]
        have hpow_fac : f (σ j) ^ (a' + E) * famProd f (face σ j) ^ E =
            famProd f σ ^ E * f (σ j) ^ a' := by
          rw [famProd_eq_mul_face f σ j, mul_pow, pow_add]; ring
        rw [hpow_fac, mul_smul, smul_comm ((-1 : K) ^ (j : ℕ)), Finset.smul_sum, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with hmem
        · simp
        · rw [smul_comm (f (σ j) ^ a'), smul_comm ((-1 : K) ^ (j : ℕ)), smul_smul, ← mul_smul,
            mul_comm ((-1 : K) ^ _)]
      simp_rw [hstep1, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin (m + 1),
          (∑ j : Fin (q + 2),
            if h : l ∈ Set.range (face σ j) then (0 : M.carrier)
            else (((-1 : K) ^ (j : ℕ)) * ((-1 : K) ^ (insertPos l (face σ j) h : ℕ))) •
              ((f (σ j) ^ a' * B l) • v (insertEmb l (face σ j) h))) =
          (B l * f l ^ a') • v σ := by
        intro l
        by_cases hmem : l ∈ Set.range σ
        · rcases hmem with ⟨k, hk⟩
          rw [Finset.sum_eq_single k]
          · have hnot : l ∉ Set.range (face σ k) := by rw [range_face, ← hk]; simp
            simp only [hnot, ↓reduceDIte]
            have hdiag : ∀ (v₀ : Fin (m + 1)) (hv₀ : σ k = v₀) (hn : v₀ ∉ Set.range (face σ k)),
                (((-1 : K) ^ (k : ℕ)) * ((-1 : K) ^ (insertPos v₀ (face σ k) hn : ℕ))) •
                  ((f (σ k) ^ a' * B v₀) • v (insertEmb v₀ (face σ k) hn)) =
                  (B v₀ * f v₀ ^ a') • v σ := by
              rintro _ rfl hn
              rw [insertPos_face_of_eq σ k hn, insertEmb_face_of_eq σ k hn, ← pow_add]
              have h1 : ((-1 : K) ^ ((k : ℕ) + (k : ℕ))) = 1 := by
                rw [← two_mul, pow_mul]; norm_num
              rw [h1, one_smul, mul_comm]
            exact hdiag l hk hnot
          · intro j _ hjk
            have hjmem : l ∈ Set.range (face σ j) := by
              rw [range_face, ← hk]
              exact ⟨⟨k, rfl⟩, fun h => hjk (σ.injective h).symm⟩
            simp [hjmem]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        · let τ := insertEmb l σ hmem
          let p := insertPos l σ hmem
          have hdc := hv_coc τ
          rw [Fin.sum_univ_succAbove _ p] at hdc
          have hterm : ∀ j : Fin (q + 2),
              (if h : l ∈ Set.range (face σ j) then (0 : M.carrier)
               else (((-1 : K) ^ (j : ℕ)) * ((-1 : K) ^ (insertPos l (face σ j) h : ℕ))) •
                 ((f (σ j) ^ a' * B l) • v (insertEmb l (face σ j) h))) =
              - (((-1 : K) ^ (p : ℕ)) • (B l • (((-1 : K) ^ (p.succAbove j : ℕ)) •
                ((f (τ (p.succAbove j)) ^ a') • v (face τ (p.succAbove j)))))) := by
            intro j
            have hnot : l ∉ Set.range (face σ j) := by
              rw [range_face]; intro h; exact hmem h.1
            simp only [hnot, ↓reduceDIte]
            have hemb := insertEmb_face_of_notMem l σ hmem j hnot
            have hτj : τ (p.succAbove j) = σ j := by
              change face τ p j = σ j; rw [face_insertEmb_insertPos]
            rw [hτj, sign_insertPos_face l σ hmem j hnot]
            have hv_eq : v (insertEmb l (face σ j) hnot) = v (face τ (p.succAbove j)) :=
              congrArg v hemb
            rw [hv_eq, neg_smul, mul_smul]
            congr 1
            change ((-1 : K) ^ (p : ℕ)) • (((-1 : K) ^ (p.succAbove j : ℕ)) •
                ((f (σ j) ^ a' * B l) • v (face τ (p.succAbove j)))) = _
            congr 1
            rw [mul_smul, smul_comm (f (σ j) ^ a'), smul_comm ((-1 : K) ^ (p.succAbove j : ℕ))]
          rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_neg_distrib,
            ← Finset.smul_sum, ← Finset.smul_sum]
          have hsum_eq : ∑ j : Fin (q + 2),
              ((-1 : K) ^ (p.succAbove j : ℕ)) • ((f (τ (p.succAbove j)) ^ a') • v (face τ (p.succAbove j))) =
              - (((-1 : K) ^ (p : ℕ)) • ((f (τ p) ^ a') • v (face τ p))) :=
            eq_neg_of_add_eq_zero_right hdc
          rw [hsum_eq, smul_neg, smul_neg, neg_neg, smul_comm (B l), smul_smul, ← pow_add]
          have hsq : ((-1 : K) ^ ((p : ℕ) + (p : ℕ))) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [hsq, one_smul, ← mul_smul]
          have htp : τ p = l := insertEmb_insertPos l σ hmem
          have hfp : face τ p = σ := face_insertEmb_insertPos l σ hmem
          rw [htp, hfp]
      simp_rw [hinner]
      rw [← hE (v σ), ← mul_smul]
      congr 1
      change famProd f σ ^ E * g.poly ^ E = (g.poly * famProd f σ) ^ E
      rw [mul_pow, mul_comm]
    rw [hnum_eq, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_monPow, one_smul, ← mul_smul, ← pow_add]


/-- **Unified Affine Čech Acyclicity (`graded_affine_cech_exact`):**
For `M = gradedQuotient (polyModule K N) I hI`, any `g` homogeneous of degree `dg ≥ 1`, and
`f : Fin (m + 1) → PolyRing K N` homogeneous of degree `df` with `g^e ∈ I + ⟨f⟩`, the
augmented Čech complex `0 → (M_g)_{d₀} → C^0 → C^1 → ...` is exact everywhere! -/
theorem graded_affine_cech_exact (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    (d₀ : ℤ) {m df e : ℕ} (g : HomogElem K N) (hdg : 1 ≤ g.deg)
    (f : Fin (m + 1) → PolyRing K N) (hf : ∀ l, (f l).IsHomogeneous df)
    (he : g.poly ^ e ∈ I ⊔ Ideal.span (Set.range f)) :
    let M := gradedQuotient (GradedSModule.polyModule K N) I hI
    Function.Injective (famAug M d₀ g f hf) ∧
    LinearMap.range (famAug M d₀ g f hf) = LinearMap.ker (famCechDiff M d₀ g f hf 0) ∧
    ∀ q : ℕ, LinearMap.range (famCechDiff M d₀ g f hf q) =
      LinearMap.ker (famCechDiff M d₀ g f hf (q + 1)) :=
  ⟨graded_affine_cech_inj I hI d₀ g hdg f hf he,
   graded_affine_cech_exact_0 I hI d₀ g hdg f hf he,
   graded_affine_cech_exact_pos I hI d₀ g hdg f hf he⟩

/-! #### 5.4 Abstract First-Quadrant Double Complex Staircase (`doubleComplex_cohom_equiv`) -/

/-- A first-quadrant double complex of `K`-vector spaces with exact rows (augmented by `A^•`)
and exact columns (augmented by `B^•`). -/
structure AugmentedDoubleComplex (K : Type u) [Field K] where
  E : ℕ → ℕ → Type u
  [addE : ∀ p q, AddCommGroup (E p q)]
  [modE : ∀ p q, Module K (E p q)]
  dh : ∀ p q, E p q →ₗ[K] E (p + 1) q
  dv : ∀ p q, E p q →ₗ[K] E p (q + 1)
  dh_comp : ∀ p q, (dh (p + 1) q).comp (dh p q) = 0
  dv_comp : ∀ p q, (dv p (q + 1)).comp (dv p q) = 0
  comm : ∀ p q, (dv (p + 1) q).comp (dh p q) = (dh p (q + 1)).comp (dv p q)
  A : ℕ → Type u
  [addA : ∀ q, AddCommGroup (A q)]
  [modA : ∀ q, Module K (A q)]
  dA : ∀ q, A q →ₗ[K] A (q + 1)
  dA_comp : ∀ q, (dA (q + 1)).comp (dA q) = 0
  εA : ∀ q, A q →ₗ[K] E 0 q
  εA_inj : ∀ q, Function.Injective (εA q)
  εA_comm : ∀ q, (dv 0 q).comp (εA q) = (εA (q + 1)).comp (dA q)
  row_exact_0 : ∀ q, LinearMap.range (εA q) = LinearMap.ker (dh 0 q)
  row_exact : ∀ p q, LinearMap.range (dh p q) = LinearMap.ker (dh (p + 1) q)
  B : ℕ → Type u
  [addB : ∀ p, AddCommGroup (B p)]
  [modB : ∀ p, Module K (B p)]
  dB : ∀ p, B p →ₗ[K] B (p + 1)
  dB_comp : ∀ p, (dB (p + 1)).comp (dB p) = 0
  εB : ∀ p, B p →ₗ[K] E p 0
  εB_inj : ∀ p, Function.Injective (εB p)
  εB_comm : ∀ p, (dh p 0).comp (εB p) = (εB (p + 1)).comp (dB p)
  col_exact_0 : ∀ p, LinearMap.range (εB p) = LinearMap.ker (dv p 0)
  col_exact : ∀ p q, LinearMap.range (dv p q) = LinearMap.ker (dv p (q + 1))

attribute [instance] AugmentedDoubleComplex.addE AugmentedDoubleComplex.modE
  AugmentedDoubleComplex.addA AugmentedDoubleComplex.modA
  AugmentedDoubleComplex.addB AugmentedDoubleComplex.modB

def AugmentedDoubleComplex.transpose (D : AugmentedDoubleComplex K) :
    AugmentedDoubleComplex K where
  E p q := D.E q p
  dh p q := D.dv q p
  dv p q := D.dh q p
  dh_comp p q := D.dv_comp q p
  dv_comp p q := D.dh_comp q p
  comm p q := (D.comm q p).symm
  A := D.B
  dA := D.dB
  dA_comp := D.dB_comp
  εA := D.εB
  εA_inj := D.εB_inj
  εA_comm := D.εB_comm
  row_exact_0 := D.col_exact_0
  row_exact p q := D.col_exact q p
  B := D.A
  dB := D.dA
  dB_comp := D.dA_comp
  εB := D.εA
  εB_inj := D.εA_inj
  εB_comm := D.εA_comm
  col_exact_0 := D.row_exact_0
  col_exact p q := D.row_exact q p

def natCohom (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ n, X n →ₗ[K] X (n + 1)) (n : ℕ) : Type u :=
  match n with
  | 0 => LinearMap.ker (d 0)
  | n' + 1 => LinearMap.ker (d (n' + 1)) ⧸ (LinearMap.range (d n')).comap (LinearMap.ker (d (n' + 1))).subtype

instance instAddCommGroupNatCohom (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ n, X n →ₗ[K] X (n + 1)) (n : ℕ) : AddCommGroup (natCohom X d n) := by
  cases n with
  | zero => exact inferInstanceAs (AddCommGroup (LinearMap.ker (d 0)))
  | succ n' => exact inferInstanceAs (AddCommGroup (_ ⧸ _))

instance instModuleNatCohom (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ n, X n →ₗ[K] X (n + 1)) (n : ℕ) : Module K (natCohom X d n) := by
  cases n with
  | zero => exact inferInstanceAs (Module K (LinearMap.ker (d 0)))
  | succ n' => exact inferInstanceAs (Module K (_ ⧸ _))

abbrev totObj (D : AugmentedDoubleComplex K) (n : ℕ) : Type u :=
  ∀ p : Fin (n + 1), D.E p.val (n - p.val)

def eCast (D : AugmentedDoubleComplex K) {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    D.E p₁ q₁ →ₗ[K] D.E p₂ q₂ := by
  subst hp; subst hq; exact LinearMap.id

@[simp] lemma eCast_rfl (D : AugmentedDoubleComplex K) {p q : ℕ} (z : D.E p q) :
    eCast D rfl rfl z = z := rfl

@[simp] lemma eCast_eq_self (D : AugmentedDoubleComplex K) {p q : ℕ}
    (hp : p = p) (hq : q = q) (z : D.E p q) :
    eCast D hp hq z = z := rfl

@[simp] lemma eCast_eq_zero_iff (D : AugmentedDoubleComplex K) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.E p₁ q₁) :
    eCast D hp hq z = 0 ↔ z = 0 := by subst hp; subst hq; rfl

lemma eCast_dh_eCast (D : AugmentedDoubleComplex K) {p₁ p₂ q₁ q₂ q₃ : ℕ}
    (hp : p₁ + 1 = p₂) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃) (z : D.E p₁ q₁) :
    eCast D hp hq₂ (D.dh p₁ q₂ (eCast D rfl hq₁ z)) = eCast D hp (hq₁.trans hq₂) (D.dh p₁ q₁ z) := by
  subst hp; subst hq₁; subst hq₂; rfl

def totDiff (D : AugmentedDoubleComplex K) (n : ℕ) : totObj D n →ₗ[K] totObj D (n + 1) where
  toFun x p :=
    (if h0 : p.val = 0 then 0
     else eCast D (by omega) (by omega)
       (D.dh (p.val - 1) (n - (p.val - 1)) (x ⟨p.val - 1, by omega⟩))) +
    (if hlast : p.val = n + 1 then 0
     else ((-1 : K) ^ p.val) • eCast D rfl (by omega)
       (D.dv p.val (n - p.val) (x ⟨p.val, by omega⟩)))
  map_add' x y := by
    funext p
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [map_add, smul_add]; abel
  map_smul' c x := by
    funext p
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul, smul_add, smul_comm c]

lemma totDiff_comp_totDiff (D : AugmentedDoubleComplex K) (n : ℕ) :
    (totDiff D (n + 1)).comp (totDiff D n) = 0 := by
  have hcast_dh : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.E p₁ q₁),
      D.dh p₂ q₂ (eCast D hp hq z) = eCast D (by omega) hq (D.dh p₁ q₁ z) := by
    rintro p _ q _ rfl rfl z; rfl
  have hcast_dv : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.E p₁ q₁),
      D.dv p₂ q₂ (eCast D hp hq z) = eCast D hp (by omega) (D.dv p₁ q₁ z) := by
    rintro p _ q _ rfl rfl z; rfl
  have hcast_comp : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ} (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂)
      (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃) (z : D.E p₁ q₁),
      eCast D hp₂ hq₂ (eCast D hp₁ hq₁ z) = eCast D (hp₁.trans hp₂) (hq₁.trans hq₂) z := by
    rintro p _ _ q _ _ rfl rfl rfl rfl z; rfl
  apply LinearMap.ext; intro x; funext p
  change (totDiff D (n + 1) (totDiff D n x)) p = 0
  simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp0 : p.val = 0
  · have hne_last : ¬ (p.val = n + 1 + 1) := by omega
    have hne_last1 : ¬ (p.val = n + 1) := by omega
    simp only [hne_last, hne_last1, ↓reduceDIte]
    simp only [hp0, ↓reduceDIte, zero_add, pow_zero, one_smul]
    rw [hcast_dv, hcast_comp]
    have hdv := LinearMap.ext_iff.mp (D.dv_comp p.val (n - p.val)) (x ⟨p.val, by omega⟩)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdv
    rw [hdv, map_zero]
  · by_cases hplast : p.val = n + 2
    · have hplast' : p.val = n + 1 + 1 := hplast
      have hpm1_ne0 : ¬ (p.val - 1 = 0) := by omega
      have hpm1_last : p.val - 1 = n + 1 := by omega
      simp only [hp0, hpm1_ne0, ↓reduceDIte]
      simp only [hpm1_last, ↓reduceDIte]
      simp only [hplast', ↓reduceDIte, add_zero]
      rw [hcast_dh, hcast_comp]
      have hdh' := LinearMap.ext_iff.mp (D.dh_comp (p.val - 1 - 1) (n - (p.val - 1 - 1)))
        (x ⟨p.val - 1 - 1, by omega⟩)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdh'
      rw [hdh', map_zero]
    · have hne_last2 : ¬ (p.val = n + 1 + 1) := by omega
      simp only [hp0, hne_last2, ↓reduceDIte]
      by_cases hp1 : p.val = 1
      · have hpm1_0 : p.val - 1 = 0 := by omega
        have hpm1_nelast : ¬ (p.val - 1 = n + 1) := by omega
        simp only [hpm1_nelast, ↓reduceDIte]
        simp only [hpm1_0, ↓reduceDIte, zero_add, pow_zero, one_smul]
        by_cases hpn1 : p.val = n + 1
        · simp only [hpn1, ↓reduceDIte, add_zero]
          rw [hcast_dh, hcast_comp, hcast_dv, hcast_comp]
          have hcomm := LinearMap.ext_iff.mp (D.comm (p.val - 1) (n - (p.val - 1)))
            (x ⟨p.val - 1, by omega⟩)
          simp only [LinearMap.comp_apply] at hcomm
          have hneg : (-1 : K) ^ (n + 1) = -1 := by rw [← hpn1, hp1, pow_one]
          rw [hcomm, hneg, neg_one_smul, add_neg_cancel]
        · simp only [hpn1, ↓reduceDIte]
          rw [map_add, map_add, map_smul, map_smul, smul_add, smul_smul, hcast_dh, hcast_comp,
            hcast_dv, hcast_comp, hcast_dv, hcast_comp]
          have hdv := LinearMap.ext_iff.mp (D.dv_comp p.val (n - p.val)) (x ⟨p.val, by omega⟩)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdv
          rw [hdv, map_zero, smul_zero, add_zero]
          have hcomm := LinearMap.ext_iff.mp (D.comm (p.val - 1) (n - (p.val - 1)))
            (x ⟨p.val - 1, by omega⟩)
          simp only [LinearMap.comp_apply] at hcomm
          have hneg : (-1 : K) ^ p.val = -1 := by rw [hp1, pow_one]
          rw [hcomm, hneg, neg_one_smul, add_neg_cancel]
      · have hpm1_ne0 : ¬ (p.val - 1 = 0) := by omega
        have hpm1_nelast : ¬ (p.val - 1 = n + 1) := by omega
        simp only [hpm1_ne0, hpm1_nelast, ↓reduceDIte]
        have hdh0 : eCast D (by omega : p.val - 1 - 1 + 1 + 1 = p.val) (by omega : n - (p.val - 1 - 1) = n + 1 + 1 - p.val)
            (D.dh (p.val - 1 - 1 + 1) (n - (p.val - 1 - 1))
              (D.dh (p.val - 1 - 1) (n - (p.val - 1 - 1)) (x ⟨p.val - 1 - 1, by omega⟩))) = 0 := by
          have hdh' := LinearMap.ext_iff.mp (D.dh_comp (p.val - 1 - 1) (n - (p.val - 1 - 1)))
            (x ⟨p.val - 1 - 1, by omega⟩)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdh'
          rw [hdh', map_zero]
        have hcomm := LinearMap.ext_iff.mp (D.comm (p.val - 1) (n - (p.val - 1)))
          (x ⟨p.val - 1, by omega⟩)
        simp only [LinearMap.comp_apply] at hcomm
        have hsign : (-1 : K) ^ (p.val - 1) + (-1 : K) ^ p.val = 0 := by
          cases h : p.val with
          | zero => omega
          | succ k => simp [pow_succ]
        split_ifs with hpn1
        · rw [add_zero, map_add, map_add, map_smul, map_smul, hcast_dh, hcast_comp, hcast_dh, hcast_comp,
            hcast_dv, hcast_comp, hdh0, zero_add, hcomm, ← add_smul, hsign, zero_smul]
        · rw [map_add, map_add, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
            smul_add, smul_smul,
            hcast_dh, hcast_comp, hcast_dh, hcast_comp, hcast_dv, hcast_comp, hcast_dv, hcast_comp,
            hdh0, zero_add]
          have hdv := LinearMap.ext_iff.mp (D.dv_comp p.val (n - p.val)) (x ⟨p.val, by omega⟩)
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdv
          rw [hdv, map_zero, smul_zero, add_zero, hcomm, ← add_smul, hsign, zero_smul]

def inclA (D : AugmentedDoubleComplex K) (n : ℕ) : D.A n →ₗ[K] totObj D n where
  toFun a p := if h : p.val = 0 then eCast D h.symm (by omega) (D.εA n a) else 0
  map_add' a b := funext fun p => by dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' c a := funext fun p => by dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [map_smul]

@[simp] lemma inclA_zero (D : AugmentedDoubleComplex K) (n : ℕ) (a : D.A n) :
    inclA D n a ⟨0, Nat.succ_pos n⟩ = D.εA n a := rfl

lemma totDiff_inclA (D : AugmentedDoubleComplex K) (n : ℕ) (a : D.A n) :
    totDiff D n (inclA D n a) = inclA D (n + 1) (D.dA n a) := by
  funext p
  simp only [totDiff, inclA, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp0 : p.val = 0
  · have hnel : ¬ (p.val = n + 1) := by omega
    simp only [hnel, ↓reduceDIte]
    simp only [hp0, ↓reduceDIte, zero_add, pow_zero, one_smul]
    have hcomm := LinearMap.ext_iff.mp (D.εA_comm n) a
    simp only [LinearMap.comp_apply] at hcomm
    have hcast_dv : ∀ {p₁ p₂ q₁ q₂ : ℕ} (h1 : p₁ = p₂) (h2 : q₁ = q₂) (z : D.E p₁ q₁),
        D.dv p₂ q₂ (eCast D h1 h2 z) = eCast D h1 (by omega) (D.dv p₁ q₁ z) := by
      rintro _ _ _ _ rfl rfl _; rfl
    rw [hcast_dv, hcomm]
    have hcast_comp : ∀ {p₁ p₂ q₁ q₂ q₃ : ℕ} (h1 : p₁ = p₂) (h2 : q₁ = q₂) (h3 : q₂ = q₃) (z : D.E p₁ q₁),
        eCast D rfl h3 (eCast D h1 h2 z) = eCast D h1 (h2.trans h3) z := by
      rintro _ _ _ _ _ rfl rfl rfl _; rfl
    exact hcast_comp _ _ _ _
  · by_cases hp1 : p.val = 1
    · have hpm1 : p.val - 1 = 0 := by omega
      simp only [hp0, hpm1, ↓reduceDIte]
      have hdh_zero : D.dh (p.val - 1) (n - (p.val - 1))
          (eCast D hpm1.symm (by omega) (D.εA n a)) = 0 := by
        have h1 : ∀ {p₁ p₂ q₁ q₂ : ℕ} (h1 : p₁ = p₂) (h2 : q₁ = q₂) (z : D.E p₁ q₁),
            D.dh p₂ q₂ (eCast D h1 h2 z) = eCast D (by omega) h2 (D.dh p₁ q₁ z) := by
          rintro _ _ _ _ rfl rfl _; rfl
        rw [h1]
        have hker : D.εA n a ∈ LinearMap.ker (D.dh 0 n) := by
          rw [← D.row_exact_0 n]; exact ⟨a, rfl⟩
        rw [hker, map_zero]
      rw [hdh_zero, map_zero, zero_add]
      split_ifs <;> simp
    · have hpm1 : ¬ (p.val - 1 = 0) := by omega
      simp only [hp0, hpm1, ↓reduceDIte, map_zero, zero_add]
      split_ifs <;> simp

/-- **Staircase Equivalence (`adcCohom_A_equiv_totCohom`):**
`natCohom D.A D.dA n ≃ₗ[K] natCohom (totObj D) (totDiff D) n` for every `n : ℕ`. -/
def adcCohom_A_equiv_totCohom (D : AugmentedDoubleComplex K) (n : ℕ) :
    natCohom D.A D.dA n ≃ₗ[K] natCohom (totObj D) (totDiff D) n := by
  let singleTot : ∀ (m : ℕ) (k : Fin (m + 1)), D.E k.val (m - k.val) → totObj D m :=
    fun m k y p => if h : p = k then h ▸ y else 0
  -- One staircase step: given `z : totObj D (m + 1)` with `totDiff (m + 1) z = 0` (or `= inclA ...`),
  -- vanishing above `k + 1`, we can subtract `totDiff D m w0` to make it vanish above `k`.
  have hstep_elim : ∀ (m k : ℕ) (hkm : k ≤ m) (z : totObj D (m + 1)),
      (totDiff D (m + 1) z) ⟨k + 2, by omega⟩ = 0 →
      (∀ p : Fin (m + 2), k + 1 < p.val → z p = 0) →
      ∃ w0 : totObj D m,
        ∀ p : Fin (m + 2), k < p.val → (z - totDiff D m w0) p = 0 := by
    intro m k hkm z hz_at hvan
    have hdhk : D.dh (k + 1) (m + 1 - (k + 1)) (z ⟨k + 1, by omega⟩) = 0 := by
      have h1 := hz_at
      simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hne0 : ¬ (k + 2 = 0) := by omega
      simp only [hne0, ↓reduceDIte] at h1
      have hsecond : (if hlast : k + 2 = m + 1 + 1 then (0 : D.E (k + 2) (m + 1 + 1 - (k + 2)))
          else ((-1 : K) ^ (k + 2)) • eCast D rfl (by omega)
            (D.dv (k + 2) (m + 1 - (k + 2)) (z ⟨k + 2, by omega⟩))) = 0 := by
        split_ifs with hlast
        · rfl
        · rw [hvan ⟨k + 2, by omega⟩ (by simp), map_zero, map_zero, smul_zero]
      rw [hsecond, add_zero] at h1
      exact (eCast_eq_zero_iff D _ _ _).mp h1
    have hmem : z ⟨k + 1, by omega⟩ ∈ LinearMap.range (D.dh k (m + 1 - (k + 1))) := by
      rw [D.row_exact k (m + 1 - (k + 1))]; exact hdhk
    rcases hmem with ⟨y, hy⟩
    let w0 : totObj D m := singleTot m ⟨k, by omega⟩ (eCast D rfl (by omega : m + 1 - (k + 1) = m - k) y)
    refine ⟨w0, fun p hp => ?_⟩
    simp only [Pi.sub_apply]
    by_cases hpk1 : p.val = k + 1
    · have hp_eq : p = ⟨k + 1, by omega⟩ := Fin.ext hpk1
      rw [hp_eq]
      have hdw_at : totDiff D m w0 ⟨k + 1, by omega⟩ = z ⟨k + 1, by omega⟩ := by
        simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk]
        have hne0 : ¬ (k + 1 = 0) := by omega
        simp only [hne0, ↓reduceDIte]
        have hsecond : (if hlast : k + 1 = m + 1 then (0 : D.E (k + 1) (m + 1 - (k + 1)))
            else ((-1 : K) ^ (k + 1)) • eCast D rfl (by omega)
              (D.dv (k + 1) (m - (k + 1)) (w0 ⟨k + 1, by omega⟩))) = 0 := by
          split_ifs with hlast
          · rfl
          · have hne : (⟨k + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨k, by omega⟩ :=
              Fin.ne_of_val_ne (by simp)
            simp [w0, singleTot, hne]
        rw [hsecond, add_zero]
        have heq_k : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp)
        simp only [w0, singleTot, heq_k, ↓reduceDIte]
        have hfin : eCast D (by omega : k + 1 - 1 + 1 = k + 1) (by omega)
            (D.dh (k + 1 - 1) (m - (k + 1 - 1)) (eCast D rfl (by omega : m + 1 - (k + 1) = m - k) y)) =
            D.dh k (m + 1 - (k + 1)) y := by
          change eCast D rfl (by omega : m - k = m + 1 - (k + 1))
            (D.dh k (m - k) (eCast D rfl (by omega : m + 1 - (k + 1) = m - k) y)) = _
          rw [eCast_dh_eCast D rfl (by omega : m + 1 - (k + 1) = m - k) (by omega : m - k = m + 1 - (k + 1)) y]
          rfl
        rw [hfin, hy]
      rw [hdw_at, sub_self]
    · have hgt : k + 1 < p.val := by omega
      rw [hvan p hgt, zero_sub, neg_eq_zero]
      simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk]
      have hne0 : ¬ (p.val = 0) := by omega
      simp only [hne0, ↓reduceDIte]
      have hne1 : (⟨p.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨k, by omega⟩ :=
        Fin.ne_of_val_ne (by simp; omega)
      simp only [w0, singleTot, hne1, ↓reduceDIte, map_zero, zero_add]
      split_ifs with hlast hpk
      · rfl
      · exact absurd hpk (Fin.ne_of_val_ne (by simp; omega))
      · simp
  have hbase_zero : ∀ (m : ℕ) (z : totObj D m),
      (totDiff D m z) ⟨1, by omega⟩ = 0 →
      (∀ p : Fin (m + 1), 0 < p.val → z p = 0) →
      ∃ a : D.A m, z = inclA D m a := by
    intro m z hz1 hvan
    have hdh0 : D.dh 0 m (z ⟨0, Nat.succ_pos m⟩) = 0 := by
      have h1 := hz1
      simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hne0 : ¬ (1 = 0) := by omega
      simp only [hne0, ↓reduceDIte] at h1
      have hsecond : (if hlast : 1 = m + 1 then (0 : D.E 1 (m + 1 - 1))
          else ((-1 : K) ^ 1) • eCast D rfl (by omega)
            (D.dv 1 (m - 1) (z ⟨1, by omega⟩))) = 0 := by
        split_ifs with hlast
        · rfl
        · rw [hvan ⟨1, by omega⟩ (by simp), map_zero, map_zero, smul_zero]
      rw [hsecond, add_zero] at h1
      exact h1
    have hmem : z ⟨0, Nat.succ_pos m⟩ ∈ LinearMap.range (D.εA m) := by
      rw [D.row_exact_0 m]; exact hdh0
    rcases hmem with ⟨a, ha⟩
    refine ⟨a, funext fun p => ?_⟩
    simp only [inclA, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp0 : p.val = 0
    · simp only [hp0, ↓reduceDIte]
      have hp_eq : p = ⟨0, Nat.succ_pos m⟩ := Fin.ext hp0
      subst hp_eq; exact ha.symm
    · simp only [hp0, ↓reduceDIte]
      exact hvan p (by omega)
  have hstair : ∀ (m k : ℕ), k ≤ m + 1 → ∀ (z : totObj D (m + 1)),
      (∀ p : Fin (m + 3), 0 < p.val → (totDiff D (m + 1) z) p = 0) →
      (∀ p : Fin (m + 2), k < p.val → z p = 0) →
      ∃ (a : D.A (m + 1)) (w : totObj D m), z - totDiff D m w = inclA D (m + 1) a := by
    intro m k
    induction k with
    | zero =>
      intro _ z hz hvan
      rcases hbase_zero (m + 1) z (hz ⟨1, by omega⟩ (by simp)) hvan with ⟨a, ha⟩
      exact ⟨a, 0, by rw [map_zero, sub_zero, ha]⟩
    | succ k ih =>
      intro hkm z hz hvan
      rcases hstep_elim m k (by omega) z (hz ⟨k + 2, by omega⟩ (by simp)) hvan with ⟨w0, hw0⟩
      have hz' : ∀ p : Fin (m + 3), 0 < p.val → (totDiff D (m + 1) (z - totDiff D m w0)) p = 0 := by
        intro p hp
        have hdd : totDiff D (m + 1) (totDiff D m w0) = 0 :=
          LinearMap.ext_iff.mp (totDiff_comp_totDiff D m) w0
        rw [map_sub, hdd, sub_zero]
        exact hz p hp
      rcases ih (by omega) (z - totDiff D m w0) hz' hw0 with ⟨a, w1, hw1⟩
      refine ⟨a, w0 + w1, ?_⟩
      rw [map_add]
      calc z - (totDiff D m w0 + totDiff D m w1)
          = (z - totDiff D m w0) - totDiff D m w1 := by abel
        _ = inclA D (m + 1) a := hw1
  let cocMap : LinearMap.ker (D.dA n) →ₗ[K] LinearMap.ker (totDiff D n) := {
    toFun := fun a => ⟨inclA D n a.1, LinearMap.mem_ker.mpr (by rw [totDiff_inclA, a.2, map_zero])⟩
    map_add' := fun a b => Subtype.ext (map_add (inclA D n) a.1 b.1)
    map_smul' := fun c a => Subtype.ext (map_smul (inclA D n) c a.1)
  }
  cases n with
  | zero =>
    refine LinearEquiv.ofBijective cocMap ⟨?_, ?_⟩
    · intro a₁ a₂ h
      apply Subtype.ext
      apply D.εA_inj 0
      have h0 := congrFun (congrArg Subtype.val h) ⟨0, Nat.succ_pos 0⟩
      simpa [cocMap, inclA, eCast] using h0
    · intro z
      rcases hbase_zero 0 z.1 (congrFun z.2 ⟨1, by omega⟩) (fun p hp => by omega) with ⟨a, ha⟩
      have hda : D.dA 0 a = 0 := by
        apply D.εA_inj 1
        rw [map_zero]
        have h0 := congrFun z.2 ⟨0, Nat.succ_pos _⟩
        rw [ha, totDiff_inclA] at h0
        simpa [inclA, eCast] using h0
      exact ⟨⟨a, hda⟩, Subtype.ext ha.symm⟩
  | succ n' =>
    let Φ : natCohom D.A D.dA (n' + 1) →ₗ[K] natCohom (totObj D) (totDiff D) (n' + 1) :=
      Submodule.liftQ
        ((LinearMap.range (D.dA n')).comap (LinearMap.ker (D.dA (n' + 1))).subtype)
        (((LinearMap.range (totDiff D n')).comap (LinearMap.ker (totDiff D (n' + 1))).subtype).mkQ.comp cocMap)
        (fun a ha => by
          rcases ha with ⟨a₀, ha₀⟩
          change Submodule.Quotient.mk (cocMap a) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨inclA D n' a₀, ?_⟩
          rw [totDiff_inclA, ha₀]; rfl)
    refine LinearEquiv.ofBijective Φ ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      induction y using Submodule.Quotient.induction_on with
      | H a =>
        change Submodule.Quotient.mk a = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change Submodule.Quotient.mk (cocMap a) = 0 at hy
        rw [Submodule.Quotient.mk_eq_zero] at hy
        rcases hy with ⟨x, hx⟩
        change totDiff D n' x = inclA D (n' + 1) a.1 at hx
        have hx_pos : ∀ p : Fin (n' + 2), 0 < p.val → (totDiff D n' x) p = 0 := by
          intro p hp
          rw [hx]; dsimp only [inclA, LinearMap.coe_mk, AddHom.coe_mk]; exact dite_eq_right_iff.mpr fun h => absurd h (Nat.ne_of_gt hp)
        cases n' with
        | zero =>
          rcases hbase_zero 0 x (hx_pos ⟨1, by omega⟩ (by simp)) (fun p hp => by omega) with ⟨a₀, ha₀⟩
          refine ⟨a₀, D.εA_inj 1 ?_⟩
          have h0 := congrFun hx ⟨0, Nat.succ_pos _⟩
          rw [ha₀, totDiff_inclA] at h0
          simpa [inclA, eCast] using h0
        | succ m =>
          rcases hstair m (m + 1) le_rfl x hx_pos (fun p hp => by omega) with ⟨a₀, w, hw⟩
          refine ⟨a₀, D.εA_inj (m + 2) ?_⟩
          have hdx : totDiff D (m + 1) (inclA D (m + 1) a₀) = inclA D (m + 2) a.1 := by
            have hdd : totDiff D (m + 1) (totDiff D m w) = 0 :=
              LinearMap.ext_iff.mp (totDiff_comp_totDiff D m) w
            rw [← hw, map_sub, hdd, sub_zero, hx]
          have h0 := congrFun hdx ⟨0, Nat.succ_pos _⟩
          rw [totDiff_inclA, inclA_zero, inclA_zero] at h0
          exact h0
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H z =>
        rcases hstair n' (n' + 1) le_rfl z.1 (fun p _ => congrFun z.2 p) (fun p hp => by omega) with
          ⟨a, w, hw⟩
        have hda : D.dA (n' + 1) a = 0 := by
          apply D.εA_inj (n' + 2)
          rw [map_zero]
          have hdx : totDiff D (n' + 1) (inclA D (n' + 1) a) = 0 := by
            have hdd : totDiff D (n' + 1) (totDiff D n' w) = 0 :=
              LinearMap.ext_iff.mp (totDiff_comp_totDiff D n') w
            rw [← hw, map_sub, hdd, sub_zero, z.2]
          have h0 := congrFun hdx ⟨0, Nat.succ_pos _⟩
          rw [totDiff_inclA, inclA_zero] at h0
          exact h0
        refine ⟨Submodule.Quotient.mk ⟨a, hda⟩, ?_⟩
        change Submodule.Quotient.mk (cocMap ⟨a, hda⟩) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        refine ⟨-w, ?_⟩
        rw [map_neg]
        change -totDiff D n' w = inclA D (n' + 1) a - z.1
        rw [← hw]; abel

def totObjTransposeEquiv (D : AugmentedDoubleComplex K) (n : ℕ) :
    totObj D n ≃ₗ[K] totObj D.transpose n where
  toFun x p :=
    ((-1 : K) ^ (p.val * (n - p.val))) •
      eCast D rfl (by have := p.isLt; omega : n - (n - p.val) = p.val)
        (x ⟨n - p.val, by omega⟩)
  invFun y p :=
    ((-1 : K) ^ (p.val * (n - p.val))) •
      eCast D (by have := p.isLt; omega : n - (n - p.val) = p.val) rfl
        (y ⟨n - p.val, by omega⟩)
  map_add' x y := funext fun p => by
    change ((-1 : K) ^ (p.val * (n - p.val))) • eCast D rfl _ ((x + y) ⟨n - p.val, _⟩) =
      ((-1 : K) ^ (p.val * (n - p.val))) • eCast D rfl _ (x ⟨n - p.val, _⟩) +
      ((-1 : K) ^ (p.val * (n - p.val))) • eCast D rfl _ (y ⟨n - p.val, _⟩)
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c x := funext fun p => by
    change ((-1 : K) ^ (p.val * (n - p.val))) • eCast D rfl _ ((c • x) ⟨n - p.val, _⟩) =
      c • (((-1 : K) ^ (p.val * (n - p.val))) • eCast D rfl _ (x ⟨n - p.val, _⟩))
    simp only [Pi.smul_apply, map_smul, smul_comm c]
  left_inv x := by
    funext p
    have hidx : (⟨n - (n - p.val), by omega⟩ : Fin (n + 1)) = p :=
      Fin.ext (by dsimp only; have := p.isLt; omega)
    have hmul : (n - p.val) * (n - (n - p.val)) = p.val * (n - p.val) := by
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ p.isLt), mul_comm]
    simp only [map_smul, smul_smul, hmul, ← pow_add]
    have hsq : ((-1 : K) ^ (p.val * (n - p.val) + p.val * (n - p.val))) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsq, one_smul]
    have hcast : ∀ (q : Fin (n + 1)) (hq : q = p) (h1 : q.val = p.val) (h2 : n - q.val = n - p.val),
        eCast D h1 rfl (eCast D rfl h2 (x q)) = x p := by
      rintro _ rfl _ _; rfl
    exact hcast ⟨n - (n - p.val), by omega⟩ hidx _ _
  right_inv y := by
    funext p
    have hidx : (⟨n - (n - p.val), by omega⟩ : Fin (n + 1)) = p :=
      Fin.ext (by dsimp only; have := p.isLt; omega)
    have hmul : (n - p.val) * (n - (n - p.val)) = p.val * (n - p.val) := by
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ p.isLt), mul_comm]
    simp only [map_smul, smul_smul, hmul, ← pow_add]
    have hsq : ((-1 : K) ^ (p.val * (n - p.val) + p.val * (n - p.val))) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsq, one_smul]
    have hcast : ∀ (q : Fin (n + 1)) (hq : q = p) (h1 : n - q.val = n - p.val) (h2 : q.val = p.val),
        eCast D rfl h2 (eCast D h1 rfl (y q)) = y p := by
      rintro _ rfl _ _; rfl
    exact hcast ⟨n - (n - p.val), by omega⟩ hidx _ _

@[simp] lemma totObjTransposeEquiv_apply (D : AugmentedDoubleComplex K) (n : ℕ)
    (x : totObj D n) (p : Fin (n + 1)) :
    totObjTransposeEquiv D n x p =
      ((-1 : K) ^ (p.val * (n - p.val))) •
        eCast D rfl (by have := p.isLt; omega : n - (n - p.val) = p.val)
          (x ⟨n - p.val, by omega⟩) := rfl

lemma eCast_transpose_eq (D : AugmentedDoubleComplex K) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.transpose.E p₁ q₁) :
    eCast D.transpose hp hq z = eCast D hq hp z := by
  subst hp; subst hq; rfl

lemma totDiff_totObjTransposeEquiv (D : AugmentedDoubleComplex K) (n : ℕ) (x : totObj D n) :
    totDiff D.transpose n (totObjTransposeEquiv D n x) =
      totObjTransposeEquiv D (n + 1) (totDiff D n x) := by
  have hcast_dh : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.E p₁ q₁),
      D.dh p₂ q₂ (eCast D hp hq z) = eCast D (by omega) hq (D.dh p₁ q₁ z) := by
    rintro _ _ _ _ rfl rfl _; rfl
  have hcast_dv : ∀ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) (z : D.E p₁ q₁),
      D.dv p₂ q₂ (eCast D hp hq z) = eCast D hp (by omega) (D.dv p₁ q₁ z) := by
    rintro _ _ _ _ rfl rfl _; rfl
  have hcast_comp : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ} (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂)
      (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃) (z : D.E p₁ q₁),
      eCast D hp₂ hq₂ (eCast D hp₁ hq₁ z) = eCast D (hp₁.trans hp₂) (hq₁.trans hq₂) z := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl _; rfl
  have hx_cast : ∀ (i j : Fin (n + 1)) (hij : i = j) (hp : i.val = j.val) (hq : n - i.val = n - j.val),
      eCast D hp hq (x i) = x j := by
    rintro i _ rfl _ _; rfl
  funext p
  simp only [totDiff, LinearMap.coe_mk, AddHom.coe_mk, totObjTransposeEquiv_apply]
  by_cases hp0 : p.val = 0
  · have hp_eq : p = ⟨0, Nat.succ_pos _⟩ := Fin.ext hp0
    rw [hp_eq]
    simp only [Nat.zero_ne_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.sub_zero, ↓reduceDIte, zero_mul, pow_zero, one_smul, zero_add, add_zero]
    rw [eCast_transpose_eq]
    change eCast D _ _ (D.dh n 0 (eCast D _ _ (x ⟨n, by omega⟩))) =
      eCast D _ _ (eCast D _ _ (D.dh (n + 1 - 1) (n - (n + 1 - 1)) (x ⟨n + 1 - 1, by omega⟩)))
    rw [hcast_dh, hcast_comp, hcast_comp]
    have hi : (⟨n, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - 1, by omega⟩ := Fin.ext (by simp)
    have hfin : ∀ (i j : Fin (n + 1)) (hij : i = j) (hp₁ : i.val + 1 = n + 1) (hq₁ : n - i.val = 0)
        (hp₂ : j.val + 1 = n + 1) (hq₂ : n - j.val = 0),
        eCast D hp₁ hq₁ (D.dh i.val (n - i.val) (x i)) = eCast D hp₂ hq₂ (D.dh j.val (n - j.val) (x j)) := by
      rintro i _ rfl _ _ _ _; rfl
    exact hfin ⟨n, by omega⟩ ⟨n + 1 - 1, by omega⟩ hi _ _ _ _
  · by_cases hplast : p.val = n + 1
    · have hp_eq : p = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext hplast
      rw [hp_eq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self,
        Nat.zero_ne_add_one, ↓reduceDIte, mul_zero, pow_zero, one_smul, add_zero, zero_add]
      rw [eCast_transpose_eq]
      change eCast D _ _ (D.dv (n - (n + 1 - 1)) (n + 1 - 1)
          (((-1 : K) ^ ((n + 1 - 1) * (n - (n + 1 - 1)))) •
            eCast D _ _ (x ⟨n - (n + 1 - 1), by omega⟩))) =
        eCast D _ _ (eCast D _ _ (D.dv (n + 1 - (n + 1)) (n - (n + 1 - (n + 1)))
          (x ⟨n + 1 - (n + 1), by omega⟩)))
      have hpow0 : ((-1 : K) ^ ((n + 1 - 1) * (n - (n + 1 - 1)))) = 1 := by
        have : n - (n + 1 - 1) = 0 := by omega
        rw [this, mul_zero, pow_zero]
      rw [hpow0, one_smul, hcast_dv, hcast_comp, hcast_comp]
      have hi : (⟨n - (n + 1 - 1), by omega⟩ : Fin (n + 1)) = ⟨n + 1 - (n + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hfin : ∀ (i j : Fin (n + 1)) (hij : i = j) {p₀ q₀ : ℕ}
          (hp₁ : i.val = p₀) (hq₁ : n - i.val + 1 = q₀)
          (hp₂ : j.val = p₀) (hq₂ : n - j.val + 1 = q₀),
          eCast D hp₁ hq₁ (D.dv i.val (n - i.val) (x i)) = eCast D hp₂ hq₂ (D.dv j.val (n - j.val) (x j)) := by
        rintro i _ rfl _ _ _ _ _ _; rfl
      exact hfin ⟨n - (n + 1 - 1), by omega⟩ ⟨n + 1 - (n + 1), by omega⟩ hi _ _ _ _
    · have hrev_ne0 : ¬ (n + 1 - p.val = 0) := by omega
      have hrev_nel : ¬ (n + 1 - p.val = n + 1) := by omega
      simp only [hp0, hplast, hrev_ne0, hrev_nel, ↓reduceDIte]
      rw [map_add, smul_add]
      conv_rhs => rw [add_comm]
      congr 1
      · have hsign : (-1 : K) ^ ((p.val - 1) * (n - (p.val - 1))) =
            (-1 : K) ^ (p.val * (n + 1 - p.val)) * (-1 : K) ^ (n + 1 - p.val) := by
          rw [← pow_add]
          have hmod : ((p.val - 1) * (n - (p.val - 1))) + 2 * (n + 1 - p.val) =
              p.val * (n + 1 - p.val) + (n + 1 - p.val) := by
            cases h : p.val with
            | zero => omega
            | succ k => simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]; ring
          rw [← hmod, pow_add, pow_mul]
          norm_num
        rw [eCast_transpose_eq]
        change eCast D _ _ (D.dv (n - (p.val - 1)) (p.val - 1)
            (((-1 : K) ^ ((p.val - 1) * (n - (p.val - 1)))) •
              eCast D _ _ (x ⟨n - (p.val - 1), by omega⟩))) =
          ((-1 : K) ^ (p.val * (n + 1 - p.val))) • eCast D _ _
            (((-1 : K) ^ (n + 1 - p.val)) • eCast D _ _
              (D.dv (n + 1 - p.val) (n - (n + 1 - p.val)) (x ⟨n + 1 - p.val, by omega⟩)))
        simp only [map_smul, smul_smul, hsign]
        congr 1
        rw [hcast_dv, hcast_comp, hcast_comp]
        have hi : (⟨n - (p.val - 1), by omega⟩ : Fin (n + 1)) = ⟨n + 1 - p.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hfin : ∀ (i j : Fin (n + 1)) (hij : i = j)
            (hp₁ : i.val = n + 1 - p.val) (hq₁ : n - i.val + 1 = p.val)
            (hp₂ : j.val = n + 1 - p.val) (hq₂ : n - j.val + 1 = p.val),
            eCast D hp₁ hq₁ (D.dv i.val (n - i.val) (x i)) =
              eCast D hp₂ hq₂ (D.dv j.val (n - j.val) (x j)) := by
          rintro i _ rfl _ _ _ _; rfl
        exact hfin ⟨n - (p.val - 1), by omega⟩ ⟨n + 1 - p.val, by omega⟩ hi _ _ _ _
      · have hsign : (-1 : K) ^ p.val * (-1 : K) ^ (p.val * (n - p.val)) =
            (-1 : K) ^ (p.val * (n + 1 - p.val)) := by
          rw [← pow_add]
          have hsum : p.val + p.val * (n - p.val) = p.val * (n + 1 - p.val) := by
            have h1 : n + 1 - p.val = (n - p.val) + 1 := by omega
            rw [h1]; ring
          rw [hsum]
        rw [eCast_transpose_eq]
        change ((-1 : K) ^ p.val) • eCast D _ _ (D.dh (n - p.val) p.val
            (((-1 : K) ^ (p.val * (n - p.val))) •
              eCast D _ _ (x ⟨n - p.val, by omega⟩))) =
          ((-1 : K) ^ (p.val * (n + 1 - p.val))) • eCast D _ _
            (eCast D _ _ (D.dh (n + 1 - p.val - 1) (n - (n + 1 - p.val - 1))
              (x ⟨n + 1 - p.val - 1, by omega⟩)))
        simp only [map_smul, smul_smul, hsign]
        congr 1
        rw [hcast_dh, hcast_comp, hcast_comp]
        have hi : (⟨n - p.val, by omega⟩ : Fin (n + 1)) = ⟨n + 1 - p.val - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hfin : ∀ (i j : Fin (n + 1)) (hij : i = j)
            (hp₁ : i.val + 1 = n + 1 - p.val) (hq₁ : n - i.val = p.val)
            (hp₂ : j.val + 1 = n + 1 - p.val) (hq₂ : n - j.val = p.val),
            eCast D hp₁ hq₁ (D.dh i.val (n - i.val) (x i)) =
              eCast D hp₂ hq₂ (D.dh j.val (n - j.val) (x j)) := by
          rintro i _ rfl _ _ _ _; rfl
        exact hfin ⟨n - p.val, by omega⟩ ⟨n + 1 - p.val - 1, by omega⟩ hi _ _ _ _

/-- **Double Complex Cohomology Equivalence (`doubleComplex_cohom_equiv`):**
For any `AugmentedDoubleComplex K` with exact rows and columns, `H^n(A) ≃ₗ[K] H^n(B)` for every `n`. -/
def doubleComplex_cohom_equiv (D : AugmentedDoubleComplex K) (n : ℕ) :
    natCohom D.A D.dA n ≃ₗ[K] natCohom D.B D.dB n := by
  have htot : natCohom (totObj D) (totDiff D) n ≃ₗ[K]
      natCohom (totObj D.transpose) (totDiff D.transpose) n := by
    let e_coc : LinearMap.ker (totDiff D n) ≃ₗ[K] LinearMap.ker (totDiff D.transpose n) := {
      toFun := fun x => ⟨totObjTransposeEquiv D n x.1,
        LinearMap.mem_ker.mpr (by rw [totDiff_totObjTransposeEquiv, x.2, map_zero])⟩
      invFun := fun y => ⟨(totObjTransposeEquiv D n).symm y.1, by
        apply (totObjTransposeEquiv D (n + 1)).injective
        rw [← totDiff_totObjTransposeEquiv, LinearEquiv.apply_symm_apply, y.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (totObjTransposeEquiv D n) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (totObjTransposeEquiv D n) c x.1)
      left_inv := fun x => Subtype.ext ((totObjTransposeEquiv D n).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((totObjTransposeEquiv D n).apply_symm_apply y.1)
    }
    cases n with
    | zero => exact e_coc
    | succ n' =>
      refine Submodule.Quotient.equiv _ _ e_coc ?_
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨w, hw⟩, hxy⟩
        have hy_eq : totObjTransposeEquiv D (n' + 1) x = y := congrArg Subtype.val hxy
        refine ⟨totObjTransposeEquiv D n' w, ?_⟩
        rw [totDiff_totObjTransposeEquiv, hw, hy_eq]
      · rintro ⟨w, hw⟩
        refine ⟨e_coc.symm ⟨y, hy⟩, ?_, e_coc.apply_symm_apply ⟨y, hy⟩⟩
        refine ⟨(totObjTransposeEquiv D n').symm w, ?_⟩
        apply (totObjTransposeEquiv D (n' + 1)).injective
        rw [← totDiff_totObjTransposeEquiv, LinearEquiv.apply_symm_apply, hw]
        exact ((totObjTransposeEquiv D (n' + 1)).apply_symm_apply y).symm
  exact (adcCohom_A_equiv_totCohom D n).trans
    (htot.trans (adcCohom_A_equiv_totCohom D.transpose n).symm)

/-! #### 5.5 Instantiating the Double Complex for `X` and `s` (`finite_pushforward_cechH_equiv`) -/

def simplexHomog {p : ℕ} (σ : Simplex N p) : HomogElem K N :=
  ⟨simplexProd K σ, p + 1, simplexProd_isHomogeneous K σ⟩

def famProdHomog {r k q : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l, (s l).IsHomogeneous k) (τ : Simplex r q) : HomogElem K N :=
  ⟨famProd s τ, (q + 1) * k, famProd_isHomogeneous hs τ⟩

def locDegZeroEquivHLoc (M : GradedSModule K N) (d₀ : ℤ) {p : ℕ} (σ : Simplex N p) :
    LocDegZero (M.twist d₀) σ ≃ₗ[K] HLoc M d₀ (simplexHomog σ) where
  toFun x := ⟨x.val, by
    rcases x.prop with ⟨a, m, hm, hx⟩
    refine ⟨a, m, ?_, hx⟩
    change m ∈ M.piece ((a : ℤ) * ((p : ℤ) + 1) + d₀) at hm
    have heq : (a : ℤ) * ((p : ℤ) + 1) + d₀ = d₀ + (a : ℤ) * ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at hm⟩
  invFun y := ⟨y.val, by
    rcases y.prop with ⟨a, m, hm, hy⟩
    refine ⟨a, m, ?_, hy⟩
    change m ∈ M.piece ((a : ℤ) * ((p : ℤ) + 1) + d₀)
    have heq : d₀ + (a : ℤ) * ((p + 1 : ℕ) : ℤ) = (a : ℤ) * ((p : ℤ) + 1) + d₀ := by push_cast; ring
    rwa [← heq]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma pushforward_act_pow (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (j : Fin k)
    {q : ℕ} (τ : Simplex r q) (a : ℕ)
    (x : (finite_pushforward_graded_module I hI hk s hs j).carrier) :
    ((simplexProd K τ ^ a) • x).1 = (famProd s τ ^ a) • x.1 := by
  change pushforwardAlgHom I s (simplexProd K τ ^ a) * x.1 = (famProd s τ ^ a) • x.1
  have hpoly : pushforwardAlgHom I s (simplexProd K τ) = Ideal.Quotient.mk I (famProd s τ) := by
    unfold simplexProd famProd
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun l _ => pushforwardAlgHom_X I s (τ l)
  rw [map_pow, hpoly, ← map_pow]
  induction x.1 using Submodule.Quotient.induction_on with
  | H p => rfl

def pushforwardLocEquivHLoc (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) {q : ℕ} (τ : Simplex r q) :
    LocDegZero ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ ≃ₗ[K]
      HLoc (gradedQuotient (GradedSModule.polyModule K N) I hI)
        (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ) := by
  let Mj := finite_pushforward_graded_module I hI hk s hs j
  let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
  let d₀ : ℤ := n * (k : ℤ) + (j : ℤ)
  have hact := pushforward_act_pow I hI hk s hs j τ
  have hmem_Mj : ∀ (a : ℕ) (u : MQ.carrier),
      u ∈ MQ.piece (d₀ + (a : ℤ) * (((q + 1) * k : ℕ) : ℤ)) →
      u ∈ (pushforwardSubmodule I hI s hs j) := by
    intro a u hu d hd
    rw [MQ.proj_of_mem hu] at hd
    split_ifs at hd with hdeq
    · refine ⟨n + (a : ℤ) * ((q + 1 : ℕ) : ℤ), ?_⟩
      rw [hdeq]; simp only [d₀]; push_cast; ring
    · exact absurd rfl hd
  let toMQ : Mj.carrier → MQ.carrier := fun x => x.1
  have hfwd_wd : ∀ {a₁ a₂ : ℕ} {x₁ x₂ : Mj.carrier},
      (LocalizedModule.mk x₁ (simplexPow K τ a₁) :
        LocalizedModule (Submonoid.powers (simplexProd K τ)) Mj.carrier) =
      LocalizedModule.mk x₂ (simplexPow K τ a₂) →
      (LocalizedModule.mk (toMQ x₁) (monPow (famProd s τ) a₁) :
        LocalizedModule (Submonoid.powers (famProd s τ)) MQ.carrier) =
      LocalizedModule.mk (toMQ x₂) (monPow (famProd s τ) a₂) := by
    intro a₁ a₂ x₁ x₂ h
    rw [LocalizedModule.mk_eq] at h ⊢
    rcases h with ⟨⟨_, t, rfl⟩, ht⟩
    refine ⟨(monPow (famProd s τ) t), ?_⟩
    have ht' := congrArg Subtype.val ht
    simp only [Submonoid.smul_def, coe_simplexPow, coe_monPow, toMQ] at ht' ⊢
    simp only [hact] at ht'
    exact ht'
  have hinv_wd : ∀ {a₁ a₂ : ℕ} {x₁ x₂ : Mj.carrier},
      (LocalizedModule.mk (toMQ x₁) (monPow (famProd s τ) a₁) :
        LocalizedModule (Submonoid.powers (famProd s τ)) MQ.carrier) =
      LocalizedModule.mk (toMQ x₂) (monPow (famProd s τ) a₂) →
      (LocalizedModule.mk x₁ (simplexPow K τ a₁) :
        LocalizedModule (Submonoid.powers (simplexProd K τ)) Mj.carrier) =
      LocalizedModule.mk x₂ (simplexPow K τ a₂) := by
    intro a₁ a₂ x₁ x₂ h
    rw [LocalizedModule.mk_eq] at h ⊢
    rcases h with ⟨⟨_, t, rfl⟩, ht⟩
    refine ⟨simplexPow K τ t, ?_⟩
    apply Subtype.ext
    simp only [Submonoid.smul_def, coe_simplexPow, coe_monPow] at ht ⊢
    simp only [hact]
    exact ht
  let toF : LocDegZero (Mj.twist n) τ → HLoc MQ d₀ (famProdHomog s hs τ) :=
    fun x =>
      let a := x.prop.choose
      let m := x.prop.choose_spec.choose
      have hm : m.1 ∈ MQ.piece (d₀ + (a : ℤ) * (((q + 1) * k : ℕ) : ℤ)) := by
        have h1 : m.1 ∈ MQ.piece (((a : ℤ) * (q + 1) + n) * (k : ℤ) + (j : ℤ)) :=
          x.prop.choose_spec.choose_spec.1
        have heq : ((a : ℤ) * (q + 1) + n) * (k : ℤ) + (j : ℤ) =
            d₀ + (a : ℤ) * (((q + 1) * k : ℕ) : ℤ) := by simp only [d₀]; push_cast; ring
        rwa [heq] at h1
      GenLocDeg.mkFrac a m.1 hm
  have htoF_mk : ∀ (x : LocDegZero (Mj.twist n) τ) (a : ℕ) (m : Mj.carrier),
      x.val = LocalizedModule.mk m (simplexPow K τ a) →
      (toF x).val = LocalizedModule.mk (toMQ m) (monPow (famProd s τ) a) := by
    intro x a m hx
    exact hfwd_wd (x.prop.choose_spec.choose_spec.2.symm.trans hx)
  let invF : HLoc MQ d₀ (famProdHomog s hs τ) → LocDegZero (Mj.twist n) τ :=
    fun y =>
      let a := y.prop.choose
      let u := y.prop.choose_spec.choose
      let hu := y.prop.choose_spec.choose_spec.1
      let m : Mj.carrier := ⟨u, hmem_Mj a u hu⟩
      have hm : m ∈ (Mj.twist n).piece ((a : ℤ) * (q + 1)) := by
        change u ∈ MQ.piece (((a : ℤ) * (q + 1) + n) * (k : ℤ) + (j : ℤ))
        have heq : d₀ + (a : ℤ) * (((q + 1) * k : ℕ) : ℤ) =
            ((a : ℤ) * (q + 1) + n) * (k : ℤ) + (j : ℤ) := by simp only [d₀]; push_cast; ring
        rwa [← heq]
      LocDegZero.mkFrac a m hm
  have hinvF_mk : ∀ (y : HLoc MQ d₀ (famProdHomog s hs τ))
      (a : ℕ) (m : Mj.carrier),
      y.val = LocalizedModule.mk (toMQ m) (monPow (famProd s τ) a) →
      (invF y).val = LocalizedModule.mk m (simplexPow K τ a) := by
    intro y a m hy
    exact hinv_wd (y.prop.choose_spec.choose_spec.2.symm.trans hy)
  refine
    { toFun := toF
      invFun := invF
      map_add' := fun x₁ x₂ => by
        ext
        rcases x₁.prop with ⟨a₁, m₁, _, hx₁⟩
        rcases x₂.prop with ⟨a₂, m₂, _, hx₂⟩
        have hx12 : (x₁ + x₂).val = LocalizedModule.mk
            ((simplexProd K τ ^ a₂) • m₁ + (simplexProd K τ ^ a₁) • m₂) (simplexPow K τ (a₁ + a₂)) := by
          change x₁.val + x₂.val = _
          rw [hx₁, hx₂, LocalizedModule.mk_add_mk]
          congr 1; ext; simp [pow_add]
        rw [htoF_mk (x₁ + x₂) (a₁ + a₂) _ hx12]
        change _ = (toF x₁).val + (toF x₂).val
        rw [htoF_mk x₁ a₁ m₁ hx₁, htoF_mk x₂ a₂ m₂ hx₂]
        have hadd_mk : (LocalizedModule.mk (toMQ m₁) (monPow (famProd s τ) a₁) :
              LocalizedModule (Submonoid.powers (famProd s τ)) MQ.carrier) +
            LocalizedModule.mk (toMQ m₂) (monPow (famProd s τ) a₂) =
            LocalizedModule.mk
              ((monPow (famProd s τ) a₂) • toMQ m₁ + (monPow (famProd s τ) a₁) • toMQ m₂)
              (monPow (famProd s τ) a₁ * monPow (famProd s τ) a₂) :=
          LocalizedModule.mk_add_mk
        have hnum : toMQ ((simplexProd K τ ^ a₂) • m₁ + (simplexProd K τ ^ a₁) • m₂) =
            (monPow (famProd s τ) a₂) • toMQ m₁ + (monPow (famProd s τ) a₁) • toMQ m₂ := by
          let m₁' : Mj.carrier := m₁
          let m₂' : Mj.carrier := m₂
          change ((simplexProd K τ ^ a₂) • m₁').1 + ((simplexProd K τ ^ a₁) • m₂').1 =
            (famProd s τ ^ a₂) • m₁'.1 + (famProd s τ ^ a₁) • m₂'.1
          rw [hact a₂ m₁', hact a₁ m₂']
        have hden : monPow (famProd s τ) (a₁ + a₂) = monPow (famProd s τ) a₁ * monPow (famProd s τ) a₂ := by
          ext; simp [pow_add]
        refine Eq.trans ?_ hadd_mk.symm
        rw [hnum, hden]
      map_smul' := fun c x => by
        ext
        rcases x.prop with ⟨a, m, _, hx⟩
        have hcx : (c • x).val = LocalizedModule.mk (c • m) (simplexPow K τ a) := by
          change (MvPolynomial.C c : PolyRing K r) • x.val = _
          rw [hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
        rw [htoF_mk (c • x) a (c • m) hcx]
        change LocalizedModule.mk (toMQ (c • m)) (monPow (famProd s τ) a) =
          (MvPolynomial.C c : PolyRing K N) • (toF x).val
        rw [htoF_mk x a m hx]
        have hsm_mk : (MvPolynomial.C c : PolyRing K N) •
            (LocalizedModule.mk (toMQ m) (monPow (famProd s τ) a) :
              LocalizedModule (Submonoid.powers (famProd s τ)) MQ.carrier) =
            LocalizedModule.mk ((MvPolynomial.C c : PolyRing K N) • toMQ m) (monPow (famProd s τ) a) :=
          LocalizedModule.smul'_mk _ _ _
        have hcm : toMQ (c • m) = (MvPolynomial.C c : PolyRing K N) • toMQ m := by
          change c • (m.1 : MQ.carrier) = (MvPolynomial.C c : PolyRing K N) • (m.1 : MQ.carrier)
          rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
        refine Eq.trans ?_ hsm_mk.symm
        rw [hcm]
      left_inv := fun x => by
        ext
        rcases x.prop with ⟨a, m, _, hx⟩
        let m' : Mj.carrier := m
        exact (hinvF_mk (toF x) a m' (htoF_mk x a m' hx)).trans hx.symm
      right_inv := fun y => by
        ext
        rcases y.prop with ⟨a, u, hu, hy⟩
        let m : Mj.carrier := ⟨u, hmem_Mj a u hu⟩
        exact (htoF_mk (invF y) a m (hinvF_mk y a m hy)).trans hy.symm }

lemma pushforwardLocEquivHLoc_mk (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) {q : ℕ} (τ : Simplex r q)
    (x : LocDegZero ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ)
    (a : ℕ) (m : (finite_pushforward_graded_module I hI hk s hs j).carrier)
    (hx : x.val = LocalizedModule.mk m (simplexPow K τ a)) :
    (pushforwardLocEquivHLoc I hI hk s hs j n τ x).val =
      LocalizedModule.mk m.1 (monPow (famProd s τ) a) := by
  let Mj := finite_pushforward_graded_module I hI hk s hs j
  let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
  have h1 : (LocalizedModule.mk (x.prop.choose_spec.choose : Mj.carrier) (simplexPow K τ x.prop.choose) :
      LocalizedModule (Submonoid.powers (simplexProd K τ)) Mj.carrier) =
      LocalizedModule.mk m (simplexPow K τ a) :=
    x.prop.choose_spec.choose_spec.2.symm.trans hx
  have h1' := (@LocalizedModule.mk_eq (PolyRing K r) _ (Submonoid.powers (simplexProd K τ))
    Mj.carrier Mj.addCommGroup.toAddCommMonoid Mj.moduleS _ _ _ _).mp h1
  rcases h1' with ⟨⟨_, t, rfl⟩, ht⟩
  change (LocalizedModule.mk (x.prop.choose_spec.choose.1 : MQ.carrier) (monPow (famProd s τ) x.prop.choose) :
      LocalizedModule (Submonoid.powers (famProd s τ)) MQ.carrier) =
    LocalizedModule.mk (m.1 : MQ.carrier) (monPow (famProd s τ) a)
  refine (@LocalizedModule.mk_eq (PolyRing K N) _ (Submonoid.powers (famProd s τ))
    MQ.carrier MQ.addCommGroup.toAddCommMonoid MQ.moduleS _ _ _ _).mpr ?_
  refine ⟨(monPow (famProd s τ) t), ?_⟩
  let m0 : Mj.carrier := x.prop.choose_spec.choose
  have ht' : ((simplexProd K τ ^ t) • ((simplexProd K τ ^ a) • m0)).1 =
      ((simplexProd K τ ^ t) • ((simplexProd K τ ^ x.prop.choose) • m)).1 :=
    congrArg Subtype.val ht
  simp only [pushforward_act_pow I hI hk s hs j τ] at ht'
  exact ht'

/-- Coordinate variables `X_0, ..., X_N` as a family in `PolyRing K N`. -/
def pfX (K : Type u) [Field K] (N : ℕ) : Fin (N + 1) → PolyRing K N :=
  fun i => MvPolynomial.X i

lemma pfX_isHom (K : Type u) [Field K] (N : ℕ) (i : Fin (N + 1)) :
    (pfX K N i).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X K i

/-- Coordinate-swap `K`-linear isomorphism between double-localized pieces for any `M`. -/
def pfSwap (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) {p q' : ℕ} (σ : Simplex N p) (τ : Simplex r q') :
    HLoc M d₀ (famHomog (simplexHomog σ) s hs τ) ≃ₗ[K]
      HLoc M d₀ (famHomog (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ) :=
  hlocCast
    (by
      change simplexProd K σ * famProd s τ = famProd s τ * famProd (pfX K N) σ
      have : famProd (pfX K N) σ = simplexProd K σ := rfl
      rw [this, mul_comm])
    (by
      change (p + 1) + (q' + 1) * k = (q' + 1) * k + (p + 1) * 1
      ring)

lemma pfSwap_mk (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) {p₁ q₁ : ℕ} (σ₁ : Simplex N p₁) (τ₁ : Simplex r q₁) (a : ℕ)
    (z : HLoc M d₀ (famHomog (simplexHomog σ₁) s hs τ₁)) (w : M.carrier)
    (hz : z.val = LocalizedModule.mk w (monPow (famHomog (simplexHomog σ₁) s hs τ₁).poly a)) :
    (pfSwap M s hs d₀ σ₁ τ₁ z).val =
      LocalizedModule.mk w (monPow (famHomog (famProdHomog s hs τ₁) (pfX K N) (pfX_isHom K N) σ₁).poly a) := by
  have hcast : ∀ (g₁ g₂ : HomogElem K N) (hp : g₁.poly = g₂.poly) (hd : g₁.deg = g₂.deg)
      (z : HLoc M d₀ g₁),
      z.val = LocalizedModule.mk w (monPow g₁.poly a) →
      (hlocCast hp hd z).val = LocalizedModule.mk w (monPow g₂.poly a) := by
    intro g₁ g₂ hp hd z hz
    have heq : g₁ = g₂ := by cases g₁; cases g₂; simp only at hp hd; subst hp; subst hd; rfl
    subst heq; exact hz
  exact hcast _ _ _ _ z hz

lemma pfSwap_symm_mk (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) {p₁ q₁ : ℕ} (σ₁ : Simplex N p₁) (τ₁ : Simplex r q₁) (a : ℕ)
    (z : HLoc M d₀ (famHomog (famProdHomog s hs τ₁) (pfX K N) (pfX_isHom K N) σ₁)) (w : M.carrier)
    (hz : z.val = LocalizedModule.mk w (monPow (famHomog (famProdHomog s hs τ₁) (pfX K N) (pfX_isHom K N) σ₁).poly a)) :
    ((pfSwap M s hs d₀ σ₁ τ₁).symm z).val =
      LocalizedModule.mk w (monPow (famHomog (simplexHomog σ₁) s hs τ₁).poly a) := by
  have hcast : ∀ (g₁ g₂ : HomogElem K N) (hp : g₁.poly = g₂.poly) (hd : g₁.deg = g₂.deg)
      (z : HLoc M d₀ g₂),
      z.val = LocalizedModule.mk w (monPow g₂.poly a) →
      ((hlocCast hp hd).symm z).val = LocalizedModule.mk w (monPow g₁.poly a) := by
    intro g₁ g₂ hp hd z hz
    have heq : g₁ = g₂ := by cases g₁; cases g₂; simp only at hp hd; subst hp; subst hd; rfl
    subst heq; exact hz
  exact hcast _ _ _ _ z hz

attribute [irreducible] pfSwap

lemma pf_famProd_in_irrel (I : Ideal (PolyRing K N))
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    {q' : ℕ} (τ : Simplex r q') :
    (famProdHomog s hs τ).poly ^ 1 ∈ I ⊔ Ideal.span (Set.range (pfX K N)) := by
  rw [pow_one]
  apply Submodule.mem_sup_right
  have hhom := (famProdHomog s hs τ).isHom
  have hpos : 1 ≤ (q' + 1) * k := Nat.mul_le_mul (Nat.succ_pos q') hk
  rw [(famProdHomog s hs τ).poly.as_sum]
  apply Submodule.sum_mem
  intro α hα
  have hdeg : ∑ i : Fin (N + 1), α i = (q' + 1) * k := by
    have h1 := hhom (MvPolynomial.mem_support_iff.mp hα)
    rw [Finsupp.weight_apply] at h1
    have hsum : (α.sum fun _ b => b) = ∑ i : Fin (N + 1), α i :=
      Finsupp.sum_fintype α (fun _ b => b) (fun _ => rfl)
    simpa [hsum, famProdHomog] using h1
  have hex : ∃ i : Fin (N + 1), 1 ≤ α i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin (N + 1), α i = 0 := Finset.sum_eq_zero fun i _ => by have := hall i; omega
    omega
  rcases hex with ⟨i, hi⟩
  have hmon : MvPolynomial.monomial α ((famProdHomog s hs τ).poly.coeff α) =
      MvPolynomial.monomial (α - Finsupp.single i 1) ((famProdHomog s hs τ).poly.coeff α) * pfX K N i := by
    rw [show pfX K N i = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun β => MvPolynomial.monomial β ((famProdHomog s hs τ).poly.coeff α)) ?_
    ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hti : t = i
    · subst hti; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hti, add_zero, Nat.sub_zero]
  rw [hmon]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma pf_simplexProd_in_span (I : Ideal (PolyRing K N))
    {r : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (e : ℕ) (he : ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    {p : ℕ} (σ : Simplex N p) :
    (simplexHomog σ).poly ^ e ∈ I ⊔ Ideal.span (Set.range s) := by
  change simplexProd K σ ^ e ∈ _
  have hfac : simplexProd K σ = MvPolynomial.X (σ 0) * ∏ i ∈ Finset.univ.erase (0 : Fin (p + 1)),
      MvPolynomial.X (σ i) := by
    unfold simplexProd
    exact (Finset.mul_prod_erase Finset.univ (fun i => (MvPolynomial.X (σ i) : PolyRing K N))
      (Finset.mem_univ 0)).symm
  rw [hfac, mul_pow]
  exact Ideal.mul_mem_right _ _ (he (σ 0))

abbrev pfE (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) (p q' : ℕ) : Type u :=
  ∀ (σ : Simplex N p) (τ : Simplex r q'), HLoc M d₀ (famHomog (simplexHomog σ) s hs τ)

def pfDH (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) (p q' : ℕ) : pfE M s hs d₀ p q' →ₗ[K] pfE M s hs d₀ (p + 1) q' where
  toFun c σ τ :=
    (pfSwap M s hs d₀ σ τ).symm
      (famCechDiff M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p
        (fun σ' => pfSwap M s hs d₀ σ' τ (c σ' τ)) σ)
  map_add' c₁ c₂ := funext fun σ => funext fun τ => by
    have hfun : (fun σ' => pfSwap M s hs d₀ σ' τ ((c₁ + c₂) σ' τ)) =
        (fun σ' => pfSwap M s hs d₀ σ' τ (c₁ σ' τ)) +
        (fun σ' => pfSwap M s hs d₀ σ' τ (c₂ σ' τ)) :=
      funext fun σ' => by simp only [Pi.add_apply, map_add]
    rw [hfun, map_add, Pi.add_apply, map_add]; rfl
  map_smul' a c := funext fun σ => funext fun τ => by
    have hfun : (fun σ' => pfSwap M s hs d₀ σ' τ ((a • c) σ' τ)) =
        a • (fun σ' => pfSwap M s hs d₀ σ' τ (c σ' τ)) :=
      funext fun σ' => by simp only [Pi.smul_apply, map_smul]
    rw [hfun, map_smul, Pi.smul_apply, map_smul]; rfl

def pfDV (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) (p q' : ℕ) : pfE M s hs d₀ p q' →ₗ[K] pfE M s hs d₀ p (q' + 1) where
  toFun c σ τ := famCechDiff M d₀ (simplexHomog σ) s hs q' (c σ) τ
  map_add' c₁ c₂ := funext fun σ => funext fun τ => by simp [map_add]
  map_smul' a c := funext fun σ => funext fun τ => by simp [map_smul]

def pfEpsA (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) (q' : ℕ) :
    CechCochain ((finite_pushforward_graded_module I hI hk s hs j).twist n) q' →ₗ[K]
      pfE (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) 0 q' where
  toFun c σ τ :=
    (pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
      (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI)
        (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
        (pushforwardLocEquivHLoc I hI hk s hs j n τ (c τ)) σ)
  map_add' c₁ c₂ := funext fun σ => funext fun τ => by simp [map_add]
  map_smul' a c := funext fun σ => funext fun τ => by simp [map_smul]

def pfEpsB (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) (p : ℕ) :
    CechCochain (M.twist d₀) p →ₗ[K] pfE M s hs d₀ p 0 where
  toFun c σ τ := famAug M d₀ (simplexHomog σ) s hs (locDegZeroEquivHLoc M d₀ σ (c σ)) τ
  map_add' c₁ c₂ := funext fun σ => funext fun τ => by simp [map_add]
  map_smul' a c := funext fun σ => funext fun τ => by simp [map_smul]

lemma cechDiff_apply_eq (M : GradedSModule K N) (q : ℕ) (c : CechCochain M q) (σ : Simplex N (q + 1)) :
    cechDiff M q c σ = ∑ i : Fin (q + 2), ((-1 : K) ^ (i : ℕ)) • LocDegZero.resMap M σ i (c (face σ i)) := rfl

lemma pfDH_apply (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    (c : pfE M s hs d₀ p q') (σ : Simplex N (p + 1)) (τ : Simplex r q') :
    pfDH M s hs d₀ p q' c σ τ =
      (pfSwap M s hs d₀ σ τ).symm
        (famCechDiff M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p
          (fun σ' => pfSwap M s hs d₀ σ' τ (c σ' τ)) σ) := rfl

lemma pfDV_apply (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    (c : pfE M s hs d₀ p q') (σ : Simplex N p) (τ : Simplex r (q' + 1)) :
    pfDV M s hs d₀ p q' c σ τ =
      famCechDiff M d₀ (simplexHomog σ) s hs q' (c σ) τ := rfl

lemma pfEpsA_apply (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) (q' : ℕ)
    (c : CechCochain ((finite_pushforward_graded_module I hI hk s hs j).twist n) q')
    (σ : Simplex N 0) (τ : Simplex r q') :
    pfEpsA I hI hk s hs j n q' c σ τ =
      (pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
        (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI)
          (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
          (pushforwardLocEquivHLoc I hI hk s hs j n τ (c τ)) σ) := rfl

lemma pfEpsB_apply (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p : ℕ)
    (c : CechCochain (M.twist d₀) p) (σ : Simplex N p) (τ : Simplex r 0) :
    pfEpsB M s hs d₀ p c σ τ =
      famAug M d₀ (simplexHomog σ) s hs (locDegZeroEquivHLoc M d₀ σ (c σ)) τ := rfl

lemma pfDH_comp (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ) :
    (pfDH M s hs d₀ (p + 1) q').comp (pfDH M s hs d₀ p q') = 0 := by
  apply LinearMap.ext; intro c; funext σ τ; ext
  simp only [LinearMap.comp_apply, pfDH_apply, LinearEquiv.apply_symm_apply]
  have h0 := LinearMap.ext_iff.mp (famCechDiff_comp_famCechDiff M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p)
    (fun σ'' => pfSwap M s hs d₀ σ'' τ (c σ'' τ))
  have h1 : famCechDiff M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) (p + 1)
      (famCechDiff M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p
        (fun σ'' => pfSwap M s hs d₀ σ'' τ (c σ'' τ))) σ = 0 :=
    congrFun h0 σ
  rw [h1, map_zero]; rfl

lemma pfDV_comp (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ) :
    (pfDV M s hs d₀ p (q' + 1)).comp (pfDV M s hs d₀ p q') = 0 := by
  apply LinearMap.ext; intro c; funext σ τ; ext
  have h0 := LinearMap.ext_iff.mp (famCechDiff_comp_famCechDiff M d₀ (simplexHomog σ) s hs q') (c σ)
  exact congrArg GenLocDeg.val (congrFun h0 τ)

set_option maxHeartbeats 500000 in
lemma pfComm (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ) :
    (pfDV M s hs d₀ (p + 1) q').comp (pfDH M s hs d₀ p q') =
      (pfDH M s hs d₀ p (q' + 1)).comp (pfDV M s hs d₀ p q') := by
  apply LinearMap.ext; intro c; funext σ τ
  simp only [LinearMap.comp_apply, pfDH_apply, pfDV_apply, famCechDiff_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm ((-1 : K) ^ (l : ℕ))]
  congr 1; ext
  rcases (c (face σ i) (face τ l)).prop with ⟨a, u, _, hu⟩
  have hL1 := pfSwap_mk M s hs d₀ (face σ i) (face τ l) a _ u hu
  have hL2 := famRes_mk M d₀ (famProdHomog s hs (face τ l)) (pfX K N) (pfX_isHom K N) σ i _ a u hL1
  have hL3 := pfSwap_symm_mk M s hs d₀ σ (face τ l) a _ _ hL2
  have hL4 := famRes_mk M d₀ (simplexHomog σ) s hs τ l _ a _ hL3
  have hR1 := famRes_mk M d₀ (simplexHomog (face σ i)) s hs τ l _ a u hu
  have hR2 := pfSwap_mk M s hs d₀ (face σ i) τ a _ _ hR1
  have hR3 := famRes_mk M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i _ a _ hR2
  have hR4 := pfSwap_symm_mk M s hs d₀ σ τ a _ _ hR3
  rw [hL4, hR4, ← mul_smul, ← mul_smul, mul_comm]

lemma pfEpsB_comm_term (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) {p : ℕ}
    (σ : Simplex N (p + 1)) (τ : Simplex r 0) (i : Fin (p + 2))
    (x : LocDegZero (M.twist d₀) (face σ i)) :
    (pfSwap M s hs d₀ σ τ).symm
        (famRes M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i
          (pfSwap M s hs d₀ (face σ i) τ
            (famAug M d₀ (simplexHomog (face σ i)) s hs (locDegZeroEquivHLoc M d₀ (face σ i) x) τ))) =
      famAug M d₀ (simplexHomog σ) s hs
        (locDegZeroEquivHLoc M d₀ σ (LocDegZero.resMap (M.twist d₀) σ i x)) τ := by
  ext
  rcases x.prop with ⟨a, u, _, hu⟩
  let u' : M.carrier := u
  have hL1 := famAug_mk M d₀ (simplexHomog (face σ i)) s hs (locDegZeroEquivHLoc M d₀ (face σ i) x) τ a u' hu
  have hL2 := pfSwap_mk M s hs d₀ (face σ i) τ a _ _ hL1
  have hL3 := famRes_mk M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i _ a _ hL2
  have hL4 := pfSwap_symm_mk M s hs d₀ σ τ a _ _ hL3
  have hR0 : (locDegZeroEquivHLoc M d₀ σ (LocDegZero.resMap (M.twist d₀) σ i x)).val =
      LocalizedModule.mk (((pfX K N (σ i)) ^ a) • u') (monPow (simplexHomog σ).poly a) := by
    change LocDegZero.resLoc (M.twist d₀) σ i x.val = _
    rw [hu, LocDegZero.resLoc_mk]; rfl
  have hR1 := famAug_mk M d₀ (simplexHomog σ) s hs _ τ a _ hR0
  rw [hL4, hR1]
  exact congrArg (fun z => LocalizedModule.mk z (monPow (famHomog (simplexHomog σ) s hs τ).poly a))
    (smul_comm (pfX K N (σ i) ^ a) (s (τ 0) ^ a) u')

lemma pfDH_comp_eq (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    {C : Type*} [AddCommMonoid C] [Module K C]
    (L : C →ₗ[K] pfE M s hs d₀ p q')
    (c : C) (σ : Simplex N (p + 1)) (τ : Simplex r q') :
    ((pfDH M s hs d₀ p q').comp L) c σ τ =
      ∑ i : Fin (p + 2), ((-1 : K) ^ (i : ℕ)) •
        (pfSwap M s hs d₀ σ τ).symm
          (famRes M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i
            (pfSwap M s hs d₀ (face σ i) τ (L c (face σ i) τ))) := by
  rw [LinearMap.comp_apply, pfDH_apply, famCechDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

lemma pfDV_comp_eq (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    {C : Type*} [AddCommMonoid C] [Module K C]
    (L : C →ₗ[K] pfE M s hs d₀ p q')
    (c : C) (σ : Simplex N p) (τ : Simplex r (q' + 1)) :
    ((pfDV M s hs d₀ p q').comp L) c σ τ =
      ∑ l : Fin (q' + 2), ((-1 : K) ^ (l : ℕ)) •
        famRes M d₀ (simplexHomog σ) s hs τ l (L c σ (face τ l)) := by
  rw [LinearMap.comp_apply, pfDV_apply, famCechDiff_apply]

lemma HLoc.val_sum {M : GradedSModule K N} {d₀ : ℤ} {g : HomogElem K N}
    {ι : Type*} (t : Finset ι) (f : ι → HLoc M d₀ g) :
    (∑ i ∈ t, f i).val = ∑ i ∈ t, (f i).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma pfDH_comp_val_eq (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    {C : Type*} [AddCommMonoid C] [Module K C]
    (F : C →ₗ[K] pfE M s hs d₀ p q')
    (c : C) (σ : Simplex N (p + 1)) (τ : Simplex r q') :
    ((pfDH M s hs d₀ p q').comp F c σ τ).val =
      ∑ i : Fin (p + 2), (MvPolynomial.C ((-1 : K) ^ (i : ℕ)) : PolyRing K N) •
        ((pfSwap M s hs d₀ σ τ).symm
          (famRes M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i
            (pfSwap M s hs d₀ (face σ i) τ (F c (face σ i) τ)))).val := by
  rw [pfDH_comp_eq, HLoc.val_sum]
  exact Finset.sum_congr rfl fun i _ => HLoc.val_smul _ _

lemma pfDV_comp_val_eq (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p q' : ℕ)
    {C : Type*} [AddCommMonoid C] [Module K C]
    (F : C →ₗ[K] pfE M s hs d₀ p q')
    (c : C) (σ : Simplex N p) (τ : Simplex r (q' + 1)) :
    ((pfDV M s hs d₀ p q').comp F c σ τ).val =
      ∑ l : Fin (q' + 2), (MvPolynomial.C ((-1 : K) ^ (l : ℕ)) : PolyRing K N) •
        (famRes M d₀ (simplexHomog σ) s hs τ l (F c σ (face τ l))).val := by
  rw [pfDV_comp_eq, HLoc.val_sum]
  exact Finset.sum_congr rfl fun l _ => HLoc.val_smul _ _

lemma pfEpsB_cechDiff_val_eq (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p : ℕ)
    (c : CechCochain (M.twist d₀) p) (σ : Simplex N (p + 1)) (τ : Simplex r 0) :
    ((pfEpsB M s hs d₀ (p + 1)).comp (cechDiff (M.twist d₀) p) c σ τ).val =
      ∑ i : Fin (p + 2), (MvPolynomial.C ((-1 : K) ^ (i : ℕ)) : PolyRing K N) •
        (famAug M d₀ (simplexHomog σ) s hs
          (locDegZeroEquivHLoc M d₀ σ (LocDegZero.resMap (M.twist d₀) σ i (c (face σ i)))) τ).val := by
  rw [LinearMap.comp_apply, pfEpsB_apply, cechDiff_apply_eq]
  have hsum : ∀ (t : Finset (Fin (p + 2))) (f : Fin (p + 2) → LocDegZero (M.twist d₀) σ),
      (famAug M d₀ (simplexHomog σ) s hs
        (locDegZeroEquivHLoc M d₀ σ (∑ i ∈ t, ((-1 : K) ^ (i : ℕ)) • f i)) τ).val =
        ∑ i ∈ t, (MvPolynomial.C ((-1 : K) ^ (i : ℕ)) : PolyRing K N) •
          (famAug M d₀ (simplexHomog σ) s hs (locDegZeroEquivHLoc M d₀ σ (f i)) τ).val := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp [map_zero]
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_add, Pi.add_apply, HLoc.val_add,
        map_smul, map_smul, Pi.smul_apply, HLoc.val_smul, ih]
  exact hsum Finset.univ (fun i => LocDegZero.resMap (M.twist d₀) σ i (c (face σ i)))

lemma pfEpsB_comm_term_val (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) {p : ℕ}
    (σ : Simplex N (p + 1)) (τ : Simplex r 0) (i : Fin (p + 2))
    (c : CechCochain (M.twist d₀) p) :
    ((pfSwap M s hs d₀ σ τ).symm
        (famRes M d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) σ i
          (pfSwap M s hs d₀ (face σ i) τ (pfEpsB M s hs d₀ p c (face σ i) τ)))).val =
      (famAug M d₀ (simplexHomog σ) s hs
        (locDegZeroEquivHLoc M d₀ σ (LocDegZero.resMap (M.twist d₀) σ i (c (face σ i)))) τ).val := by
  rw [pfEpsB_apply]
  exact congrArg GenLocDeg.val (pfEpsB_comm_term M s hs d₀ σ τ i (c (face σ i)))

lemma pfEpsB_comm (M : GradedSModule K N) {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k) (d₀ : ℤ) (p : ℕ) :
    (pfDH M s hs d₀ p 0).comp (pfEpsB M s hs d₀ p) =
      (pfEpsB M s hs d₀ (p + 1)).comp (cechDiff (M.twist d₀) p) := by
  apply LinearMap.ext; intro c; funext σ τ; ext
  rw [pfDH_comp_val_eq M s hs d₀ p 0 (pfEpsB M s hs d₀ p) c σ τ,
      pfEpsB_cechDiff_val_eq M s hs d₀ p c σ τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pfEpsB_comm_term_val M s hs d₀ σ τ i c]

lemma pfEpsA_comm_term (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) {q' : ℕ}
    (σ : Simplex N 0) (τ : Simplex r (q' + 1)) (l : Fin (q' + 2))
    (x : LocDegZero ((finite_pushforward_graded_module I hI hk s hs j).twist n) (face τ l)) :
    let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
    let d₀ : ℤ := n * (k : ℤ) + (j : ℤ)
    famRes MQ d₀ (simplexHomog σ) s hs τ l
        ((pfSwap MQ s hs d₀ σ (face τ l)).symm
          (famAug MQ d₀ (famProdHomog s hs (face τ l)) (pfX K N) (pfX_isHom K N)
            (pushforwardLocEquivHLoc I hI hk s hs j n (face τ l) x) σ)) =
      (pfSwap MQ s hs d₀ σ τ).symm
        (famAug MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
          (pushforwardLocEquivHLoc I hI hk s hs j n τ
            (LocDegZero.resMap ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ l x)) σ) := by
  intro MQ d₀
  let Mj := finite_pushforward_graded_module I hI hk s hs j
  ext
  rcases x.prop with ⟨a, m, _, hm⟩
  let m' : Mj.carrier := m
  let u : MQ.carrier := m'.1
  have hact_l : (((MvPolynomial.X (τ l) ^ a : PolyRing K r) • m').1 : MQ.carrier) = (s (τ l) ^ a) • u := by
    change pushforwardAlgHom I s (MvPolynomial.X (τ l) ^ a) * m'.1 = (s (τ l) ^ a) • u
    rw [map_pow, pushforwardAlgHom_X, ← map_pow]
    rcases Ideal.Quotient.mk_surjective m'.1 with ⟨p, hp⟩
    change Ideal.Quotient.mk I (s (τ l) ^ a) * m'.1 = (s (τ l) ^ a) • (m'.1 : MQ.carrier)
    rw [← hp]; rfl
  have hL1 := pushforwardLocEquivHLoc_mk I hI hk s hs j n (face τ l) x a m' hm
  have hL2 := famAug_mk MQ d₀ (famProdHomog s hs (face τ l)) (pfX K N) (pfX_isHom K N) _ σ a u hL1
  have hL3 := pfSwap_symm_mk MQ s hs d₀ σ (face τ l) a _ _ hL2
  have hL4 := famRes_mk MQ d₀ (simplexHomog σ) s hs τ l _ a _ hL3
  have hR0 : (LocDegZero.resMap (Mj.twist n) τ l x).val =
      LocalizedModule.mk (((MvPolynomial.X (τ l) : PolyRing K r) ^ a) • m') (simplexPow K τ a) := by
    change LocDegZero.resLoc (Mj.twist n) τ l x.val = _
    rw [hm, LocDegZero.resLoc_mk]; rfl
  have hR1 := pushforwardLocEquivHLoc_mk I hI hk s hs j n τ _ a _ hR0
  have hR2 := famAug_mk MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) _ σ a _ hR1
  have hR3 := pfSwap_symm_mk MQ s hs d₀ σ τ a _ _ hR2
  rw [hL4, hR3, hact_l]
  exact congrArg (fun z => LocalizedModule.mk z (monPow (famHomog (simplexHomog σ) s hs τ).poly a))
    (smul_comm (s (τ l) ^ a) (pfX K N (σ 0) ^ a) u)

lemma pfEpsA_cechDiff_val_eq (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) (q' : ℕ)
    (c : CechCochain ((finite_pushforward_graded_module I hI hk s hs j).twist n) q')
    (σ : Simplex N 0) (τ : Simplex r (q' + 1)) :
    ((pfEpsA I hI hk s hs j n (q' + 1)).comp
        (cechDiff ((finite_pushforward_graded_module I hI hk s hs j).twist n) q') c σ τ).val =
      ∑ l : Fin (q' + 2), (MvPolynomial.C ((-1 : K) ^ (l : ℕ)) : PolyRing K N) •
        ((pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
          (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
            (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
            (pushforwardLocEquivHLoc I hI hk s hs j n τ
              (LocDegZero.resMap ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ l (c (face τ l)))) σ)).val := by
  rw [LinearMap.comp_apply, pfEpsA_apply, cechDiff_apply_eq]
  have hsum : ∀ (t : Finset (Fin (q' + 2)))
      (f : Fin (q' + 2) → LocDegZero ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ),
      ((pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
        (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
          (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
          (pushforwardLocEquivHLoc I hI hk s hs j n τ (∑ l ∈ t, ((-1 : K) ^ (l : ℕ)) • f l)) σ)).val =
        ∑ l ∈ t, (MvPolynomial.C ((-1 : K) ^ (l : ℕ)) : PolyRing K N) •
          ((pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
            (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
              (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
              (pushforwardLocEquivHLoc I hI hk s hs j n τ (f l)) σ)).val := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp [map_zero]
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_add, Pi.add_apply, map_add, HLoc.val_add,
        map_smul, map_smul, Pi.smul_apply, map_smul, HLoc.val_smul, ih]
  exact hsum Finset.univ
    (fun l => LocDegZero.resMap ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ l (c (face τ l)))

lemma pfEpsA_comm_term_val (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) {q' : ℕ}
    (σ : Simplex N 0) (τ : Simplex r (q' + 1)) (l : Fin (q' + 2))
    (c : CechCochain ((finite_pushforward_graded_module I hI hk s hs j).twist n) q') :
    (famRes (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
        (simplexHomog σ) s hs τ l (pfEpsA I hI hk s hs j n q' c σ (face τ l))).val =
      ((pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) σ τ).symm
        (famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
          (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
          (pushforwardLocEquivHLoc I hI hk s hs j n τ
            (LocDegZero.resMap ((finite_pushforward_graded_module I hI hk s hs j).twist n) τ l (c (face τ l)))) σ)).val := by
  rw [pfEpsA_apply]
  have ht := pfEpsA_comm_term I hI hk s hs j n σ τ l (c (face τ l))
  dsimp only at ht
  exact congrArg GenLocDeg.val ht

lemma pfEpsA_comm (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) (q' : ℕ) :
    (pfDV (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) 0 q').comp
        (pfEpsA I hI hk s hs j n q') =
      (pfEpsA I hI hk s hs j n (q' + 1)).comp
        (cechDiff ((finite_pushforward_graded_module I hI hk s hs j).twist n) q') := by
  apply LinearMap.ext; intro c; funext σ τ; ext
  rw [pfDV_comp_val_eq (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs
        (n * (k : ℤ) + (j : ℤ)) 0 q' (pfEpsA I hI hk s hs j n q') c σ τ,
      pfEpsA_cechDiff_val_eq I hI hk s hs j n q' c σ τ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pfEpsA_comm_term_val I hI hk s hs j n σ τ l c]

set_option maxHeartbeats 400000 in
lemma pfRowExact0 (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (j : Fin k) (n : ℤ) (q' : ℕ) :
    LinearMap.range (pfEpsA I hI hk s hs j n q') =
      LinearMap.ker (pfDH (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs (n * (k : ℤ) + (j : ℤ)) 0 q') := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    funext σ τ
    rw [pfDH_apply]
    have hfn : (fun σ' => pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs
        (n * (k : ℤ) + (j : ℤ)) σ' τ (pfEpsA I hI hk s hs j n q' a σ' τ)) =
        famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
          (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N)
          (pushforwardLocEquivHLoc I hI hk s hs j n τ (a τ)) :=
      funext fun σ' => by rw [pfEpsA_apply, LinearEquiv.apply_symm_apply]
    rw [hfn, famCechDiff_famAug_apply, map_zero]; rfl
  · intro hc
    have hlift : ∀ τ : Simplex r q',
        ∃ y : HLoc (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ),
          famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) (n * (k : ℤ) + (j : ℤ))
            (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) y =
            fun σ => pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs
              (n * (k : ℤ) + (j : ℤ)) σ τ (c σ τ) := by
      intro τ
      have hex := graded_affine_cech_exact_0 I hI (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ)
        (Nat.mul_le_mul (Nat.succ_pos q') hk) (pfX K N) (pfX_isHom K N) (pf_famProd_in_irrel I hk s hs τ)
      have hmem : (fun σ => pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs
            (n * (k : ℤ) + (j : ℤ)) σ τ (c σ τ)) ∈
          LinearMap.ker (famCechDiff (gradedQuotient (GradedSModule.polyModule K N) I hI)
            (n * (k : ℤ) + (j : ℤ)) (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) 0) := by
        rw [LinearMap.mem_ker]
        funext σ
        have h0 := congrFun (congrFun (LinearMap.mem_ker.mp hc) σ) τ
        rw [pfDH_apply] at h0
        exact (pfSwap (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs
          (n * (k : ℤ) + (j : ℤ)) σ τ).symm.injective (by rw [h0, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero])
      exact LinearMap.mem_range.mp (hex ▸ hmem)
    choose y hy using hlift
    refine ⟨fun τ => (pushforwardLocEquivHLoc I hI hk s hs j n τ).symm (y τ), ?_⟩
    funext σ τ
    rw [pfEpsA_apply, LinearEquiv.apply_symm_apply, congrFun (hy τ) σ, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 600000 in
lemma pfRowExact (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (d₀ : ℤ) (p q' : ℕ) :
    LinearMap.range (pfDH (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p q') =
      LinearMap.ker (pfDH (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ (p + 1) q') := by
  let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    funext σ τ
    rw [pfDH_apply]
    simp only [pfDH_apply, LinearEquiv.apply_symm_apply]
    have h0 := LinearMap.ext_iff.mp
      (famCechDiff_comp_famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p)
      (fun σ'' => pfSwap MQ s hs d₀ σ'' τ (b σ'' τ))
    have h1 : famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) (p + 1)
        (famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p
          (fun σ'' => pfSwap MQ s hs d₀ σ'' τ (b σ'' τ))) σ = 0 :=
      congrFun h0 σ
    rw [h1, map_zero]; rfl
  · intro hc
    have hlift : ∀ τ : Simplex r q', ∃ b : FamCochain MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p,
        famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p b =
          fun σ => pfSwap MQ s hs d₀ σ τ (c σ τ) := by
      intro τ
      have hex : LinearMap.range (famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) p) =
          LinearMap.ker (famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) (p + 1)) :=
        graded_affine_cech_exact_pos I hI d₀ (famProdHomog s hs τ)
          (Nat.mul_le_mul (Nat.succ_pos q') hk) (pfX K N) (pfX_isHom K N) (pf_famProd_in_irrel I hk s hs τ) p
      have hmem : (fun σ => pfSwap MQ s hs d₀ σ τ (c σ τ)) ∈
          LinearMap.ker (famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) (p + 1)) := by
        rw [LinearMap.mem_ker]
        funext σ
        have h0 : (pfSwap MQ s hs d₀ σ τ).symm
            (famCechDiff MQ d₀ (famProdHomog s hs τ) (pfX K N) (pfX_isHom K N) (p + 1)
              (fun σ' => pfSwap MQ s hs d₀ σ' τ (c σ' τ)) σ) = 0 :=
          congrFun (congrFun (LinearMap.mem_ker.mp hc) σ) τ
        exact (pfSwap MQ s hs d₀ σ τ).symm.injective (by rw [h0, Pi.zero_apply, map_zero])
      rw [← hex] at hmem
      exact LinearMap.mem_range.mp hmem
    choose b hb using hlift
    refine ⟨fun σ τ => (pfSwap MQ s hs d₀ σ τ).symm (b τ σ), ?_⟩
    funext σ τ
    rw [pfDH_apply]
    have hfn : (fun σ' => pfSwap MQ s hs d₀ σ' τ ((pfSwap MQ s hs d₀ σ' τ).symm (b τ σ'))) = b τ :=
      funext fun σ' => (pfSwap MQ s hs d₀ σ' τ).apply_symm_apply (b τ σ')
    rw [hfn, congrFun (hb τ) σ, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 400000 in
lemma pfColExact0 (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (e : ℕ) (he : ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    (d₀ : ℤ) (p : ℕ) :
    LinearMap.range (pfEpsB (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p) =
      LinearMap.ker (pfDV (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p 0) := by
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    funext σ τ
    rw [pfDV_apply]
    have hfn : pfEpsB (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p b σ =
        famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) d₀ (simplexHomog σ) s hs
          (locDegZeroEquivHLoc (gradedQuotient (GradedSModule.polyModule K N) I hI) d₀ σ (b σ)) := rfl
    rw [hfn, famCechDiff_famAug_apply]; rfl
  · intro hc
    have hlift : ∀ σ : Simplex N p,
        ∃ x : HLoc (gradedQuotient (GradedSModule.polyModule K N) I hI) d₀ (simplexHomog σ),
          famAug (gradedQuotient (GradedSModule.polyModule K N) I hI) d₀ (simplexHomog σ) s hs x = c σ := by
      intro σ
      have hex := graded_affine_cech_exact_0 I hI d₀ (simplexHomog σ) (Nat.succ_pos p) s hs
        (pf_simplexProd_in_span I s e he σ)
      have hmem : c σ ∈ LinearMap.ker (famCechDiff (gradedQuotient (GradedSModule.polyModule K N) I hI)
          d₀ (simplexHomog σ) s hs 0) :=
        funext fun τ => congrFun (congrFun (LinearMap.mem_ker.mp hc) σ) τ
      exact LinearMap.mem_range.mp (hex ▸ hmem)
    choose x hx using hlift
    refine ⟨fun σ => (locDegZeroEquivHLoc (gradedQuotient (GradedSModule.polyModule K N) I hI) d₀ σ).symm (x σ), ?_⟩
    funext σ τ
    rw [pfEpsB_apply, LinearEquiv.apply_symm_apply]
    exact congrFun (hx σ) τ

set_option maxHeartbeats 600000 in
lemma pfColExact (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (e : ℕ) (he : ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    (d₀ : ℤ) (p q' : ℕ) :
    LinearMap.range (pfDV (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p q') =
      LinearMap.ker (pfDV (gradedQuotient (GradedSModule.polyModule K N) I hI) s hs d₀ p (q' + 1)) := by
  let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    funext σ τ
    have h0 := LinearMap.ext_iff.mp (famCechDiff_comp_famCechDiff MQ d₀ (simplexHomog σ) s hs q') (b σ)
    exact congrFun h0 τ
  · intro hc
    have hlift : ∀ σ : Simplex N p, ∃ b : FamCochain MQ d₀ (simplexHomog σ) s hs q',
        famCechDiff MQ d₀ (simplexHomog σ) s hs q' b = c σ := by
      intro σ
      have hex : LinearMap.range (famCechDiff MQ d₀ (simplexHomog σ) s hs q') =
          LinearMap.ker (famCechDiff MQ d₀ (simplexHomog σ) s hs (q' + 1)) :=
        graded_affine_cech_exact_pos I hI d₀ (simplexHomog σ) (Nat.succ_pos p) s hs
          (pf_simplexProd_in_span I s e he σ) q'
      have hmem : c σ ∈ LinearMap.ker (famCechDiff MQ d₀ (simplexHomog σ) s hs (q' + 1)) :=
        funext fun τ => congrFun (congrFun (LinearMap.mem_ker.mp hc) σ) τ
      rw [← hex] at hmem
      exact LinearMap.mem_range.mp hmem
    choose b hb using hlift
    refine ⟨b, ?_⟩
    funext σ τ
    exact congrFun (hb σ) τ

/-- The first-quadrant augmented double complex comparing Čech cohomology on `ℙ^N` (along `X_i`)
with Čech cohomology on `ℙ^r` (along `s_l`) for `S ⧸ I`. -/
noncomputable def pushforwardDoubleComplex (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (e : ℕ) (he : ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    (j : Fin k) (n : ℤ) : AugmentedDoubleComplex K :=
  let MQ := gradedQuotient (GradedSModule.polyModule K N) I hI
  let Mj := finite_pushforward_graded_module I hI hk s hs j
  let d₀ : ℤ := n * (k : ℤ) + (j : ℤ)
  { E := pfE MQ s hs d₀
    dh := pfDH MQ s hs d₀
    dv := pfDV MQ s hs d₀
    dh_comp := pfDH_comp MQ s hs d₀
    dv_comp := pfDV_comp MQ s hs d₀
    comm := pfComm MQ s hs d₀
    A := fun q' => CechCochain (Mj.twist n) q'
    dA := fun q' => cechDiff (Mj.twist n) q'
    dA_comp := fun q' => cechDiff_comp_cechDiff (Mj.twist n) q'
    εA := pfEpsA I hI hk s hs j n
    εA_inj := fun q' c₁ c₂ h => by
      funext τ
      apply (pushforwardLocEquivHLoc I hI hk s hs j n τ).injective
      have hinj := graded_affine_cech_inj I hI d₀ (famProdHomog s hs τ)
        (Nat.mul_le_mul (Nat.succ_pos q') hk) (pfX K N) (pfX_isHom K N) (pf_famProd_in_irrel I hk s hs τ)
      apply hinj
      funext σ
      exact (pfSwap MQ s hs d₀ σ τ).symm.injective (congrFun (congrFun h σ) τ)
    εA_comm := pfEpsA_comm I hI hk s hs j n
    row_exact_0 := pfRowExact0 I hI hk s hs j n
    row_exact := pfRowExact I hI hk s hs d₀
    B := fun p => CechCochain (MQ.twist d₀) p
    dB := fun p => cechDiff (MQ.twist d₀) p
    dB_comp := fun p => cechDiff_comp_cechDiff (MQ.twist d₀) p
    εB := pfEpsB MQ s hs d₀
    εB_inj := fun p c₁ c₂ h => by
      funext σ
      apply (locDegZeroEquivHLoc MQ d₀ σ).injective
      have hinj := graded_affine_cech_inj I hI d₀ (simplexHomog σ) (Nat.succ_pos p) s hs
        (pf_simplexProd_in_span I s e he σ)
      exact hinj (funext fun τ => congrFun (congrFun h σ) τ)
    εB_comm := pfEpsB_comm MQ s hs d₀
    col_exact_0 := pfColExact0 I hI s hs e he d₀
    col_exact := pfColExact I hI s hs e he d₀ }

/-- **Required Theorem 3d (`finite_pushforward_cechH_equiv`):**
Given a homogeneous ideal `I ⊆ PolyRing K N`, `k ≥ 1`, and homogeneous `s_0, ..., s_r ∈ S_k`
with no common zeros on `V(I)` (`∀ i, X_i^e ∈ I + ⟨s⟩`), for every residue class `j : Fin k`,
every `n : ℤ`, and every cohomological degree `q : ℕ`, there is a `K`-linear isomorphism
`CechH q ((S ⧸ I)(n * k + j)) ≃ₗ[K] CechH q ((M j)(n))`. -/
theorem finite_pushforward_cechH_equiv (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s))
    (j : Fin k) (n : ℤ) (q : ℕ) :
    Nonempty
      (CechH q ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (n * (k : ℤ) + (j : ℤ))) ≃ₗ[K]
        CechH q ((finite_pushforward_graded_module I hI hk s hs j).twist n)) := by
  rcases hncz with ⟨e, he⟩
  let D := pushforwardDoubleComplex I hI hk s hs e he j n
  cases q with
  | zero =>
    let eB : CechH 0 ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (n * (k : ℤ) + (j : ℤ))) ≃ₗ[K]
        natCohom D.B D.dB 0 :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eA : natCohom D.A D.dA 0 ≃ₗ[K]
        CechH 0 ((finite_pushforward_graded_module I hI hk s hs j).twist n) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨(eB.trans (doubleComplex_cohom_equiv D 0).symm).trans eA⟩
  | succ q' =>
    let eB : CechH (q' + 1) ((gradedQuotient (GradedSModule.polyModule K N) I hI).twist (n * (k : ℤ) + (j : ℤ))) ≃ₗ[K]
        natCohom D.B D.dB (q' + 1) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eA : natCohom D.A D.dA (q' + 1) ≃ₗ[K]
        CechH (q' + 1) ((finite_pushforward_graded_module I hI hk s hs j).twist n) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨(eB.trans (doubleComplex_cohom_equiv D (q' + 1)).symm).trans eA⟩

/-- **Required Theorem 3e (`finite_pushforward_cohom_equiv`, matching `NakaiMoishezonSystem.finite_morphism_of_bpf`):**
Given a homogeneous ideal `I ⊆ PolyRing K N`, `k ≥ 1`, and a basepoint-free linear system
`s_0, ..., s_r ∈ S_k` with no common zeros on `V(I)`, the finitely generated `ℤ`-graded
`PolyRing K r`-modules `M j := finite_pushforward_graded_module I hI hk s hs j` (`j : Fin k`)
compute `cohom ((projSubschemeVariety I hI d).complex (n * k + j)) q` for all `q : Fin (N + 1)`
and all `n : ℤ`! -/
theorem finite_pushforward_cohom_equiv (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (d : ℕ)
    {r k : ℕ} (hk : 1 ≤ k) (s : Fin (r + 1) → PolyRing K N)
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (N + 1),
      (MvPolynomial.X i : PolyRing K N) ^ e ∈ I ⊔ Ideal.span (Set.range s)) :
    let V := projSubschemeVariety I hI d
    let M : Fin k → GradedSModule K r := finite_pushforward_graded_module I hI hk s hs
    (∀ j : Fin k, Module.Finite (PolyRing K r) (M j).carrier) ∧
    ∀ (j : Fin k) (n : ℤ) (q : Fin (N + 1)), 1 ≤ (q : ℕ) →
      Nonempty (cohom (V.complex (n * (k : ℤ) + (j : ℤ))) q ≃ CechH (q : ℕ) ((M j).twist n)) := by
  intro V M
  refine ⟨fun j => finite_pushforward_graded_module_finite I hI hk s hs hncz j,
    fun j n q _ => ?_⟩
  rcases finite_pushforward_cechH_equiv I hI hk s hs hncz j n q with ⟨e2⟩
  exact ⟨((projIdealComplex_cohom_equiv I hI (n * (k : ℤ) + (j : ℤ)) q).trans e2).toEquiv⟩

end FinitePushforward

end EllipticLog.ProjectiveSubvarietyCohomology
