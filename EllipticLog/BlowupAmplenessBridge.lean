import EllipticLog.CechSerreVanishing
import EllipticLog.CechSurjectivityBridge
import EllipticLog.NefAmpleCore
import EllipticLog.GradedBlowupCohomology

/-!
# Cohomological Nakai–Moishezon Induction & Blow-up Ampleness Bridge

This file formalizes the cohomological Nakai–Moishezon induction step (Kleiman 1966 /
Lazarsfeld Theorem 1.2.23) on finite-dimensional bounded Čech cohomology complexes,
strictly on top of Mathlib and:
- `EllipticLog.CechSerreVanishing`
- `EllipticLog.CechSurjectivityBridge`
- `EllipticLog.NefAmpleCore`
- `EllipticLog.GradedBlowupCohomology`

## Main results
1. **Hyperplane section exact sequence stabilization (`cohom_stabilizes_of_divisor_vanishing`):**
   Given finite-dimensional `K`-vector spaces `H n` (`n : ℕ`) and linear maps
   `φ n : H n →ₗ[K] H (n + 1)` which are surjective for all `n ≥ n₀` (as arises from
   `H^q(Y, n D|_Y) = 0` in the long exact sequence `H^q(X', (n-1)D) → H^q(X', n D) → H^q(Y, n D)`),
   `Module.finrank K (H n)` is nonincreasing for `n ≥ n₀`, hence eventually constant, and `φ n`
   is bijective for all `n ≥ n₁`. We also prove the exact-sequence specialization
   `cohom_stabilizes_of_exact_divisor_vanishing` and the simultaneous multi-degree version
   `cohom_stabilizes_all_degrees`.
2. **Global section surjectivity onto `Y` (`h0_surjects_divisor_of_h1_injective`):**
   In an exact sequence `H^0(X', n D) --r--> H^0(Y, n D) --δ--> H^1(X', (n-1)D) --φ--> H^1(X', n D)`,
   whenever `φ` is injective, the restriction map `r` is surjective. Combining with (1) gives
   `h0_eventually_surjects_divisor_of_h1_surjective`, plus the full long exact sequence
   machinery (`cohomMapF`, `cohomMapG`, `connectingHom0`, exactness) on
   `NefAmpleCore.BoundedFDComplexSES`.
3. **Nakai–Moishezon vanishing induction (`nakai_moishezon_vanishing_induction`):**
   Full induction on dimension `d : ℕ`:
   - `eventually_h0_pos_of_eulerChar_diff_and_bounded_higher` (and
     `NefAmpleCore.eventually_h0_pos_of_eulerChar_diff_and_vanishing`): `h^0(X', m D) > 0` for
     large `m` from positive top self-intersection `Δ^d χ(0) > 0`.
   - Restricting to an effective divisor `Y` of dimension `d - 1` yields `H^q(Y, n m D) = 0`
     for `q ≥ 1` and large `n` by the induction hypothesis.
   - By (1) and (2), `H^0(X', n m D) → H^0(Y, n m D)` is surjective and `n m D` is
     base-point-free on `X'` (`basepoint_free_of_divisor_surjective`).
   - Pulling back `CechSerreVanishing.serre_vanishing` along the resulting finite morphism
     `X' → ℙ^r` across all `k` residue classes (`vanishing_all_large_of_finite_pushforward`)
     yields `H^q(X', n D) = 0` for all `q ≥ 1` and all sufficiently large `n`.
4. **Blow-up specialization (`blowup_divisor_nakai_moishezon_vanishing`):**
   Connects `NefAmpleCore.blowup_divisor_top_intersection_pos` for `D = A - E` to
   `nakai_moishezon_vanishing_induction`, `NefAmpleCore.eventually_h0_pos_of_eulerChar_diff_and_vanishing`,
   and `GradedBlowupCohomology.surjective_deg_onto_quotient_of_H1_zero`.
-/

noncomputable section

open scoped BigOperators
open Polynomial
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.NefAmpleCore
open EllipticLog.GradedBlowupCohomology
open EllipticLog.ReesBlowup

namespace EllipticLog.BlowupAmplenessBridge

universe u

/-! ### Section 1: Hyperplane Section Exact Sequence Stabilization -/

/-- If `φ : V →ₗ[K] W` is a surjective linear map between finite-dimensional `K`-vector spaces,
then `finrank K W ≤ finrank K V`. -/
lemma finrank_le_of_surjective {K : Type u} [Field K] {V W : Type u}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (φ : V →ₗ[K] W) (hsurj : Function.Surjective φ) :
    Module.finrank K W ≤ Module.finrank K V := by
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  omega

/-- If `φ : V →ₗ[K] W` is a surjective linear map between finite-dimensional `K`-vector spaces
of equal dimension, then `φ` is bijective. -/
lemma bijective_of_surjective_of_finrank_eq {K : Type u} [Field K] {V W : Type u}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (φ : V →ₗ[K] W) (hsurj : Function.Surjective φ)
    (hdim : Module.finrank K W = Module.finrank K V) :
    Function.Bijective φ := by
  refine ⟨?_, hsurj⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at hrk
  have hker0 : Module.finrank K (LinearMap.ker φ) = 0 := by omega
  have hker_bot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hker_bot

/-- Any sequence `a : ℕ → ℕ` that is nonincreasing from `n₀` onward is eventually constant. -/
lemma nat_eventually_const_of_antitone_from (a : ℕ → ℕ) (n₀ : ℕ)
    (hstep : ∀ n ≥ n₀, a (n + 1) ≤ a n) :
    ∃ n₁ ≥ n₀, ∀ n ≥ n₁, a n = a n₁ := by
  classical
  have hstep_le : ∀ m k : ℕ, n₀ ≤ m → a (m + k) ≤ a m := by
    intro m k hm
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a (m + k + 1) ≤ a (m + k) := hstep (m + k) (by omega)
      exact le_trans h1 ih
  have hex : ∃ v : ℕ, ∃ n ≥ n₀, a n = v := ⟨a n₀, n₀, le_rfl, rfl⟩
  let vmin : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨n₁, hn₁_ge, hn₁_eq⟩
  refine ⟨n₁, hn₁_ge, fun n hn => ?_⟩
  have hle : a n ≤ a n₁ := by
    have h := hstep_le n₁ (n - n₁) hn₁_ge
    rwa [Nat.add_sub_of_le hn] at h
  have hge : a n₁ ≤ a n := by
    rw [hn₁_eq]
    by_contra hlt
    have hlt' : a n < vmin := Nat.lt_of_not_ge hlt
    exact Nat.find_min hex hlt' ⟨n, le_trans hn₁_ge hn, rfl⟩
  exact le_antisymm hle hge

/-- **Required Theorem 1 (`cohom_stabilizes_of_divisor_vanishing`):**
Given a sequence of finite-dimensional `K`-vector spaces `H n` (`n : ℕ`) and linear maps
`φ n : H n →ₗ[K] H (n + 1)` which are surjective for all `n ≥ n₀` (as comes from
`H^q(Y, n D|_Y) = 0` in the long exact sequence `H^q(X', (n-1)D) → H^q(X', n D) → H^q(Y, n D)`),
`Module.finrank K (H n)` is nonincreasing for `n ≥ n₀`, hence eventually constant, and `φ n`
is bijective for all `n ≥ n₁`. -/
theorem cohom_stabilizes_of_divisor_vanishing {K : Type u} [Field K]
    (H : ℕ → Type u)
    [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)] [∀ n, Module.Finite K (H n)]
    (φ : ∀ n : ℕ, H n →ₗ[K] H (n + 1))
    (n₀ : ℕ) (hsurj : ∀ n ≥ n₀, Function.Surjective (φ n)) :
    (∀ n ≥ n₀, Module.finrank K (H (n + 1)) ≤ Module.finrank K (H n)) ∧
      ∃ n₁ ≥ n₀, ∀ n ≥ n₁,
        Module.finrank K (H n) = Module.finrank K (H n₁) ∧ Function.Bijective (φ n) := by
  have hanti : ∀ n ≥ n₀, Module.finrank K (H (n + 1)) ≤ Module.finrank K (H n) :=
    fun n hn => finrank_le_of_surjective (φ n) (hsurj n hn)
  refine ⟨hanti, ?_⟩
  rcases nat_eventually_const_of_antitone_from (fun n => Module.finrank K (H n)) n₀ hanti with
    ⟨n₁, hn₁, hconst⟩
  refine ⟨n₁, hn₁, fun n hn => ⟨hconst n hn, ?_⟩⟩
  have hdim_eq : Module.finrank K (H (n + 1)) = Module.finrank K (H n) := by
    rw [hconst (n + 1) (by omega), hconst n hn]
  exact bijective_of_surjective_of_finrank_eq (φ n) (hsurj n (le_trans hn₁ hn)) hdim_eq

/-- Exact-sequence specialization of `cohom_stabilizes_of_divisor_vanishing`:
if `H n --φ n--> H (n + 1) --ψ n--> HY (n + 1)` is exact at `H (n + 1)` and `HY (n + 1)` is
subsingleton (i.e. `H^q(Y, (n+1) D|_Y) = 0`) for all `n ≥ n₀`, then `φ n` is surjective for all
`n ≥ n₀`, so `finrank K (H n)` stabilizes and `φ n` is bijective for all `n ≥ n₁`. -/
theorem cohom_stabilizes_of_exact_divisor_vanishing {K : Type u} [Field K]
    (H HY : ℕ → Type u)
    [∀ n, AddCommGroup (H n)] [∀ n, Module K (H n)] [∀ n, Module.Finite K (H n)]
    [∀ n, AddCommGroup (HY n)] [∀ n, Module K (HY n)]
    (φ : ∀ n : ℕ, H n →ₗ[K] H (n + 1))
    (ψ : ∀ n : ℕ, H (n + 1) →ₗ[K] HY (n + 1))
    (hexact : ∀ n, LinearMap.range (φ n) = LinearMap.ker (ψ n))
    (n₀ : ℕ) (hvanish : ∀ n ≥ n₀, Subsingleton (HY (n + 1))) :
    (∀ n ≥ n₀, Module.finrank K (H (n + 1)) ≤ Module.finrank K (H n)) ∧
      ∃ n₁ ≥ n₀, ∀ n ≥ n₁,
        Module.finrank K (H n) = Module.finrank K (H n₁) ∧ Function.Bijective (φ n) := by
  have hsurj : ∀ n ≥ n₀, Function.Surjective (φ n) := by
    intro n hn y
    have : Subsingleton (HY (n + 1)) := hvanish n hn
    have hy : y ∈ LinearMap.ker (ψ n) := Subsingleton.elim (ψ n y) 0
    rw [← hexact n] at hy
    exact hy
  exact cohom_stabilizes_of_divisor_vanishing H φ n₀ hsurj

/-- Simultaneous stabilization across all positive cohomological degrees `1 ≤ q ≤ N`. -/
theorem cohom_stabilizes_all_degrees {K : Type u} [Field K] {N : ℕ}
    (H : Fin (N + 1) → ℕ → Type u)
    [∀ q n, AddCommGroup (H q n)] [∀ q n, Module K (H q n)] [∀ q n, Module.Finite K (H q n)]
    (φ : ∀ (q : Fin (N + 1)) (n : ℕ), H q n →ₗ[K] H q (n + 1))
    (n₀ : ℕ)
    (hsurj : ∀ q : Fin (N + 1), 1 ≤ (q : ℕ) → ∀ n ≥ n₀, Function.Surjective (φ q n)) :
    ∃ n₁ ≥ n₀, ∀ q : Fin (N + 1), 1 ≤ (q : ℕ) → ∀ n ≥ n₁,
      Module.finrank K (H q n) = Module.finrank K (H q n₁) ∧ Function.Bijective (φ q n) := by
  classical
  have hper : ∀ q : Fin (N + 1),
      ∃ nq ≥ n₀, 1 ≤ (q : ℕ) → ∀ n ≥ nq,
        Module.finrank K (H q n) = Module.finrank K (H q nq) ∧ Function.Bijective (φ q n) := by
    intro q
    by_cases hq : 1 ≤ (q : ℕ)
    · rcases (cohom_stabilizes_of_divisor_vanishing (H q) (φ q) n₀ (hsurj q hq)).2 with
        ⟨nq, hnq_ge, hnq⟩
      exact ⟨nq, hnq_ge, fun _ => hnq⟩
    · exact ⟨n₀, le_rfl, fun h => absurd h hq⟩
  choose nq hnq_ge hnq using hper
  let n₁ : ℕ := max n₀ (Finset.univ.sup nq)
  refine ⟨n₁, le_max_left _ _, fun q hq n hn => ?_⟩
  have hq_le : nq q ≤ n₁ := le_trans (Finset.le_sup (Finset.mem_univ q)) (le_max_right _ _)
  have h1 := hnq q hq n (le_trans hq_le hn)
  have h2 := hnq q hq n₁ hq_le
  exact ⟨h1.1.trans h2.1.symm, h1.2⟩

/-! ### Section 2: Global Section Surjectivity onto `Y` & Long Exact Sequence on `BoundedFDComplex` -/

/-- **Required Theorem 2 (`h0_surjects_divisor_of_h1_injective`):**
In the exact sequence
`H^0(X', n D) --r--> H^0(Y, n D) --δ--> H^1(X', (n-1)D) --φ--> H^1(X', n D)`,
whenever `φ` is injective, the restriction map `r : H^0(X', n D) →ₗ[K] H^0(Y, n D)` is
surjective. -/
theorem h0_surjects_divisor_of_h1_injective {K : Type u} [Field K]
    {H0X H0Y H1Prev H1Curr : Type u}
    [AddCommGroup H0X] [Module K H0X]
    [AddCommGroup H0Y] [Module K H0Y]
    [AddCommGroup H1Prev] [Module K H1Prev]
    [AddCommGroup H1Curr] [Module K H1Curr]
    (r : H0X →ₗ[K] H0Y)
    (δ : H0Y →ₗ[K] H1Prev)
    (φ : H1Prev →ₗ[K] H1Curr)
    (hexact_H0Y : LinearMap.range r = LinearMap.ker δ)
    (hexact_H1Prev : LinearMap.range δ = LinearMap.ker φ)
    (hφ_inj : Function.Injective φ) :
    Function.Surjective r := by
  intro y
  have hδy_mem : δ y ∈ LinearMap.ker φ := by
    rw [← hexact_H1Prev]
    exact ⟨y, rfl⟩
  have hφδ : φ (δ y) = 0 := hδy_mem
  have hδy : δ y = 0 := hφ_inj (by rw [hφδ, map_zero])
  have hy_ker : y ∈ LinearMap.ker δ := hδy
  rw [← hexact_H0Y] at hy_ker
  exact hy_ker

/-- Combining `cohom_stabilizes_of_divisor_vanishing` and `h0_surjects_divisor_of_h1_injective`:
if `H^1(X', n D) --φ n--> H^1(X', (n+1) D)` is surjective for all `n ≥ n₀`, then there exists
`n₁ ≥ n₀` such that for all `n ≥ n₁`, the restriction map `H^0(X', (n+1) D) → H^0(Y, (n+1) D)`
is surjective. -/
theorem h0_eventually_surjects_divisor_of_h1_surjective {K : Type u} [Field K]
    (H0X H0Y H1X : ℕ → Type u)
    [∀ n, AddCommGroup (H0X n)] [∀ n, Module K (H0X n)]
    [∀ n, AddCommGroup (H0Y n)] [∀ n, Module K (H0Y n)]
    [∀ n, AddCommGroup (H1X n)] [∀ n, Module K (H1X n)] [∀ n, Module.Finite K (H1X n)]
    (r : ∀ n : ℕ, H0X (n + 1) →ₗ[K] H0Y (n + 1))
    (δ : ∀ n : ℕ, H0Y (n + 1) →ₗ[K] H1X n)
    (φ : ∀ n : ℕ, H1X n →ₗ[K] H1X (n + 1))
    (hexact_H0Y : ∀ n, LinearMap.range (r n) = LinearMap.ker (δ n))
    (hexact_H1 : ∀ n, LinearMap.range (δ n) = LinearMap.ker (φ n))
    (n₀ : ℕ) (hsurj : ∀ n ≥ n₀, Function.Surjective (φ n)) :
    ∃ n₁ ≥ n₀, ∀ n ≥ n₁, Function.Surjective (r n) := by
  rcases (cohom_stabilizes_of_divisor_vanishing H1X φ n₀ hsurj).2 with ⟨n₁, hn₁, hstab⟩
  refine ⟨n₁, hn₁, fun n hn => ?_⟩
  exact h0_surjects_divisor_of_h1_injective (r n) (δ n) (φ n)
    (hexact_H0Y n) (hexact_H1 n) (hstab n hn).2.1

/-! #### Long exact sequence on `NefAmpleCore.BoundedFDComplexSES` -/

section BoundedComplexLES

variable {K : Type u} [Field K] {N : ℕ} {A B C : BoundedFDComplex K N}

/-- Typed quotient constructor into `cohom D i`. -/
def cohomMk {D : BoundedFDComplex K N} {i : Fin (N + 1)} (x : cocycles D i) : cohom D i :=
  Submodule.Quotient.mk x

lemma cohomMk_eq_zero {D : BoundedFDComplex K N} {i : Fin (N + 1)} (x : cocycles D i) :
    cohomMk x = 0 ↔ x.1 ∈ coboundaries D i :=
  Submodule.Quotient.mk_eq_zero ((coboundaries D i).comap (cocycles D i).subtype)

lemma cohomMk_eq_mk {D : BoundedFDComplex K N} {i : Fin (N + 1)} (x y : cocycles D i) :
    cohomMk x = cohomMk y ↔ x.1 - y.1 ∈ coboundaries D i :=
  Submodule.Quotient.eq ((coboundaries D i).comap (cocycles D i).subtype)

@[elab_as_elim]
lemma cohom_ind {D : BoundedFDComplex K N} {i : Fin (N + 1)} {p : cohom D i → Prop}
    (h : ∀ x : cocycles D i, p (cohomMk x)) (y : cohom D i) : p y :=
  Submodule.Quotient.induction_on _ y h

lemma ses_f_maps_cocycles (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1))
    {a : A.obj i} (ha : a ∈ cocycles A i) :
    ses.f i a ∈ cocycles B i := by
  refine Fin.lastCases ?_ ?_ i a ha
  · intro a _
    rw [cocycles_last]
    trivial
  · intro j a ha
    rw [cocycles_castSucc] at ha ⊢
    change B.diff j (ses.f j.castSucc a) = 0
    have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, show A.diff j a = 0 from ha, map_zero]

lemma ses_f_maps_coboundaries (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1))
    {a : A.obj i} (ha : a ∈ coboundaries A i) :
    ses.f i a ∈ coboundaries B i := by
  refine Fin.cases ?_ ?_ i a ha
  · intro a ha
    rw [coboundaries_zero] at ha ⊢
    rw [(Submodule.mem_bot K).mp ha, map_zero]
    exact Submodule.zero_mem _
  · intro j a ha
    rw [coboundaries_succ] at ha ⊢
    rcases ha with ⟨x, rfl⟩
    refine ⟨ses.f j.castSucc x, ?_⟩
    have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) x
    simpa [LinearMap.comp_apply] using hcomm

lemma ses_g_maps_cocycles (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1))
    {b : B.obj i} (hb : b ∈ cocycles B i) :
    ses.g i b ∈ cocycles C i := by
  refine Fin.lastCases ?_ ?_ i b hb
  · intro b _
    rw [cocycles_last]
    trivial
  · intro j b hb
    rw [cocycles_castSucc] at hb ⊢
    change C.diff j (ses.g j.castSucc b) = 0
    have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, show B.diff j b = 0 from hb, map_zero]

lemma ses_g_maps_coboundaries (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1))
    {b : B.obj i} (hb : b ∈ coboundaries B i) :
    ses.g i b ∈ coboundaries C i := by
  refine Fin.cases ?_ ?_ i b hb
  · intro b hb
    rw [coboundaries_zero] at hb ⊢
    rw [(Submodule.mem_bot K).mp hb, map_zero]
    exact Submodule.zero_mem _
  · intro j b hb
    rw [coboundaries_succ] at hb ⊢
    rcases hb with ⟨x, rfl⟩
    refine ⟨ses.g j.castSucc x, ?_⟩
    have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) x
    simpa [LinearMap.comp_apply] using hcomm

/-- Induced `K`-linear map on cocycles `Z^i(A) →ₗ[K] Z^i(B)`. -/
def cocycleMapF (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) :
    cocycles A i →ₗ[K] cocycles B i where
  toFun x := ⟨ses.f i x.1, ses_f_maps_cocycles ses i x.2⟩
  map_add' x y := Subtype.ext (map_add (ses.f i) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ses.f i) c x.1)

/-- Induced `K`-linear map on cocycles `Z^i(B) →ₗ[K] Z^i(C)`. -/
def cocycleMapG (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) :
    cocycles B i →ₗ[K] cocycles C i where
  toFun x := ⟨ses.g i x.1, ses_g_maps_cocycles ses i x.2⟩
  map_add' x y := Subtype.ext (map_add (ses.g i) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ses.g i) c x.1)

/-- Induced map on cohomology `H^i(A) →ₗ[K] H^i(B)` from a short exact sequence of bounded
finite-dimensional complexes `0 → A → B → C → 0`. -/
def cohomMapF (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) :
    cohom A i →ₗ[K] cohom B i :=
  Submodule.liftQ ((coboundaries A i).comap (cocycles A i).subtype)
    (((coboundaries B i).comap (cocycles B i).subtype).mkQ.comp (cocycleMapF ses i))
    (fun x hx => (cohomMk_eq_zero (cocycleMapF ses i x)).mpr (ses_f_maps_coboundaries ses i hx))

/-- Induced map on cohomology `H^i(B) →ₗ[K] H^i(C)` from a short exact sequence of bounded
finite-dimensional complexes `0 → A → B → C → 0`. -/
def cohomMapG (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) :
    cohom B i →ₗ[K] cohom C i :=
  Submodule.liftQ ((coboundaries B i).comap (cocycles B i).subtype)
    (((coboundaries C i).comap (cocycles C i).subtype).mkQ.comp (cocycleMapG ses i))
    (fun x hx => (cohomMk_eq_zero (cocycleMapG ses i x)).mpr (ses_g_maps_coboundaries ses i hx))

lemma cohomMapF_mk (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) (x : cocycles A i) :
    cohomMapF ses i (cohomMk x) = cohomMk (cocycleMapF ses i x) := rfl

lemma cohomMapG_mk (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) (x : cocycles B i) :
    cohomMapG ses i (cohomMk x) = cohomMk (cocycleMapG ses i x) := rfl

lemma ses_mem_cocycles_of_f_mem_cocycles (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1))
    {a : A.obj i} (hfa : ses.f i a ∈ cocycles B i) :
    a ∈ cocycles A i := by
  refine Fin.lastCases ?_ ?_ i a hfa
  · intro a _
    rw [cocycles_last]
    trivial
  · intro j a hfa
    rw [cocycles_castSucc] at hfa ⊢
    change A.diff j a = 0
    apply ses.f_inj j.succ
    have hcomm := LinearMap.ext_iff.mp (ses.comm_f j) a
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, show B.diff j (ses.f j.castSucc a) = 0 from hfa, map_zero]

/-- Exactness of `H^i(A) → H^i(B) → H^i(C)` at `H^i(B)`. -/
theorem cohom_exact_at_B (ses : BoundedFDComplexSES A B C) (i : Fin (N + 1)) :
    LinearMap.range (cohomMapF ses i) = LinearMap.ker (cohomMapG ses i) := by
  ext y
  induction y using cohom_ind with
  | h b =>
  constructor
  · rintro ⟨x, hx⟩
    refine cohom_ind (fun a hx => ?_) x hx
    change cohomMapG ses i (cohomMk b) = 0
    rw [← hx, cohomMapF_mk, cohomMapG_mk, cohomMk_eq_zero]
    have hgf : ses.g i (ses.f i a.1) = 0 := by
      have : ses.f i a.1 ∈ LinearMap.ker (ses.g i) := by
        rw [← ses.exact i]; exact ⟨a.1, rfl⟩
      exact this
    change ses.g i (ses.f i a.1) ∈ coboundaries C i
    rw [hgf]
    exact Submodule.zero_mem _
  · intro hb_ker
    change cohomMapG ses i (cohomMk b) = 0 at hb_ker
    rw [cohomMapG_mk, cohomMk_eq_zero] at hb_ker
    have hgb : ses.g i b.1 ∈ coboundaries C i := hb_ker
    refine Fin.cases ?_ ?_ i b hgb
    · intro b hgb
      rw [coboundaries_zero] at hgb
      have hgb0 : ses.g 0 b.1 = 0 := (Submodule.mem_bot K).mp hgb
      have hb_range : b.1 ∈ LinearMap.range (ses.f 0) := by
        rw [ses.exact 0]; exact hgb0
      rcases hb_range with ⟨a, ha⟩
      have ha_coc : a ∈ cocycles A 0 :=
        ses_mem_cocycles_of_f_mem_cocycles ses 0 (ha.symm ▸ b.2)
      refine ⟨cohomMk ⟨a, ha_coc⟩, ?_⟩
      rw [cohomMapF_mk]
      congr 1
      exact Subtype.ext ha
    · intro j b hgb
      rw [coboundaries_succ] at hgb
      rcases hgb with ⟨c, hc⟩
      rcases ses.g_surj j.castSucc c with ⟨b₀, hb₀⟩
      have hdiff_ker : b.1 - B.diff j b₀ ∈ LinearMap.ker (ses.g j.succ) := by
        change ses.g j.succ (b.1 - B.diff j b₀) = 0
        rw [map_sub]
        have hcomm := LinearMap.ext_iff.mp (ses.comm_g j) b₀
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hb₀, hc, sub_self]
      rw [← ses.exact j.succ] at hdiff_ker
      rcases hdiff_ker with ⟨a, ha⟩
      have hBdiff_coc : B.diff j b₀ ∈ cocycles B j.succ :=
        coboundaries_le_cocycles B j.succ (by rw [coboundaries_succ]; exact ⟨b₀, rfl⟩)
      have hfa_coc : ses.f j.succ a ∈ cocycles B j.succ := by
        rw [ha]
        exact (cocycles B j.succ).sub_mem b.2 hBdiff_coc
      have ha_coc : a ∈ cocycles A j.succ :=
        ses_mem_cocycles_of_f_mem_cocycles ses j.succ hfa_coc
      refine ⟨cohomMk ⟨a, ha_coc⟩, ?_⟩
      rw [cohomMapF_mk, cohomMk_eq_mk]
      change ses.f j.succ a - b.1 ∈ coboundaries B j.succ
      rw [ha, sub_sub_cancel_left]
      exact (coboundaries B j.succ).neg_mem (by rw [coboundaries_succ]; exact ⟨b₀, rfl⟩)

/-- Helper: degree-0 index `(⟨0, hN⟩ : Fin N).castSucc : Fin (N + 1)` when `1 ≤ N`. -/
abbrev finZero {N : ℕ} (hN : 1 ≤ N) : Fin (N + 1) :=
  (⟨0, hN⟩ : Fin N).castSucc

/-- Helper: degree-1 index `(⟨0, hN⟩ : Fin N).succ : Fin (N + 1)` when `1 ≤ N`. -/
abbrev finOne {N : ℕ} (hN : 1 ≤ N) : Fin (N + 1) :=
  (⟨0, hN⟩ : Fin N).succ

lemma diff_zero_of_mem_cocycles {D : BoundedFDComplex K N} (hN : 1 ≤ N)
    (x : cocycles D (finZero hN)) :
    D.diff ⟨0, hN⟩ x.1 = 0 := by
  let xv : D.obj (finZero hN) := x.1
  have hx : xv ∈ cocycles D (finZero hN) := x.2
  rw [cocycles_castSucc] at hx
  exact hx

/-- Helper: existence of the connecting lift in `H^1(A)` for `c ∈ Z^0(C)`. -/
lemma connectingHom0_exists (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N)
    (c : cocycles C (finZero hN)) :
    ∃ (b : B.obj (finZero hN)) (a : cocycles A (finOne hN)),
      ses.g (finZero hN) b = c.1 ∧ ses.f (finOne hN) a.1 = B.diff ⟨0, hN⟩ b := by
  rcases ses.g_surj (finZero hN) c.1 with ⟨b, hb⟩
  have hgb : ses.g (finOne hN) (B.diff ⟨0, hN⟩ b) = 0 := by
    have hcomm := LinearMap.ext_iff.mp (ses.comm_g ⟨0, hN⟩) b
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, hb]
    exact diff_zero_of_mem_cocycles hN c
  have hmem : B.diff ⟨0, hN⟩ b ∈ LinearMap.range (ses.f (finOne hN)) := by
    rw [ses.exact (finOne hN)]; exact hgb
  rcases hmem with ⟨a, ha⟩
  have hBdiff_coc : B.diff ⟨0, hN⟩ b ∈ cocycles B (finOne hN) :=
    coboundaries_le_cocycles B (finOne hN) (by rw [coboundaries_succ]; exact ⟨b, rfl⟩)
  have ha_coc : a ∈ cocycles A (finOne hN) :=
    ses_mem_cocycles_of_f_mem_cocycles ses (finOne hN) (ha.symm ▸ hBdiff_coc)
  exact ⟨b, ⟨a, ha_coc⟩, hb, ha⟩

/-- Well-definedness of the connecting homomorphism `δ : H^0(C) → H^1(A)`: any two lifts
define the same cohomology class in `H^1(A)`. -/
lemma connectingHom0_mk_eq (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N)
    {c : cocycles C (finZero hN)} {b₁ b₂ : B.obj (finZero hN)} {a₁ a₂ : cocycles A (finOne hN)}
    (hb₁ : ses.g (finZero hN) b₁ = c.1) (ha₁ : ses.f (finOne hN) a₁.1 = B.diff ⟨0, hN⟩ b₁)
    (hb₂ : ses.g (finZero hN) b₂ = c.1) (ha₂ : ses.f (finOne hN) a₂.1 = B.diff ⟨0, hN⟩ b₂) :
    cohomMk a₁ = cohomMk a₂ := by
  rw [cohomMk_eq_mk]
  have hsub : b₁ - b₂ ∈ LinearMap.ker (ses.g (finZero hN)) := by
    change ses.g (finZero hN) (b₁ - b₂) = 0
    rw [map_sub, hb₁, hb₂, sub_self]
  rw [← ses.exact (finZero hN)] at hsub
  rcases hsub with ⟨a₀, ha₀⟩
  rw [coboundaries_succ]
  refine ⟨a₀, ?_⟩
  apply ses.f_inj (finOne hN)
  have hcomm := LinearMap.ext_iff.mp (ses.comm_f ⟨0, hN⟩) a₀
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm, ha₀, map_sub, map_sub, ha₁, ha₂]

/-- The connecting homomorphism `δ : H^0(C) →ₗ[K] H^1(A)` of a short exact sequence
`0 → A → B → C → 0` of bounded finite-dimensional cochain complexes (for `N ≥ 1`). -/
def connectingHom0 (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N) :
    cohom C (finZero hN) →ₗ[K] cohom A (finOne hN) :=
  Submodule.liftQ ((coboundaries C (finZero hN)).comap (cocycles C (finZero hN)).subtype)
    ({ toFun := fun c =>
        cohomMk (Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN c)))
       map_add' := fun c₁ c₂ => by
        let b₁ := Classical.choose (connectingHom0_exists ses hN c₁)
        let a₁ := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN c₁))
        have h₁ := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN c₁))
        let b₂ := Classical.choose (connectingHom0_exists ses hN c₂)
        let a₂ := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN c₂))
        have h₂ := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN c₂))
        let b₁₂ := Classical.choose (connectingHom0_exists ses hN (c₁ + c₂))
        let a₁₂ := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN (c₁ + c₂)))
        have h₁₂ := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN (c₁ + c₂)))
        exact connectingHom0_mk_eq ses hN h₁₂.1 h₁₂.2
          (show ses.g (finZero hN) (b₁ + b₂) = (c₁ + c₂).1 by rw [map_add, h₁.1, h₂.1]; rfl)
          (show ses.f (finOne hN) (a₁ + a₂).1 = B.diff ⟨0, hN⟩ (b₁ + b₂) by
            change ses.f (finOne hN) (a₁.1 + a₂.1) = B.diff ⟨0, hN⟩ (b₁ + b₂)
            rw [map_add, map_add, h₁.2, h₂.2])
       map_smul' := fun k c => by
        let b := Classical.choose (connectingHom0_exists ses hN c)
        let a := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN c))
        have h := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN c))
        let bk := Classical.choose (connectingHom0_exists ses hN (k • c))
        let ak := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN (k • c)))
        have hk := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN (k • c)))
        exact connectingHom0_mk_eq ses hN hk.1 hk.2
          (show ses.g (finZero hN) (k • b) = (k • c).1 by rw [map_smul, h.1]; rfl)
          (show ses.f (finOne hN) (k • a).1 = B.diff ⟨0, hN⟩ (k • b) by
            change ses.f (finOne hN) (k • a.1) = B.diff ⟨0, hN⟩ (k • b)
            rw [map_smul, map_smul, h.2]) } :
      cocycles C (finZero hN) →ₗ[K] cohom A (finOne hN))
    (fun c hc => by
      have hc0 : c.1 = 0 := by
        let cv : C.obj 0 := c.1
        have h1 : cv ∈ coboundaries C 0 := hc
        rw [coboundaries_zero] at h1
        exact (Submodule.mem_bot K).mp h1
      have hc_eq : c = 0 := Subtype.ext hc0
      subst hc_eq
      let b := Classical.choose (connectingHom0_exists ses hN 0)
      let a := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN 0))
      have h := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN 0))
      exact connectingHom0_mk_eq ses hN h.1 h.2 (map_zero (ses.g (finZero hN)))
        (by
          change ses.f (finOne hN) 0 = B.diff ⟨0, hN⟩ 0
          rw [map_zero, map_zero]))

lemma connectingHom0_apply_of_lift (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N)
    {c : cocycles C (finZero hN)} {b : B.obj (finZero hN)} {a : cocycles A (finOne hN)}
    (hb : ses.g (finZero hN) b = c.1) (ha : ses.f (finOne hN) a.1 = B.diff ⟨0, hN⟩ b) :
    connectingHom0 ses hN (cohomMk c) = cohomMk a := by
  let b' := Classical.choose (connectingHom0_exists ses hN c)
  let a' := Classical.choose (Classical.choose_spec (connectingHom0_exists ses hN c))
  have h' := Classical.choose_spec (Classical.choose_spec (connectingHom0_exists ses hN c))
  exact connectingHom0_mk_eq ses hN h'.1 h'.2 hb ha

/-- Exactness of `H^0(B) → H^0(C) → H^1(A)` at `H^0(C)`. -/
theorem cohom_exact_at_C0 (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N) :
    LinearMap.range (cohomMapG ses (finZero hN)) = LinearMap.ker (connectingHom0 ses hN) := by
  ext y
  induction y using cohom_ind with
  | h c =>
  constructor
  · rintro ⟨x, hx⟩
    refine cohom_ind (fun b hx => ?_) x hx
    change connectingHom0 ses hN (cohomMk c) = 0
    rw [← hx, cohomMapG_mk]
    have hb0 : B.diff ⟨0, hN⟩ b.1 = 0 := diff_zero_of_mem_cocycles hN b
    exact connectingHom0_apply_of_lift ses hN rfl (by
      change ses.f (finOne hN) 0 = B.diff ⟨0, hN⟩ b.1
      rw [map_zero, hb0])
  · intro hc_ker
    change connectingHom0 ses hN (cohomMk c) = 0 at hc_ker
    rcases connectingHom0_exists ses hN c with ⟨b, a, hb, ha⟩
    rw [connectingHom0_apply_of_lift ses hN hb ha, cohomMk_eq_zero] at hc_ker
    have ha_cob : a.1 ∈ coboundaries A (finOne hN) := hc_ker
    rw [coboundaries_succ] at ha_cob
    rcases ha_cob with ⟨a₀, ha₀⟩
    have hb_coc : b - ses.f (finZero hN) a₀ ∈ cocycles B (finZero hN) := by
      rw [cocycles_castSucc]
      change B.diff ⟨0, hN⟩ (b - ses.f (finZero hN) a₀) = 0
      rw [map_sub]
      have hcomm := LinearMap.ext_iff.mp (ses.comm_f ⟨0, hN⟩) a₀
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, ha₀, ← ha, sub_self]
    refine ⟨cohomMk ⟨b - ses.f (finZero hN) a₀, hb_coc⟩, ?_⟩
    rw [cohomMapG_mk]
    congr 1
    apply Subtype.ext
    change ses.g (finZero hN) (b - ses.f (finZero hN) a₀) = c.1
    have hgf : ses.g (finZero hN) (ses.f (finZero hN) a₀) = 0 := by
      have : ses.f (finZero hN) a₀ ∈ LinearMap.ker (ses.g (finZero hN)) := by
        rw [← ses.exact (finZero hN)]; exact ⟨a₀, rfl⟩
      exact this
    rw [map_sub, hgf, sub_zero, hb]

/-- Exactness of `H^0(C) → H^1(A) → H^1(B)` at `H^1(A)`. -/
theorem cohom_exact_at_A1 (ses : BoundedFDComplexSES A B C) (hN : 1 ≤ N) :
    LinearMap.range (connectingHom0 ses hN) = LinearMap.ker (cohomMapF ses (finOne hN)) := by
  ext y
  induction y using cohom_ind with
  | h a =>
  constructor
  · rintro ⟨x, hx⟩
    refine cohom_ind (fun c hx => ?_) x hx
    change cohomMapF ses (finOne hN) (cohomMk a) = 0
    rcases connectingHom0_exists ses hN c with ⟨b, a', hb, ha'⟩
    have hδ : connectingHom0 ses hN (cohomMk c) = cohomMk a' :=
      connectingHom0_apply_of_lift ses hN hb ha'
    rw [← hx, hδ, cohomMapF_mk, cohomMk_eq_zero]
    change ses.f (finOne hN) a'.1 ∈ coboundaries B (finOne hN)
    rw [ha', coboundaries_succ]
    exact ⟨b, rfl⟩
  · intro ha_ker
    change cohomMapF ses (finOne hN) (cohomMk a) = 0 at ha_ker
    rw [cohomMapF_mk, cohomMk_eq_zero] at ha_ker
    have hfa_cob : ses.f (finOne hN) a.1 ∈ coboundaries B (finOne hN) := ha_ker
    rw [coboundaries_succ] at hfa_cob
    rcases hfa_cob with ⟨b, hb⟩
    have hc_coc : ses.g (finZero hN) b ∈ cocycles C (finZero hN) := by
      rw [cocycles_castSucc]
      change C.diff ⟨0, hN⟩ (ses.g (finZero hN) b) = 0
      have hcomm := LinearMap.ext_iff.mp (ses.comm_g ⟨0, hN⟩) b
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hb]
      have : ses.f (finOne hN) a.1 ∈ LinearMap.ker (ses.g (finOne hN)) := by
        rw [← ses.exact (finOne hN)]; exact ⟨a.1, rfl⟩
      exact this
    refine ⟨cohomMk ⟨ses.g (finZero hN) b, hc_coc⟩, ?_⟩
    exact connectingHom0_apply_of_lift ses hN rfl hb.symm

end BoundedComplexLES

/-! ### Section 3: Asymptotic `h^0 > 0`, Base-Point-Freeness Lift, and Finite Pushforward Vanishing -/

/-- If `C : ℤ → BoundedFDComplex K N` has numerical Euler characteristic of degree `d ≥ 1`
with positive `d`-th difference `Δ^d χ(0) > 0`, and all cohomology dimensions in degrees `i ≥ 2`
are uniformly bounded for `n ≥ n₁`, then `dim_K H^0(C n) > 0` for all sufficiently large `n`. -/
theorem eventually_h0_pos_of_eulerChar_diff_and_bounded_higher {K : Type u} [Field K] {N : ℕ}
    (C : ℤ → BoundedFDComplex K N) (d : ℕ) (hd : 1 ≤ d)
    (hdiff_vanish : ∀ n : ℤ, fwdDiffIter (d + 1) (fun m => eulerChar (C m)) n = 0)
    (hdiff_pos : 0 < fwdDiffIter d (fun m => eulerChar (C m)) 0)
    (n₁ : ℤ) (B : ℕ)
    (hbound : ∀ n ≥ n₁, ∀ i : Fin (N + 1), 2 ≤ (i : ℕ) → Module.finrank K (cohom (C n) i) ≤ B) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, 0 < Module.finrank K (cohom (C n) 0) := by
  rcases exists_numerical_poly_of_diff_leadingCoeff d (fun m => eulerChar (C m))
    hdiff_vanish (ne_of_gt hdiff_pos) with ⟨P, hdeg, hlc_eq, heval⟩
  let M_bound : ℕ := (N + 1) * B
  let Q : Polynomial ℚ := P - Polynomial.C (M_bound : ℚ)
  have hQ_deg : Q.natDegree = d := by
    have hC_deg : (Polynomial.C (M_bound : ℚ) : Polynomial ℚ).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; omega
    simpa [Q, hdeg] using Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC_deg
  have hQ_lc : 0 < Q.leadingCoeff := by
    have hC_deg : (Polynomial.C (M_bound : ℚ) : Polynomial ℚ).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; omega
    have hlc_Q : Q.leadingCoeff = P.leadingCoeff := by
      simpa [Q] using Polynomial.leadingCoeff_sub_of_degree_lt
        (Polynomial.degree_lt_degree hC_deg)
    rw [hlc_Q, hlc_eq]
    apply div_pos
    · exact Int.cast_pos.mpr hdiff_pos
    · exact Nat.cast_pos.mpr (Nat.factorial_pos d)
  rcases eventually_pos_of_leading_pos Q hQ_deg hd hQ_lc with ⟨n₂, hn₂⟩
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hn_n₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n₂ : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hchi_gt : (M_bound : ℤ) < eulerChar (C n) := by
    have hq : (0 : ℚ) < (eulerChar (C n) : ℚ) - (M_bound : ℚ) := by
      have hpos := hn₂ n hn_n₂
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, ← heval n] at hpos
      exact hpos
    have hq' : ((M_bound : ℤ) : ℚ) < (eulerChar (C n) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq'
  have hchi_le : eulerChar (C n) ≤ (Module.finrank K (cohom (C n) 0) : ℤ) + (M_bound : ℤ) := by
    rw [eulerChar_eq_cohom_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have htail : ∑ i : Fin N, (-1 : ℤ) ^ (i.succ : ℕ) * (Module.finrank K (cohom (C n) i.succ) : ℤ)
        ≤ (M_bound : ℤ) := by
      calc ∑ i : Fin N, (-1 : ℤ) ^ (i.succ : ℕ) * (Module.finrank K (cohom (C n) i.succ) : ℤ)
          ≤ ∑ _i : Fin N, (B : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi0 : i.val = 0
            · have hval : (i.succ : ℕ) = 1 := by simp [hi0]
              rw [hval, pow_one]
              have h0 : (0 : ℤ) ≤ (Module.finrank K (cohom (C n) i.succ) : ℤ) := Nat.cast_nonneg _
              have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg _
              linarith
            · have hi2 : 2 ≤ (i.succ : ℕ) := by simp; omega
              have hbi : (Module.finrank K (cohom (C n) i.succ) : ℤ) ≤ (B : ℤ) :=
                Nat.cast_le.mpr (hbound n hn_n₁ i.succ hi2)
              have hsign : (-1 : ℤ) ^ (i.succ : ℕ) ≤ 1 := by
                rcases Nat.even_or_odd (i.succ : ℕ) with he | ho
                · rw [he.neg_one_pow]
                · rw [ho.neg_one_pow]; norm_num
              have hnonneg : (0 : ℤ) ≤ (Module.finrank K (cohom (C n) i.succ) : ℤ) :=
                Nat.cast_nonneg _
              calc (-1 : ℤ) ^ (i.succ : ℕ) * (Module.finrank K (cohom (C n) i.succ) : ℤ)
                  ≤ 1 * (Module.finrank K (cohom (C n) i.succ) : ℤ) :=
                    mul_le_mul_of_nonneg_right hsign hnonneg
                _ = (Module.finrank K (cohom (C n) i.succ) : ℤ) := one_mul _
                _ ≤ (B : ℤ) := hbi
        _ = (N : ℤ) * (B : ℤ) := by simp
        _ ≤ ((N + 1 : ℕ) : ℤ) * (B : ℤ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg B)
            exact_mod_cast Nat.le_succ N
        _ = (M_bound : ℤ) := by simp [M_bound]
    linarith
  have hposZ : (0 : ℤ) < (Module.finrank K (cohom (C n) 0) : ℤ) := by linarith
  exact_mod_cast hposZ

/-- **Base-point-freeness lift from an effective divisor `Y` to `X'`:**
If `r : H0X →ₗ[K] H0Y` is surjective and commutes with evaluation on `Y` (embedded via
`ι : PtY → PtX`), `H0Y` is base-point-free on `PtY`, and outside `Set.range ι` there is a
nonvanishing section in `H0X` (namely `s^n` for `s ∈ H^0(X', m D)` cutting out `Y`), then
`H0X` is base-point-free on all of `PtX`. -/
theorem basepoint_free_of_divisor_surjective {K : Type u} [Field K]
    {PtX PtY H0X H0Y : Type u}
    [AddCommGroup H0X] [Module K H0X]
    [AddCommGroup H0Y] [Module K H0Y]
    (ι : PtY → PtX)
    (evX : H0X →ₗ[K] (PtX → K))
    (evY : H0Y →ₗ[K] (PtY → K))
    (r : H0X →ₗ[K] H0Y)
    (hr_surj : Function.Surjective r)
    (hcomm : ∀ (t : H0X) (y : PtY), evX t (ι y) = evY (r t) y)
    (hbpfY : ∀ y : PtY, ∃ tY : H0Y, evY tY y ≠ 0)
    (houtside : ∀ x : PtX, x ∉ Set.range ι → ∃ t : H0X, evX t x ≠ 0) :
    ∀ x : PtX, ∃ t : H0X, evX t x ≠ 0 := by
  intro x
  by_cases hx : x ∈ Set.range ι
  · rcases hx with ⟨y, rfl⟩
    rcases hbpfY y with ⟨tY, htY⟩
    rcases hr_surj tY with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hcomm t y, ht]
    exact htY
  · exact houtside x hx

/-- **Finite Pushforward Vanishing (`vanishing_all_large_of_finite_pushforward`):**
Pulling back `CechSerreVanishing.serre_vanishing` along a finite morphism `f : X' → ℙ^r`
(associated to a base-point-free multiple `k D` with `k ≥ 1` and `D · C > 0` for all curves):
if for each residue class `j : Fin k`, the pushforward `f_* O_{X'}(j D)` is represented by a
finitely generated `ℤ`-graded `S`-module `M j : GradedSModule K r` whose twisted Čech cohomology
`CechH q ((M j).twist n)` is equivalent to `H^q(X', (n * k + j) D)` for all `n : ℤ` and
`1 ≤ q`, then `H^q(X', m D) = 0` for ALL sufficiently large `m : ℤ` and all `q ≥ 1`. -/
theorem vanishing_all_large_of_finite_pushforward {K : Type u} [Field K] {N r k : ℕ}
    (hk : 1 ≤ k)
    (C : ℤ → BoundedFDComplex K N)
    (M : Fin k → GradedSModule K r)
    [∀ j : Fin k, Module.Finite (PolyRing K r) (M j).carrier]
    (heq : ∀ (j : Fin k) (n : ℤ) (q : Fin (N + 1)), 1 ≤ (q : ℕ) →
      Nonempty (cohom (C (n * (k : ℤ) + (j : ℤ))) q ≃ CechH (q : ℕ) ((M j).twist n))) :
    ∃ n₀ : ℤ, ∀ m ≥ n₀, ∀ q : Fin (N + 1), 1 ≤ (q : ℕ) → Subsingleton (cohom (C m) q) := by
  classical
  have hserre : ∀ j : Fin k, ∃ nj : ℤ, ∀ n ≥ nj, ∀ q ≥ 1, Subsingleton (CechH q ((M j).twist n)) :=
    fun j => CechSerre.serre_vanishing (M j)
  choose nj hnj using hserre
  let M_max : ℤ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ nj
  refine ⟨M_max * (k : ℤ) + (k : ℤ), fun m hm q hq => ?_⟩
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  let qm : ℤ := m / (k : ℤ)
  let rm : ℤ := m % (k : ℤ)
  have hrm_nonneg : 0 ≤ rm := Int.emod_nonneg m (ne_of_gt hkZ)
  have hrm_lt : rm < (k : ℤ) := Int.emod_lt_of_pos m hkZ
  let j : Fin k := ⟨rm.toNat, by omega⟩
  have hj_cast : (j : ℤ) = rm := Int.toNat_of_nonneg hrm_nonneg
  have hm_eq : qm * (k : ℤ) + (j : ℤ) = m := by
    rw [hj_cast, mul_comm]
    exact Int.mul_ediv_add_emod m (k : ℤ)
  have hqm_ge : M_max ≤ qm := by
    have h1 : M_max * (k : ℤ) + (k : ℤ) ≤ qm * (k : ℤ) + rm := by
      have := Int.mul_ediv_add_emod m (k : ℤ)
      linarith
    have h2 : M_max * (k : ℤ) < qm * (k : ℤ) + (k : ℤ) := by linarith
    have h3 : (M_max - qm) * (k : ℤ) < (k : ℤ) := by linarith
    by_contra hlt
    have hge1 : 1 ≤ M_max - qm := by omega
    have hmul : (k : ℤ) ≤ (M_max - qm) * (k : ℤ) := by
      calc (k : ℤ) = 1 * (k : ℤ) := (one_mul _).symm
        _ ≤ (M_max - qm) * (k : ℤ) := mul_le_mul_of_nonneg_right hge1 hkZ.le
    linarith
  have hnj_le : nj j ≤ M_max := Finset.le_sup' nj (Finset.mem_univ j)
  have hsub_cech : Subsingleton (CechH (q : ℕ) ((M j).twist qm)) :=
    hnj j qm (le_trans hnj_le hqm_ge) (q : ℕ) hq
  rcases heq j qm q hq with ⟨e⟩
  rw [← hm_eq]
  exact e.subsingleton

/-! ### Section 4: Full Cohomological Nakai–Moishezon Vanishing Induction -/

/-- A polarized cohomological variety `(V, D)` of dimension `d` with ambient cohomological bound
`N`, carrying its bounded finite-dimensional cochain complexes `C n` (`n : ℤ`), its point set
`Pt`, and evaluation maps `ev n : H^0(V, n D) →ₗ[K] (Pt → K)`. -/
structure PolarizedCohomVariety (K : Type u) [Field K] (N : ℕ) where
  dim : ℕ
  Pt : Type u
  complex : ℤ → BoundedFDComplex K N
  ev : ∀ n : ℤ, cohom (complex n) 0 →ₗ[K] (Pt → K)

/-- Base-point-freeness of `k D` on a `PolarizedCohomVariety`: at every point `x : V.Pt`,
there is a global section `t ∈ H^0(V, k D)` with `ev k t x ≠ 0`. -/
def IsBasePointFree {K : Type u} [Field K] {N : ℕ}
    (V : PolarizedCohomVariety K N) (k : ℤ) : Prop :=
  ∀ x : V.Pt, ∃ t : cohom (V.complex k) 0, V.ev k t x ≠ 0

/-- Higher cohomology vanishing (`Serre vanishing`) for `D` on `V`:
`H^q(V, n D) = 0` for all `q ≥ 1` and all sufficiently large `n ≥ n₀`. -/
def HasHigherVanishing {K : Type u} [Field K] {N : ℕ}
    (V : PolarizedCohomVariety K N) : Prop :=
  ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ q : Fin (N + 1), 1 ≤ (q : ℕ) → Subsingleton (cohom (V.complex n) q)

/-- Inductive Nakai–Moishezon system of polarized varieties closed under taking effective
hyperplane sections `Y ∈ |m D|` (with `dim Y = dim V - 1`), where `D` has positive top
self-intersection on every subvariety (and `D · C > 0` on every curve, so base-point-free
multiples induce finite morphisms to projective space `ℙ^r`). -/
structure NakaiMoishezonSystem (K : Type u) [Field K] (N : ℕ) (hN : 1 ≤ N) where
  /-- Predicate picking out the polarized subvarieties `(V, D|_V)` in the system. -/
  Mem : PolarizedCohomVariety K N → Prop
  /-- Base case `dim = 0`: higher cohomology vanishes and `k D` is base-point-free for `k ≥ 1`. -/
  dim_zero_vanishing : ∀ V, Mem V → V.dim = 0 → HasHigherVanishing V
  dim_zero_bpf : ∀ V, Mem V → V.dim = 0 → ∃ k : ℕ, 1 ≤ k ∧ IsBasePointFree V (k : ℤ)
  /-- Base-point-freeness is preserved under positive tensor powers `k D ↦ (l * k) D`. -/
  bpf_mul : ∀ V, Mem V → ∀ {k l : ℕ}, 1 ≤ k → 1 ≤ l →
    IsBasePointFree V (k : ℤ) → IsBasePointFree V ((l * k : ℕ) : ℤ)
  /-- Positive top self-intersection on every positive-dimensional `V`: the Euler characteristic
  `χ(V, n D)` is a numerical polynomial of degree `dim V` with positive leading difference
  `Δ^{dim V} χ(0) > 0` (as established for `A - E` by
  `NefAmpleCore.blowup_divisor_top_intersection_pos`). -/
  eulerChar_diff_vanish : ∀ V, Mem V → 1 ≤ V.dim →
    ∀ n : ℤ, fwdDiffIter (V.dim + 1) (fun m => eulerChar (V.complex m)) n = 0
  eulerChar_diff_pos : ∀ V, Mem V → 1 ≤ V.dim →
    0 < fwdDiffIter V.dim (fun m => eulerChar (V.complex m)) 0
  /-- Eventual boundedness of cohomology in degrees `q ≥ 2` on positive-dimensional `V`
  (coming from restricting to smooth ample divisors `A, B` with `D = A - B`). -/
  higher_bounded_ge_two : ∀ V, Mem V → 1 ≤ V.dim →
    ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (N + 1), 2 ≤ (q : ℕ) →
      Module.finrank K (cohom (V.complex n) q) ≤ B
  /-- Effective divisor restriction: given `m ≥ 1` with `h^0(V, m D) > 0` on `V` of dimension
  `d + 1`, there exists an effective divisor `Y` of dimension `d` in the system, with:
  - point inclusion `ι : Y.Pt → V.Pt`,
  - short exact sequences `0 → C(V, n*m) → C(V, (n+1)*m) → C(Y, (n+1)*m) → 0` for all `n : ℕ`,
  - evaluation compatibility on `Y`,
  - nonvanishing outside `Y` via powers `s^{n+1} ∈ H^0(V, (n+1) m D)`. -/
  effective_divisor_restriction : ∀ V, Mem V → ∀ {d : ℕ}, V.dim = d + 1 →
    ∀ {m : ℕ}, 1 ≤ m → 0 < Module.finrank K (cohom (V.complex (m : ℤ)) 0) →
    ∃ (Y : PolarizedCohomVariety K N) (ι : Y.Pt → V.Pt)
      (ses : ∀ n : ℕ, BoundedFDComplexSES
        (V.complex ((n * m : ℕ) : ℤ))
        (V.complex (((n + 1) * m : ℕ) : ℤ))
        (Y.complex (((n + 1) * m : ℕ) : ℤ))),
      Mem Y ∧ Y.dim = d ∧
      (∀ (n : ℕ) (t : cohom (V.complex (((n + 1) * m : ℕ) : ℤ)) 0) (y : Y.Pt),
        V.ev (((n + 1) * m : ℕ) : ℤ) t (ι y) =
          Y.ev (((n + 1) * m : ℕ) : ℤ) (cohomMapG (ses n) 0 t) y) ∧
      (∀ (n : ℕ) (x : V.Pt), x ∉ Set.range ι →
        ∃ t : cohom (V.complex (((n + 1) * m : ℕ) : ℤ)) 0,
          V.ev (((n + 1) * m : ℕ) : ℤ) t x ≠ 0)
  /-- Base-point-freeness of `k D` (`k ≥ 1`) plus `D · C > 0` for every curve `C ⊆ V` gives
  a finite morphism `f : V → ℙ^r`, whose pushforwards `f_* O_V(j D)` (`j : Fin k`) are finitely
  generated `ℤ`-graded `S`-modules computing `H^q(V, (n * k + j) D)` for all `q ≥ 1`. -/
  finite_morphism_of_bpf : ∀ V, Mem V → ∀ {k : ℕ}, 1 ≤ k →
    IsBasePointFree V (k : ℤ) →
    ∃ (r : ℕ) (M : Fin k → GradedSModule K r)
      (_hfin : ∀ j : Fin k, Module.Finite (PolyRing K r) (M j).carrier),
      ∀ (j : Fin k) (n : ℤ) (q : Fin (N + 1)), 1 ≤ (q : ℕ) →
        Nonempty (cohom (V.complex (n * (k : ℤ) + (j : ℤ))) q ≃ CechH (q : ℕ) ((M j).twist n))

/-- **Required Theorem 3 (`nakai_moishezon_vanishing_induction`):**
Full cohomological Nakai–Moishezon induction on dimension `d : ℕ`:
for every `d : ℕ` and every `d`-dimensional polarized variety `V` in a `NakaiMoishezonSystem`,
1. `V` has higher cohomology vanishing (`H^q(V, n D) = 0` for all `q ≥ 1` and all sufficiently
   large `n`), and
2. `k D` is base-point-free on `V` for some `k ≥ 1`. -/
theorem nakai_moishezon_vanishing_induction {K : Type u} [Field K] {N : ℕ} {hN : 1 ≤ N}
    (sys : NakaiMoishezonSystem K N hN) :
    ∀ (d : ℕ) (V : PolarizedCohomVariety K N), sys.Mem V → V.dim = d →
      HasHigherVanishing V ∧ ∃ k : ℕ, 1 ≤ k ∧ IsBasePointFree V (k : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro V hV hdim
    exact ⟨sys.dim_zero_vanishing V hV hdim, sys.dim_zero_bpf V hV hdim⟩
  | succ d ih =>
    intro V hV hdim
    have hV_pos : 1 ≤ V.dim := by omega
    -- Step 1: Positive top self-intersection + bounded H^{≥2} gives h^0(V, m D) > 0 for large m.
    rcases sys.higher_bounded_ge_two V hV hV_pos with ⟨n₁_b, B, hbound⟩
    rcases eventually_h0_pos_of_eulerChar_diff_and_bounded_higher V.complex V.dim hV_pos
      (sys.eulerChar_diff_vanish V hV hV_pos)
      (sys.eulerChar_diff_pos V hV hV_pos)
      n₁_b B hbound with ⟨m₀, hm₀⟩
    let m : ℕ := max 1 m₀.toNat
    have hm_pos : 1 ≤ m := le_max_left _ _
    have hm_ge : m₀ ≤ (m : ℤ) := by
      have : m₀.toNat ≤ m := le_max_right _ _
      omega
    have hh0_pos : 0 < Module.finrank K (cohom (V.complex (m : ℤ)) 0) := hm₀ (m : ℤ) hm_ge
    -- Step 2: Restrict to an effective divisor Y ∈ |m D| of dimension d.
    rcases sys.effective_divisor_restriction V hV hdim hm_pos hh0_pos with
      ⟨Y, ι, ses, hY, hY_dim, hcomm, houtside⟩
    -- Step 3: Apply the induction hypothesis to Y (dimension d).
    rcases ih Y hY hY_dim with ⟨⟨nY, hnY⟩, ⟨kY, hkY_pos, hbpfY⟩⟩
    -- Step 4: H^1(Y, (n+1) m D) = 0 for large n ⇒ H^1(V, n m D) → H^1(V, (n+1) m D) is surjective.
    let n₀ : ℕ := nY.toNat
    have hH1_surj : ∀ n ≥ n₀,
        Function.Surjective (cohomMapF (ses n) (finOne hN)) := by
      intro n hn y
      have hnm_ge : nY ≤ (((n + 1) * m : ℕ) : ℤ) := by
        have h1 : n₀ ≤ (n + 1) * m := by
          calc n₀ ≤ n := hn
            _ ≤ n + 1 := Nat.le_succ n
            _ = (n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (n + 1) * m := Nat.mul_le_mul_left (n + 1) hm_pos
        omega
      have : Subsingleton (cohom (Y.complex (((n + 1) * m : ℕ) : ℤ)) (finOne hN)) :=
        hnY (((n + 1) * m : ℕ) : ℤ) hnm_ge (finOne hN) (by simp [finOne])
      have hy_ker : y ∈ LinearMap.ker (cohomMapG (ses n) (finOne hN)) :=
        Subsingleton.elim (cohomMapG (ses n) (finOne hN) y) 0
      rw [← cohom_exact_at_B (ses n) (finOne hN)] at hy_ker
      exact hy_ker
    -- Step 5: Stabilization (Theorem 1) + Global section surjectivity (Theorem 2).
    have hH0_ev_surj : ∃ n₁ ≥ n₀, ∀ n ≥ n₁,
        Function.Surjective (cohomMapG (ses n) (finZero hN)) :=
      h0_eventually_surjects_divisor_of_h1_surjective
        (fun n => cohom (V.complex ((n * m : ℕ) : ℤ)) (finZero hN))
        (fun n => cohom (Y.complex ((n * m : ℕ) : ℤ)) (finZero hN))
        (fun n => cohom (V.complex ((n * m : ℕ) : ℤ)) (finOne hN))
        (fun n => cohomMapG (ses n) (finZero hN))
        (fun n => connectingHom0 (ses n) hN)
        (fun n => cohomMapF (ses n) (finOne hN))
        (fun n => cohom_exact_at_C0 (ses n) hN)
        (fun n => cohom_exact_at_A1 (ses n) hN)
        n₀ hH1_surj
    rcases hH0_ev_surj with ⟨n₁, _, hn₁_surj⟩
    -- Step 6: Choose n ≥ n₁ so that (n + 1) * m is a positive multiple of kY; then (n+1)m D is BPF.
    let n_pick : ℕ := (n₁ + 1) * kY - 1
    have hn_pick_succ : n_pick + 1 = (n₁ + 1) * kY := by
      have hpos : 1 ≤ (n₁ + 1) * kY := by
        calc 1 = 1 * 1 := rfl
          _ ≤ (n₁ + 1) * kY := Nat.mul_le_mul (Nat.succ_pos n₁) hkY_pos
      omega
    have hn_pick_ge : n₁ ≤ n_pick := by
      have : n₁ + 1 ≤ (n₁ + 1) * kY := by
        calc n₁ + 1 = (n₁ + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n₁ + 1) * kY := Nat.mul_le_mul_left (n₁ + 1) hkY_pos
      omega
    let k : ℕ := (n_pick + 1) * m
    have hk_pos : 1 ≤ k := by
      calc 1 = 1 * 1 := rfl
        _ ≤ (n_pick + 1) * m := Nat.mul_le_mul (Nat.succ_pos n_pick) hm_pos
    have hk_mul : k = ((n₁ + 1) * m) * kY := by
      dsimp only [k]
      rw [hn_pick_succ]
      ring
    have hbpfY_k : IsBasePointFree Y (k : ℤ) := by
      rw [hk_mul]
      have hl_pos : 1 ≤ (n₁ + 1) * m := by
        calc 1 = 1 * 1 := rfl
          _ ≤ (n₁ + 1) * m := Nat.mul_le_mul (Nat.succ_pos n₁) hm_pos
      exact sys.bpf_mul Y hY hkY_pos hl_pos hbpfY
    have hbpfV : IsBasePointFree V (k : ℤ) :=
      basepoint_free_of_divisor_surjective ι
        (V.ev (k : ℤ)) (Y.ev (k : ℤ))
        (cohomMapG (ses n_pick) 0)
        (hn₁_surj n_pick hn_pick_ge)
        (hcomm n_pick)
        hbpfY_k
        (houtside n_pick)
    -- Step 7: Finite morphism V → ℙ^r + pullback of CechSerreVanishing.serre_vanishing.
    rcases sys.finite_morphism_of_bpf V hV hk_pos hbpfV with ⟨r, M, hfin, heq⟩
    have : ∀ j : Fin k, Module.Finite (PolyRing K r) (M j).carrier := hfin
    have hvan : HasHigherVanishing V :=
      vanishing_all_large_of_finite_pushforward hk_pos V.complex M heq
    exact ⟨hvan, k, hk_pos, hbpfV⟩

/-! ### Section 5: Blow-up Specialization (`D = A - E`) & Surjectivity Bridge -/

/-- **Blow-up Specialization (`blowup_divisor_nakai_moishezon_vanishing`):**
Combining `NefAmpleCore.blowup_divisor_top_intersection_pos` (which establishes strict
positivity `((A - E)^d · V) > 0` for `k₀ > 1`, `σ > 0`, `A - (1 + σ) • E` nef with respect to
`k₀ • A - E`, and `k₀ • A - E` ample), `nakai_moishezon_vanishing_induction`, and
`NefAmpleCore.eventually_h0_pos_of_eulerChar_diff_and_vanishing`:
for any `d`-dimensional blow-up variety `V` (`d ≥ 1`) in a `NakaiMoishezonSystem`,
1. `((A - E)^d · V) > 0`,
2. `H^q(V, n (A - E)) = 0` for all `q ≥ 1` and all sufficiently large `n`,
3. `k (A - E)` is base-point-free for some `k ≥ 1`, and
4. `dim_K H^0(V, n (A - E)) > 0` for all sufficiently large `n`. -/
theorem blowup_divisor_nakai_moishezon_vanishing {K : Type u} [Field K] {N : ℕ} {hN : 1 ≤ N}
    {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    (sys : NakaiMoishezonSystem K N hN)
    (V : PolarizedCohomVariety K N) (hV : sys.Mem V) {d : ℕ} (hd : 1 ≤ d) (hdim : V.dim = d)
    (I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I_V)
    {k₀ σ : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) (A E : Div)
    (hnef : ∀ r ≤ d, 0 ≤ I_V (mixedArg d r (A - (1 + σ) • E) (k₀ • A - E)))
    (hample : 0 < I_V (constArg d (k₀ • A - E))) :
    0 < I_V (constArg d (A - E)) ∧
      HasHigherVanishing V ∧
      (∃ k : ℕ, 1 ≤ k ∧ IsBasePointFree V (k : ℤ)) ∧
      (∃ n₀ : ℤ, ∀ n ≥ n₀, 0 < Module.finrank K (cohom (V.complex n) 0)) := by
  have htop : 0 < I_V (constArg d (A - E)) :=
    (blowup_divisor_top_intersection_pos hd I_V hI hk₀ hσ A E hnef hample).2
  rcases nakai_moishezon_vanishing_induction sys d V hV hdim with ⟨hvan, hbpf⟩
  rcases hvan with ⟨n₁, hn₁⟩
  have hh0 : ∃ n₀ : ℤ, ∀ n ≥ n₀, 0 < Module.finrank K (cohom (V.complex n) 0) :=
    eventually_h0_pos_of_eulerChar_diff_and_vanishing V.complex d hd
      (by simpa [hdim] using sys.eulerChar_diff_vanish V hV (by omega))
      (by simpa [hdim] using sys.eulerChar_diff_pos V hV (by omega))
      n₁ hn₁
  exact ⟨htop, ⟨n₁, hn₁⟩, hbpf, hh0⟩

/-- **Blow-up Cohomology to Polynomial Surjectivity Bridge:**
For any homogeneous ideal `I ⊆ S = K[X_0, ..., X_N]` and power `n : ℕ`, combining
`CechSerreVanishing.serre_vanishing` and `GradedBlowupCohomology.surjective_deg_onto_quotient_of_H1_zero`,
there exists `d₀ : ℕ` such that for all `d ≥ d₀`, homogeneous degree-`d` polynomials `S_d`
surject onto `CechH0 ((S ⧸ (I ^ n))(d))`. -/
theorem blowup_ideal_power_eventually_surjective {K : Type u} [Field K] {N : ℕ}
    (I : Ideal (PolyRing K N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule K N) I) (n : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      Function.Surjective
        ((cechH0Map ((gradedQuotientMk (GradedSModule.polyModule K N) (I ^ n)
          (isGradedSubmodule_pow I hI n)).twist (d : ℤ))).comp
          (polyDegToCechH0 K N d)) := by
  have hFin : Module.Finite (PolyRing K N) (I ^ n : Ideal (PolyRing K N)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (I ^ n))
  have : Module.Finite (PolyRing K N) (gradedIdealPow I hI n).carrier := hFin
  rcases CechSerre.serre_vanishing (gradedIdealPow I hI n) with ⟨d₀, hd₀⟩
  refine ⟨d₀.toNat, fun d hd => ?_⟩
  have hdZ : d₀ ≤ (d : ℤ) := by omega
  exact surjective_deg_onto_quotient_of_H1_zero I hI n d (hd₀ (d : ℤ) hdZ 1 le_rfl)

end EllipticLog.BlowupAmplenessBridge
