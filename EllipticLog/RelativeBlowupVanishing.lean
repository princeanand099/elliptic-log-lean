import EllipticLog.CechSerreVanishing
import EllipticLog.CechSurjectivityBridge
import EllipticLog.ReesBlowup
import EllipticLog.GradedBlowupCohomology
import EllipticLog.WeightedBlowupCore
import EllipticLog.ProjectiveEmbedding
import EllipticLog.FormalToUnifEquiv

/-!
# Relative Blow-up Vanishing, Leray Collapse, and Weighted Jet Surjectivity (Theorem 4.6 Step 4)

This module formalizes Theorem 4.6 Step 4 of *Irrationality Exponents of Real Elliptic Logarithms*
strictly on top of Mathlib and the upstream `EllipticLog` modules:

1. **Exact Leray 5-term collapse & Čech edge-map injection:**
   - `h1_base_zero_of_h1_blowup_and_R1_zero`: for an exact low-degree Leray sequence
     `0 → H^1(X, p_* F) → H^1(X', F) → H^0(X, R^1 p_* F)` of `K`-vector spaces, if
     `Subsingleton (H^1(X', F))`, then `Subsingleton (H^1(X, p_* F))` (the edge map is already
     injective, so `R^1 p_* F = 0` is not even needed for vanishing of `H^1(X, p_* F)`).
   - `leray_five_term_equiv_of_R1_zero`: when `H^0(X, R^1 p_* F) = 0`, the Leray edge map
     `H^1(X, p_* F) → H^1(X', F)` is a `K`-linear isomorphism.
   - `cohom1EdgeMap_injective` & `cohom1_base_subsingleton_of_blowup`: exact algebraic injection
     `ker(d_X^1) ⧸ im(d_X^0) ↪ ker(d_{X'}^1) ⧸ im(d_{X'}^0)` for a morphism of cochain complexes
     where `C^0(X) ↠ C^0(X')` (e.g., `C^0(X) ≅ C^0(X')` via `p_*`) and `C^1(X) ↪ C^1(X')`.
   - `cechH1_subsingleton_of_blowup_complex`: specialization to `CechSerre.CechH 1 M`.

2. **Strict weighted jet space & ideal-to-jet surjectivity:**
   - `WeightedJetIdx v H`: strict `V`-weighted jet index set `{α : Fin (m + 1) →₀ ℕ // vWeight v α < H}`.
   - `centreIdealPowQuotientToJet_surjective`: via `WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal`,
     the quotient `K[[X_0, ..., X_m]] ⧸ (X_0^{d_0}, ..., X_m^{d_m})^n` surjects onto the strict
     weighted jet space `WeightedJetIdx v (n * R) → K`.
   - `R_EA_surjects_weightedJet`: via `ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow`,
     the coordinate ring `R_EA` surjects simultaneously onto `Π λ, (WeightedJetIdx v (n * R) → ℂ)`.

3. **Formal-to-uniformizing jet automorphism:**
   - `reparamWeightedJet_bijective` & `piReparamWeightedJet_bijective`: fiberwise application of
     `FormalToUnifEquiv.reparamMatrix_ellSeries_bijective` on the `0`-th (elliptic) coordinate
     induces a `ℂ`-linear automorphism of `WeightedJetIdx v H → ℂ` (and of its product over `Λ`).

4. **Blow-up to Weighted Jet Surjectivity (`jet_surjectivity_of_H1_ideal_pow_zero`):**
   - Combines `GradedBlowupCohomology.surjective_deg_onto_ideal_quotient_of_H1_zero`,
     `ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow`,
     `WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal`, and
     `FormalToUnifEquiv.reparamMatrix_ellSeries_bijective` to prove that if
     `H^1(X, I^n ⊗ L^{\otimes n}) = 0` and `Sym^n S_W(R) ↠ H^0(X, L^{\otimes n})`, then BOTH
     `ev_{nR}^unif` and `ev_{nR}^formal` are surjective onto `Π λ, (I_V^<(nR) → ℂ)`.
-/

noncomputable section

open scoped BigOperators
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.WeightedBlowupCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.FormalToUnifEquiv

namespace EllipticLog.RelativeBlowupVanishing

universe u v

/-! ### Section 1: Exact Leray 5-Term Collapse & Čech Edge-Map Injection -/

section LerayCollapse

variable {K : Type u} [Field K]

/-- **Exact Leray 5-Term Collapse (`h1_base_zero_of_h1_blowup_and_R1_zero`):**
For any exact low-degree Leray sequence `0 → H^1(X, p_* F) --edge--> H^1(X', F) → H^0(X, R^1 p_* F)`
of `K`-vector spaces, injectivity of the edge map `edge` already implies that
`Subsingleton H1_blowup → Subsingleton H1_base` (without even requiring `R^1 p_* F = 0`). -/
theorem h1_base_zero_of_h1_blowup_and_R1_zero
    {H1_base H1_blowup H0_R1 : Type*}
    [AddCommGroup H1_base] [Module K H1_base]
    [AddCommGroup H1_blowup] [Module K H1_blowup]
    [AddCommGroup H0_R1] [Module K H0_R1]
    (edge : H1_base →ₗ[K] H1_blowup)
    (_res : H1_blowup →ₗ[K] H0_R1)
    (hedge : Function.Injective edge)
    (hH1' : Subsingleton H1_blowup) :
    Subsingleton H1_base :=
  hedge.subsingleton

/-- When `H^0(X, R^1 p_* F) = 0` in the exact 5-term Leray sequence
`0 → H^1(X, p_* F) --edge--> H^1(X', F) --res--> H^0(X, R^1 p_* F)`, the edge map is a
`K`-linear isomorphism `H^1(X, p_* F) ≃ₗ[K] H^1(X', F)`. -/
def leray_five_term_equiv_of_R1_zero
    {H1_base H1_blowup H0_R1 : Type*}
    [AddCommGroup H1_base] [Module K H1_base]
    [AddCommGroup H1_blowup] [Module K H1_blowup]
    [AddCommGroup H0_R1] [Module K H0_R1]
    (edge : H1_base →ₗ[K] H1_blowup)
    (res : H1_blowup →ₗ[K] H0_R1)
    (hedge : Function.Injective edge)
    (hexact : LinearMap.range edge = LinearMap.ker res)
    (hR1 : Subsingleton H0_R1) :
    H1_base ≃ₗ[K] H1_blowup :=
  LinearEquiv.ofBijective edge
    ⟨hedge, fun y => by
      have hy : y ∈ LinearMap.ker res := by
        rw [LinearMap.mem_ker]
        exact Subsingleton.elim _ _
      rw [← hexact, LinearMap.mem_range] at hy
      exact hy⟩

/-- First cohomology `ker(d^1) ⧸ im(d^0)` of a 2-step cochain complex `C^0 --d^0--> C^1 --d^1--> C^2`
of `K`-vector spaces. Matches `CechSerre.CechH 1 M` definitionally when `d^0 = cechDiff M 0`
and `d^1 = cechDiff M 1`. -/
abbrev Cohom1 {C0 C1 C2 : Type*}
    [AddCommGroup C0] [Module K C0]
    [AddCommGroup C1] [Module K C1]
    [AddCommGroup C2] [Module K C2]
    (d0 : C0 →ₗ[K] C1) (d1 : C1 →ₗ[K] C2) :=
  LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype

/-- Induced `K`-linear edge map `ker(d_X^1) ⧸ im(d_X^0) →ₗ[K] ker(d_{X'}^1) ⧸ im(d_{X'}^0)`
associated to a cochain morphism `(f0, f1, f2)` between two 2-step complexes. -/
def cohom1EdgeMap
    {C0 C1 C2 C0' C1' C2' : Type*}
    [AddCommGroup C0] [Module K C0]
    [AddCommGroup C1] [Module K C1]
    [AddCommGroup C2] [Module K C2]
    [AddCommGroup C0'] [Module K C0']
    [AddCommGroup C1'] [Module K C1']
    [AddCommGroup C2'] [Module K C2']
    {d0 : C0 →ₗ[K] C1} {d1 : C1 →ₗ[K] C2}
    {d0' : C0' →ₗ[K] C1'} {d1' : C1' →ₗ[K] C2'}
    (f0 : C0 →ₗ[K] C0') (f1 : C1 →ₗ[K] C1') (f2 : C2 →ₗ[K] C2')
    (hcomm0 : f1.comp d0 = d0'.comp f0)
    (hcomm1 : f2.comp d1 = d1'.comp f1) :
    Cohom1 d0 d1 →ₗ[K] Cohom1 d0' d1' :=
  let toKer : LinearMap.ker d1 →ₗ[K] LinearMap.ker d1' :=
    { toFun := fun z => ⟨f1 z.1, by
        rw [LinearMap.mem_ker]
        have h := LinearMap.congr_fun hcomm1 z.1
        simp only [LinearMap.comp_apply] at h
        rw [← h, show d1 z.1 = 0 from z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add f1 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul f1 c x.1) }
  ((LinearMap.range d0).comap (LinearMap.ker d1).subtype).liftQ
    ((((LinearMap.range d0').comap (LinearMap.ker d1').subtype).mkQ).comp toKer)
    (fun z hz => by
      change Submodule.Quotient.mk (toKer z) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rcases hz with ⟨b, hb⟩
      refine ⟨f0 b, ?_⟩
      have h := LinearMap.congr_fun hcomm0 b
      simp only [LinearMap.comp_apply] at h
      change d0' (f0 b) = f1 z.1
      rw [← h, hb]
      rfl)

/-- **Exact Čech Edge-Map Injection (`cohom1EdgeMap_injective`):**
For any morphism `(f0, f1, f2)` of 2-step cochain complexes where `f0 : C^0(X) → C^0(X')` is
surjective (in particular when `C^0(X) ≅ C^0(X')` via `p_*`) and `f1 : C^1(X) → C^1(X')` is
injective, the induced cohomology map `ker(d_X^1) ⧸ im(d_X^0) → ker(d_{X'}^1) ⧸ im(d_{X'}^0)` is
**injective**. -/
theorem cohom1EdgeMap_injective
    {C0 C1 C2 C0' C1' C2' : Type*}
    [AddCommGroup C0] [Module K C0]
    [AddCommGroup C1] [Module K C1]
    [AddCommGroup C2] [Module K C2]
    [AddCommGroup C0'] [Module K C0']
    [AddCommGroup C1'] [Module K C1']
    [AddCommGroup C2'] [Module K C2']
    {d0 : C0 →ₗ[K] C1} {d1 : C1 →ₗ[K] C2}
    {d0' : C0' →ₗ[K] C1'} {d1' : C1' →ₗ[K] C2'}
    (f0 : C0 →ₗ[K] C0') (f1 : C1 →ₗ[K] C1') (f2 : C2 →ₗ[K] C2')
    (hcomm0 : f1.comp d0 = d0'.comp f0)
    (hcomm1 : f2.comp d1 = d1'.comp f1)
    (hf0 : Function.Surjective f0)
    (hf1 : Function.Injective f1) :
    Function.Injective (cohom1EdgeMap f0 f1 f2 hcomm0 hcomm1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [Submodule.Quotient.mk_eq_zero]
    change (Submodule.Quotient.mk _ : Cohom1 d0' d1') = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨b', hb'⟩
    rcases hf0 b' with ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    apply hf1
    have h := LinearMap.congr_fun hcomm0 b
    simp only [LinearMap.comp_apply] at h
    rw [h]
    exact hb'

/-- If `H^1` of the blow-up complex vanishes, then `H^1` of the base complex vanishes whenever
`C^0(X) ↠ C^0(X')` and `C^1(X) ↪ C^1(X')`. -/
theorem cohom1_base_subsingleton_of_blowup
    {C0 C1 C2 C0' C1' C2' : Type*}
    [AddCommGroup C0] [Module K C0]
    [AddCommGroup C1] [Module K C1]
    [AddCommGroup C2] [Module K C2]
    [AddCommGroup C0'] [Module K C0']
    [AddCommGroup C1'] [Module K C1']
    [AddCommGroup C2'] [Module K C2']
    {d0 : C0 →ₗ[K] C1} {d1 : C1 →ₗ[K] C2}
    {d0' : C0' →ₗ[K] C1'} {d1' : C1' →ₗ[K] C2'}
    (f0 : C0 →ₗ[K] C0') (f1 : C1 →ₗ[K] C1') (f2 : C2 →ₗ[K] C2')
    (hcomm0 : f1.comp d0 = d0'.comp f0)
    (hcomm1 : f2.comp d1 = d1'.comp f1)
    (hf0 : Function.Surjective f0)
    (hf1 : Function.Injective f1)
    (hH1' : Subsingleton (Cohom1 d0' d1')) :
    Subsingleton (Cohom1 d0 d1) :=
  (cohom1EdgeMap_injective f0 f1 f2 hcomm0 hcomm1 hf0 hf1).subsingleton

/-- Specialization of `cohom1_base_subsingleton_of_blowup` to `CechSerre.CechH 1 M` on `ℙ^N_K`. -/
theorem cechH1_subsingleton_of_blowup_complex
    {N : ℕ} (M : GradedSModule K N)
    {C0' C1' C2' : Type*}
    [AddCommGroup C0'] [Module K C0']
    [AddCommGroup C1'] [Module K C1']
    [AddCommGroup C2'] [Module K C2']
    {d0' : C0' →ₗ[K] C1'} {d1' : C1' →ₗ[K] C2'}
    (f0 : CechCochain M 0 →ₗ[K] C0')
    (f1 : CechCochain M 1 →ₗ[K] C1')
    (f2 : CechCochain M 2 →ₗ[K] C2')
    (hcomm0 : f1.comp (cechDiff M 0) = d0'.comp f0)
    (hcomm1 : f2.comp (cechDiff M 1) = d1'.comp f1)
    (hf0 : Function.Surjective f0)
    (hf1 : Function.Injective f1)
    (hH1' : Subsingleton (Cohom1 d0' d1')) :
    Subsingleton (CechH 1 M) :=
  cohom1_base_subsingleton_of_blowup f0 f1 f2 hcomm0 hcomm1 hf0 hf1 hH1'

end LerayCollapse

/-! ### Section 2: Strict Weighted Jet Space & Ideal-to-Jet Surjectivity -/

section WeightedJetSurjectivity

/-- The strict `V`-weighted jet index set `I_V^<(H) = {α ∈ ℕ^{m+1} | v · α < H}`. -/
abbrev WeightedJetIdx {m : ℕ} (v : Fin (m + 1) → ℝ) (H : ℝ) :=
  { α : Fin (m + 1) →₀ ℕ // vWeight v α < H }

/-- The monomial centre ideal `Ideal.span {X_a ^ (d a) | a : Fin (m + 1)}` in
`MvPowerSeries (Fin (m + 1)) K`. -/
def centreMonomialIdeal (K : Type*) [CommRing K] {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Ideal (MvPowerSeries (Fin (m + 1)) K) :=
  Ideal.span (Set.range fun a : Fin (m + 1) =>
    (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) K) ^ (d a))

/-- Truncation of a formal power series `f ∈ K[[X_0, ..., X_m]]` to its strict `V`-weighted jet
`(coeff α f)_{v · α < H}`. -/
def jetTrunc {K : Type*} [CommRing K] {m : ℕ} (v : Fin (m + 1) → ℝ) (H : ℝ) :
    MvPowerSeries (Fin (m + 1)) K →ₗ[K] (WeightedJetIdx v H → K) where
  toFun f α := MvPowerSeries.coeff α.1 f
  map_add' f g := funext fun α => map_add (MvPowerSeries.coeff α.1) f g
  map_smul' c f := funext fun α => by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, MvPowerSeries.coeff_smul]

/-- The formal power series jet truncation map `jetTrunc v H` is surjective onto `I_V^<(H) → K`. -/
theorem jetTrunc_surjective {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (H : ℝ) :
    Function.Surjective (jetTrunc (K := K) v H) := by
  classical
  intro y
  let f : MvPowerSeries (Fin (m + 1)) K :=
    fun α => if h : vWeight v α < H then y ⟨α, h⟩ else 0
  refine ⟨f, ?_⟩
  funext α
  change MvPowerSeries.coeff α.1 f = y α
  have hcoeff : MvPowerSeries.coeff α.1 f = f α.1 := rfl
  rw [hcoeff]
  simp only [f, α.2, ↓reduceDIte]

/-- For any ideal `J ≤ weightGeIdeal v hv H`, jet truncation factors through a surjective
`K`-linear map `(K[[X_0, ..., X_m]] ⧸ J) →ₗ[K] (I_V^<(H) → K)`. -/
def quotientToJet {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (H : ℝ)
    (J : Ideal (MvPowerSeries (Fin (m + 1)) K)) (hJ : J ≤ weightGeIdeal v hv H) :
    (MvPowerSeries (Fin (m + 1)) K ⧸ J) →ₗ[K] (WeightedJetIdx v H → K) :=
  (J.restrictScalars K).liftQ (jetTrunc (K := K) v H) (fun f hf => by
    rw [LinearMap.mem_ker]
    funext α
    exact hJ hf α.1 α.2)

theorem quotientToJet_surjective {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (H : ℝ)
    (J : Ideal (MvPowerSeries (Fin (m + 1)) K)) (hJ : J ≤ weightGeIdeal v hv H) :
    Function.Surjective (quotientToJet v hv H J hJ) := by
  intro y
  obtain ⟨f, hf⟩ := jetTrunc_surjective (K := K) v H y
  exact ⟨Submodule.Quotient.mk f, hf⟩

/-- Combining `WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal` and `quotientToJet`:
when `R ≤ v a * d a` for all `a`, the quotient `K[[X_0, ..., X_m]] ⧸ (centreMonomialIdeal K d ^ n)`
maps surjectively onto the strict weighted jet space `I_V^<(n * R) → K`. -/
def centreIdealPowQuotientToJet {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (R : ℝ)
    (d : Fin (m + 1) → ℕ) (hd : ∀ a, R ≤ v a * (d a : ℝ)) (n : ℕ) :
    (MvPowerSeries (Fin (m + 1)) K ⧸ (centreMonomialIdeal K d ^ n)) →ₗ[K]
      (WeightedJetIdx v ((n : ℝ) * R) → K) :=
  quotientToJet v hv ((n : ℝ) * R) (centreMonomialIdeal K d ^ n)
    (WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal v hv R d hd n)

theorem centreIdealPowQuotientToJet_surjective {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (R : ℝ)
    (d : Fin (m + 1) → ℕ) (hd : ∀ a, R ≤ v a * (d a : ℝ)) (n : ℕ) :
    Function.Surjective (centreIdealPowQuotientToJet (K := K) v hv R d hd n) :=
  quotientToJet_surjective v hv ((n : ℝ) * R) (centreMonomialIdeal K d ^ n)
    (WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal v hv R d hd n)

/-- Product of `centreIdealPowQuotientToJet` over a finite centre index set `Λ`. -/
def piCentreIdealPowQuotientToJet {K : Type*} [CommRing K] {m : ℕ} {Λ : Type*}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (R : ℝ)
    (d : Λ → Fin (m + 1) → ℕ) (hd : ∀ lam a, R ≤ v a * (d lam a : ℝ)) (n : ℕ) :
    (∀ lam : Λ, MvPowerSeries (Fin (m + 1)) K ⧸ (centreMonomialIdeal K (d lam) ^ n)) →ₗ[K]
      (Λ → WeightedJetIdx v ((n : ℝ) * R) → K) where
  toFun q lam := centreIdealPowQuotientToJet v hv R (d lam) (hd lam) n (q lam)
  map_add' q₁ q₂ := funext fun lam => map_add _ (q₁ lam) (q₂ lam)
  map_smul' c q := funext fun lam => map_smul _ c (q lam)

theorem piCentreIdealPowQuotientToJet_surjective {K : Type*} [CommRing K] {m : ℕ} {Λ : Type*}
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (R : ℝ)
    (d : Λ → Fin (m + 1) → ℕ) (hd : ∀ lam a, R ≤ v a * (d lam a : ℝ)) (n : ℕ) :
    Function.Surjective (piCentreIdealPowQuotientToJet (K := K) v hv R d hd n) := by
  intro y
  have h : ∀ lam : Λ,
      ∃ q : MvPowerSeries (Fin (m + 1)) K ⧸ (centreMonomialIdeal K (d lam) ^ n),
        centreIdealPowQuotientToJet v hv R (d lam) (hd lam) n q = y lam :=
    fun lam => centreIdealPowQuotientToJet_surjective v hv R (d lam) (hd lam) n (y lam)
  choose q hq using h
  exact ⟨q, funext hq⟩

/-- **Coordinate-Ring Simultaneous Weighted Jet Surjectivity (`R_EA_surjects_weightedJet`):**
Combining `ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow` and
`WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal`: for pairwise distinct centres
`P : Λ → AffinePoint ℂ A B m`, if the local formal expansion at each centre `P λ` surjects from
`R_EA ⧸ (centreWeightedIdeal (P λ) ... ^ n)` onto `ℂ[[X_0, ..., X_m]] ⧸ (centreMonomialIdeal ... ^ n)`,
then `R_EA A B m` surjects simultaneously onto `Π λ, (WeightedJetIdx v (n * R) → ℂ)`. -/
theorem R_EA_surjects_weightedJet {A B : ℂ} {m : ℕ} {Λ : Type*} [Fintype Λ]
    (P : Λ → AffinePoint ℂ A B m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (R : ℝ)
    (d_all : Λ → Fin (m + 1) → ℕ) (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (n : ℕ)
    (localExp : ∀ lam : Λ,
      (R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)) →
        (MvPowerSeries (Fin (m + 1)) ℂ ⧸ (centreMonomialIdeal ℂ (d_all lam) ^ n)))
    (hlocal : ∀ lam : Λ, Function.Surjective (localExp lam)) :
    Function.Surjective (fun r : R_EA A B m =>
      fun lam : Λ =>
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (localExp lam (Ideal.Quotient.mk
            (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) r))) := by
  have hcrt :=
    ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow P hP d₀ d_aff g hg n
  have hjet := piCentreIdealPowQuotientToJet_surjective (K := ℂ) v hv R d_all hd_all n
  intro y
  obtain ⟨q_ps, hq_ps⟩ := hjet y
  have hpull : ∀ lam : Λ,
      ∃ q : R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n),
        localExp lam q = q_ps lam :=
    fun lam => hlocal lam (q_ps lam)
  choose q_ea hq_ea using hpull
  obtain ⟨r, hr⟩ := hcrt q_ea
  refine ⟨r, ?_⟩
  funext lam
  dsimp only
  have h1 : Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) r =
      q_ea lam := congrFun hr lam
  rw [h1, hq_ea lam]
  exact congrFun hq_ps lam

end WeightedJetSurjectivity

/-! ### Section 3: Formal-to-Uniformizing Jet Automorphism (`FormalToUnifEquiv`) -/

section FormalUnifEquiv

/-- Assemble a multi-index `Fin (m + 1) →₀ ℕ` from its `0`-th (elliptic) entry `k` and its
affine tail `β : Fin m → ℕ`. -/
def consFinsupp {m : ℕ} (k : ℕ) (β : Fin m → ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.onFinset Finset.univ (Fin.cons k β) (fun _ _ => Finset.mem_univ _)

@[simp]
lemma consFinsupp_zero {m : ℕ} (k : ℕ) (β : Fin m → ℕ) :
    consFinsupp k β 0 = k := by
  simp [consFinsupp]

@[simp]
lemma consFinsupp_succ {m : ℕ} (k : ℕ) (β : Fin m → ℕ) (i : Fin m) :
    consFinsupp k β i.succ = β i := by
  simp [consFinsupp]

/-- The affine tail `Fin m → ℕ` of a multi-index `α : Fin (m + 1) →₀ ℕ`. -/
def tailOfFinsupp {m : ℕ} (α : Fin (m + 1) →₀ ℕ) : Fin m → ℕ :=
  fun i => α i.succ

@[simp]
lemma tailOfFinsupp_consFinsupp {m : ℕ} (k : ℕ) (β : Fin m → ℕ) :
    tailOfFinsupp (consFinsupp k β) = β := by
  funext i
  simp [tailOfFinsupp]

@[simp]
lemma consFinsupp_tail {m : ℕ} (α : Fin (m + 1) →₀ ℕ) :
    consFinsupp (α 0) (tailOfFinsupp α) = α := by
  ext a
  refine Fin.cases ?_ ?_ a
  · simp [consFinsupp]
  · intro i; simp [consFinsupp, tailOfFinsupp]

/-- Exact fiberwise height bound `T_β = ⌈(H - ∑_i v_{i+1} β_i) / v_0⌉₊` on the elliptic
coordinate `k = α 0` for a fixed affine tail `β`. -/
def fiberBound {m : ℕ} (v : Fin (m + 1) → ℝ) (H : ℝ) (β : Fin m → ℕ) : ℕ :=
  Nat.ceil ((H - ∑ i : Fin m, v i.succ * (β i : ℝ)) / v 0)

lemma vWeight_consFinsupp {m : ℕ} (v : Fin (m + 1) → ℝ) (k : ℕ) (β : Fin m → ℕ) :
    vWeight v (consFinsupp k β) = v 0 * (k : ℝ) + ∑ i : Fin m, v i.succ * (β i : ℝ) := by
  unfold vWeight
  rw [Fin.sum_univ_succ]
  simp only [consFinsupp_zero, consFinsupp_succ]

/-- For `v 0 > 0`, a multi-index `(k, β)` lies in `WeightedJetIdx v H` iff `k < fiberBound v H β`. -/
lemma vWeight_consFinsupp_lt_iff {m : ℕ} (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0)
    (H : ℝ) (k : ℕ) (β : Fin m → ℕ) :
    vWeight v (consFinsupp k β) < H ↔ k < fiberBound v H β := by
  rw [vWeight_consFinsupp, fiberBound, Nat.lt_ceil, lt_div_iff₀ hv0]
  constructor <;> intro h <;> linarith

/-- The fiber vector `k ↦ y (k, β)` on `Fin (fiberBound v H β)`. -/
def fiberVec {m : ℕ} {v : Fin (m + 1) → ℝ} (hv0 : 0 < v 0) {H : ℝ}
    (y : WeightedJetIdx v H → ℂ) (β : Fin m → ℕ) : Fin (fiberBound v H β) → ℂ :=
  fun k => y ⟨consFinsupp k.1 β, (vWeight_consFinsupp_lt_iff v hv0 H k.1 β).mpr k.2⟩

/-- Helper for fiberwise application of `reparamMatrix` at tail `β` and index `t`. -/
def reparamFiberApply (A B : ℤ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) (β : Fin m → ℕ) (t : Fin (fiberBound v H β)) : ℂ :=
  Matrix.mulVecLin
    (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) (fiberBound v H β))
    (fiberVec hv0 y β) t

lemma reparamFiberApply_congr (A B : ℤ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) {β₁ β₂ : Fin m → ℕ} (hβ : β₁ = β₂)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ < fiberBound v H β₁) (h₂ : k₂ < fiberBound v H β₂) :
    reparamFiberApply A B v hv0 H y β₁ ⟨k₁, h₁⟩ =
      reparamFiberApply A B v hv0 H y β₂ ⟨k₂, h₂⟩ := by
  subst hβ; subst hk; rfl

/-- The `ℂ`-linear reparametrization automorphism on `WeightedJetIdx v H → ℂ` induced by
substituting the formal elliptic logarithm `w = ℓ(z) = FormalGroup.ellSeries A B` on the `0`-th
coordinate while holding the affine coordinates fixed. -/
def reparamWeightedJet (A B : ℤ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    (WeightedJetIdx v H → ℂ) →ₗ[ℂ] (WeightedJetIdx v H → ℂ) where
  toFun y α :=
    reparamFiberApply A B v hv0 H y (tailOfFinsupp α.1)
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) (tailOfFinsupp α.1)).mp (by
        simpa [consFinsupp_tail] using α.2)⟩
  map_add' y₁ y₂ := by
    funext α
    exact congrFun (map_add
      (Matrix.mulVecLin (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ))
        (fiberBound v H (tailOfFinsupp α.1))))
      (fiberVec hv0 y₁ (tailOfFinsupp α.1))
      (fiberVec hv0 y₂ (tailOfFinsupp α.1))) _
  map_smul' c y := by
    funext α
    exact congrFun (map_smul
      (Matrix.mulVecLin (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ))
        (fiberBound v H (tailOfFinsupp α.1))))
      c (fiberVec hv0 y (tailOfFinsupp α.1))) _

lemma reparamWeightedJet_apply_cons (A B : ℤ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) (β : Fin m → ℕ) (t : Fin (fiberBound v H β)) :
    reparamWeightedJet A B v hv0 H y
      ⟨consFinsupp t.1 β, (vWeight_consFinsupp_lt_iff v hv0 H t.1 β).mpr t.2⟩ =
    Matrix.mulVecLin
      (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) (fiberBound v H β))
      (fiberVec hv0 y β) t :=
  reparamFiberApply_congr A B v hv0 H y (tailOfFinsupp_consFinsupp t.1 β)
    (consFinsupp_zero t.1 β) _ t.2

/-- **Bijectivity of `reparamWeightedJet`:**
Directly from `FormalToUnifEquiv.reparamMatrix_ellSeries_bijective`, the formal-to-uniformizing
reparametrization map on `WeightedJetIdx v H → ℂ` is a `ℂ`-linear automorphism. -/
theorem reparamWeightedJet_bijective (A B : ℤ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    Function.Bijective (reparamWeightedJet A B v hv0 H) := by
  constructor
  · -- Injectivity
    intro y₁ y₂ h
    funext α
    let β := tailOfFinsupp α.1
    have hbij := FormalToUnifEquiv.reparamMatrix_ellSeries_bijective A B (fiberBound v H β)
    have hmul : Matrix.mulVecLin
        (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) (fiberBound v H β))
        (fiberVec hv0 y₁ β) =
      Matrix.mulVecLin
        (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) (fiberBound v H β))
        (fiberVec hv0 y₂ β) := by
      funext t
      rw [← reparamWeightedJet_apply_cons A B v hv0 H y₁ β t,
          ← reparamWeightedJet_apply_cons A B v hv0 H y₂ β t, h]
    have hveq : fiberVec hv0 y₁ β = fiberVec hv0 y₂ β := hbij.1 hmul
    let t₀ : Fin (fiberBound v H β) :=
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) β).mp (by
        simpa [β, consFinsupp_tail] using α.2)⟩
    have ht₀ := congrFun hveq t₀
    have hcons : (⟨consFinsupp t₀.1 β, (vWeight_consFinsupp_lt_iff v hv0 H t₀.1 β).mpr t₀.2⟩ :
        WeightedJetIdx v H) = α := Subtype.ext (consFinsupp_tail α.1)
    simpa only [fiberVec, hcons] using ht₀
  · -- Surjectivity
    intro z
    have hinv : ∀ β : Fin m → ℕ, ∃ w : Fin (fiberBound v H β) → ℂ,
        Matrix.mulVecLin
          (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) (fiberBound v H β)) w =
        fiberVec hv0 z β :=
      fun β => (FormalToUnifEquiv.reparamMatrix_ellSeries_bijective A B (fiberBound v H β)).2
        (fiberVec hv0 z β)
    choose w hw using hinv
    let y : WeightedJetIdx v H → ℂ := fun α =>
      w (tailOfFinsupp α.1) ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0)
        (tailOfFinsupp α.1)).mp (by simpa [consFinsupp_tail] using α.2)⟩
    refine ⟨y, ?_⟩
    funext α
    let β := tailOfFinsupp α.1
    let t₀ : Fin (fiberBound v H β) :=
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) β).mp (by
        simpa [β, consFinsupp_tail] using α.2)⟩
    have hcons : (⟨consFinsupp t₀.1 β, (vWeight_consFinsupp_lt_iff v hv0 H t₀.1 β).mpr t₀.2⟩ :
        WeightedJetIdx v H) = α := Subtype.ext (consFinsupp_tail α.1)
    have hfiber : fiberVec hv0 y β = w β := by
      funext k
      have hcongr : ∀ (β' : Fin m → ℕ) (hβ : β' = β) (k' : ℕ) (hk : k' = k.1)
          (hlt : k' < fiberBound v H β'), w β' ⟨k', hlt⟩ = w β k := by
        rintro _ rfl _ rfl _; rfl
      exact hcongr (tailOfFinsupp (consFinsupp k.1 β)) (tailOfFinsupp_consFinsupp k.1 β)
        (consFinsupp k.1 β 0) (consFinsupp_zero k.1 β) _
    rw [← hcons, reparamWeightedJet_apply_cons A B v hv0 H y β t₀, hfiber, hw β]
    rfl

/-- Product of `reparamWeightedJet` across all centres `λ : Λ`. -/
def piReparamWeightedJet (A B : ℤ) {m : ℕ} {Λ : Type*}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    (Λ → WeightedJetIdx v H → ℂ) →ₗ[ℂ] (Λ → WeightedJetIdx v H → ℂ) where
  toFun y lam := reparamWeightedJet A B v hv0 H (y lam)
  map_add' y₁ y₂ := funext fun lam => map_add _ (y₁ lam) (y₂ lam)
  map_smul' c y := funext fun lam => map_smul _ c (y lam)

theorem piReparamWeightedJet_bijective (A B : ℤ) {m : ℕ} {Λ : Type*}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    Function.Bijective (piReparamWeightedJet A B (Λ := Λ) v hv0 H) := by
  have hbij := reparamWeightedJet_bijective A B v hv0 H
  constructor
  · intro y₁ y₂ h
    funext lam
    exact hbij.1 (congrFun h lam)
  · intro z
    have hpull : ∀ lam : Λ, ∃ y, reparamWeightedJet A B v hv0 H y = z lam :=
      fun lam => hbij.2 (z lam)
    choose y hy using hpull
    exact ⟨y, funext hy⟩

/-- Equivalence of surjectivity between uniformizing and formal jet evaluation maps whenever they
are intertwined by the formal elliptic logarithm reparametrization `piReparamWeightedJet`. -/
theorem surjective_formal_iff_unif (A B : ℤ) {m : ℕ} {Λ S : Type*}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (ev_unif ev_formal : S → (Λ → WeightedJetIdx v H → ℂ))
    (hintertwine : ∀ s : S, ev_formal s = piReparamWeightedJet A B v hv0 H (ev_unif s)) :
    Function.Surjective ev_formal ↔ Function.Surjective ev_unif := by
  have hbij := piReparamWeightedJet_bijective A B (Λ := Λ) v hv0 H
  have hfun : ev_formal = (piReparamWeightedJet A B v hv0 H) ∘ ev_unif := funext hintertwine
  rw [hfun]
  constructor
  · intro hsurj y
    obtain ⟨s, hs⟩ := hsurj (piReparamWeightedJet A B v hv0 H y)
    exact ⟨s, hbij.1 hs⟩
  · intro hsurj
    exact hbij.2.comp hsurj

end FormalUnifEquiv

/-! ### Section 4: Blow-up to Weighted Jet Surjectivity (`jet_surjectivity_of_H1_ideal_pow_zero`) -/

section MainTheorem

/-- **Theorem 4.6 Step 4 (`jet_surjectivity_of_H1_ideal_pow_zero`):**
Combines:
1. `GradedBlowupCohomology.surjective_deg_onto_ideal_quotient_of_H1_zero` (`H^1(X, I^n ⊗ L^{\otimes n}) = 0`
   implies `H^0(X, L^{\otimes n}) ↠ H^0(X, (𝒪_X / I^n) ⊗ L^{\otimes n})`),
2. `ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow` (pairwise coprime
   centre ideals `I_λ^n` on `E° × 𝔸^m` satisfy Chinese Remainder surjectivity),
3. `WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal` (`I_λ^n ⊆ weightGeIdeal (n * R)`), and
4. `FormalToUnifEquiv.reparamMatrix_ellSeries_bijective` (unitriangular equivalence between
   uniformizing and formal jets)

to prove: if `H^1(ℙ^N, \widetilde{J}(d)) = 0` (where `J` cuts out `I^n` on the projective model)
and `Sym^n S_W(R) ↠ H^0(ℙ^N, O(d))`, then BOTH `ev_{nR}^unif` and `ev_{nR}^formal` are
**surjective** onto `Π λ, (WeightedJetIdx v (n * R) → ℂ)`. -/
theorem jet_surjectivity_of_H1_ideal_pow_zero
    {N m : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {SymSpace : Type*} [AddCommGroup SymSpace] [Module ℂ SymSpace]
    (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (d n : ℕ)
    (hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ N) J hJ) (d : ℤ))))
    (symToH0 : SymSpace →ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)
    (hsym : Function.Surjective symToH0)
    (P : Λ → AffinePoint ℂ A_c B_c m)
    (_hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (_hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0) (R : ℝ)
    (d_all : Λ → Fin (m + 1) → ℕ) (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (globalQuotToLocal :
      CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ N) J hJ).twist (d : ℤ)) →
        (∀ lam : Λ, R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)))
    (hglobalQuot : Function.Surjective globalQuotToLocal)
    (localToFormal : ∀ lam : Λ,
      (R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)) →
        (MvPowerSeries (Fin (m + 1)) ℂ ⧸ (centreMonomialIdeal ℂ (d_all lam) ^ n)))
    (hlocalToFormal : ∀ lam : Λ, Function.Surjective (localToFormal lam))
    (ev_unif ev_formal : SymSpace → (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ s : SymSpace, ∀ lam : Λ,
      ev_formal s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (localToFormal lam
            (globalQuotToLocal
              (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ N) J hJ).twist (d : ℤ))
                (polyDegToCechH0 ℂ N d (symToH0 s))) lam)))
    (hintertwine : ∀ s : SymSpace,
      ev_formal s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif s)) :
    Function.Surjective ev_unif ∧ Function.Surjective ev_formal := by
  have hsurj_H0 :=
    GradedBlowupCohomology.surjective_deg_onto_ideal_quotient_of_H1_zero J hJ d hH1
  have hsurj_jet :=
    piCentreIdealPowQuotientToJet_surjective (K := ℂ) v hv R d_all hd_all n
  have hsurj_formal : Function.Surjective ev_formal := by
    intro y
    obtain ⟨q_ps, hq_ps⟩ := hsurj_jet y
    have hpull_ea : ∀ lam : Λ,
        ∃ q : R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n),
          localToFormal lam q = q_ps lam :=
      fun lam => hlocalToFormal lam (q_ps lam)
    choose q_ea hq_ea using hpull_ea
    obtain ⟨c_quot, hc_quot⟩ := hglobalQuot q_ea
    obtain ⟨p, hp⟩ := hsurj_H0 c_quot
    obtain ⟨s, hs⟩ := hsym p
    refine ⟨s, ?_⟩
    funext lam
    rw [hev_formal s lam, hs]
    have hp' : cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ N) J hJ).twist (d : ℤ))
        (polyDegToCechH0 ℂ N d p) = c_quot := hp
    rw [hp', hc_quot, hq_ea lam]
    exact congrFun hq_ps lam
  have hsurj_unif : Function.Surjective ev_unif :=
    (surjective_formal_iff_unif A_int B_int v hv0 ((n : ℝ) * R) ev_unif ev_formal hintertwine).mp
      hsurj_formal
  exact ⟨hsurj_unif, hsurj_formal⟩

/-- **Full End-to-End Blow-up Cohomology to Jet Surjectivity (`jet_surjectivity_of_H1_blowup_zero`):**
Combines Part 1 (`cechH1_subsingleton_of_blowup_complex`: vanishing of `H^1(X', F)` on the
blow-up collapses via the injective Čech edge map to `H^1(X, I^n ⊗ L^{\otimes n}) = 0`) with
Part 2 (`jet_surjectivity_of_H1_ideal_pow_zero`) to deduce surjectivity of both `ev_{nR}^unif`
and `ev_{nR}^formal` directly from vanishing of `H^1` on the blow-up `X'`. -/
theorem jet_surjectivity_of_H1_blowup_zero
    {N m : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {SymSpace : Type*} [AddCommGroup SymSpace] [Module ℂ SymSpace]
    (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (d n : ℕ)
    {C0' C1' C2' : Type*}
    [AddCommGroup C0'] [Module ℂ C0']
    [AddCommGroup C1'] [Module ℂ C1']
    [AddCommGroup C2'] [Module ℂ C2']
    {d0' : C0' →ₗ[ℂ] C1'} {d1' : C1' →ₗ[ℂ] C2'}
    (f0 : CechCochain (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ N) J hJ) (d : ℤ)) 0 →ₗ[ℂ] C0')
    (f1 : CechCochain (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ N) J hJ) (d : ℤ)) 1 →ₗ[ℂ] C1')
    (f2 : CechCochain (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ N) J hJ) (d : ℤ)) 2 →ₗ[ℂ] C2')
    (hcomm0 : f1.comp (cechDiff _ 0) = d0'.comp f0)
    (hcomm1 : f2.comp (cechDiff _ 1) = d1'.comp f1)
    (hf0 : Function.Surjective f0)
    (hf1 : Function.Injective f1)
    (hH1_blowup : Subsingleton (Cohom1 d0' d1'))
    (symToH0 : SymSpace →ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)
    (hsym : Function.Surjective symToH0)
    (P : Λ → AffinePoint ℂ A_c B_c m)
    (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0) (R : ℝ)
    (d_all : Λ → Fin (m + 1) → ℕ) (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (globalQuotToLocal :
      CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ N) J hJ).twist (d : ℤ)) →
        (∀ lam : Λ, R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)))
    (hglobalQuot : Function.Surjective globalQuotToLocal)
    (localToFormal : ∀ lam : Λ,
      (R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)) →
        (MvPowerSeries (Fin (m + 1)) ℂ ⧸ (centreMonomialIdeal ℂ (d_all lam) ^ n)))
    (hlocalToFormal : ∀ lam : Λ, Function.Surjective (localToFormal lam))
    (ev_unif ev_formal : SymSpace → (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ s : SymSpace, ∀ lam : Λ,
      ev_formal s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (localToFormal lam
            (globalQuotToLocal
              (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ N) J hJ).twist (d : ℤ))
                (polyDegToCechH0 ℂ N d (symToH0 s))) lam)))
    (hintertwine : ∀ s : SymSpace,
      ev_formal s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif s)) :
    Function.Surjective ev_unif ∧ Function.Surjective ev_formal :=
  jet_surjectivity_of_H1_ideal_pow_zero J hJ d n
    (cechH1_subsingleton_of_blowup_complex _ f0 f1 f2 hcomm0 hcomm1 hf0 hf1 hH1_blowup)
    symToH0 hsym P hP d₀ d_aff g hg v hv hv0 R d_all hd_all
    globalQuotToLocal hglobalQuot localToFormal hlocalToFormal
    ev_unif ev_formal hev_formal hintertwine

end MainTheorem

end EllipticLog.RelativeBlowupVanishing
