import EllipticLog.ProjectiveEmbedding
import EllipticLog.ReesBlowup
import EllipticLog.GradedBlowupCohomology
import EllipticLog.NefAmpleCore
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.RelativeBlowupVanishing
import EllipticLog.CechSerreVanishing
import EllipticLog.EllipticCurveInequality
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Concrete Projective Model, Local-to-Formal Expansion, and Blow-up Jet Surjectivity

This module formalizes the concrete projective model of `E° × 𝔸^m`, the concrete formal power
series expansion around each non-2-torsion centre `P_λ`, the affine-chart global-to-local
restriction map on `D_+(X_0)` (with surjectivity proved directly from the Chinese Remainder Theorem),
and the end-to-end Serre-vanishing-to-jet-surjectivity theorem on `polarSectionSubmodule`:

1. **Concrete Projective Embedding of `E° × 𝔸^m` (`ConcreteProjectiveModel`):**
   - Enumerates the finite basis `polarSectionIndexSet w₀ w hw R` of
     `polarSectionSubmodule A B w₀ hw₀.le w R` (of size `N + 1`, with index `0` sent to the
     constant section `1`), defining the concrete evaluation `ℂ`-algebra homomorphism
     `φ_R : PolyRing ℂ N →ₐ[ℂ] R_EA A B m` with `φ_R (X 0) = 1`.
   - Proves `phi_homogeneous_mem_polarSectionSubmodule`: `φ_R` maps
     `MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ n` into
     `polarSectionSubmodule A B w₀ hw₀.le w ((n : ℝ) * R)` via
     `ProjectiveEmbedding.symPow_mem_polarSectionSpace`.
   - Defines the concrete homogeneous ideal `concreteCentreIdeal` of homogeneous polynomials whose
     `φ_R`-image lies in `⨅ λ, I_λ ^ n` (`= ∏ λ, I_λ ^ n` by
     `ProjectiveEmbedding.centreWeightedIdeal_pairwise_coprime`), and proves
     `concreteCentreIdeal_isGradedSubmodule`.

2. **Concrete Local-to-Formal Surjectivity (`concrete_localToFormal_surjective`):**
   - Constructs the concrete ring homomorphism
     `formalExpand P hy₀ g : R_EA A B m →+* MvPowerSeries (Fin (m + 1)) ℂ` expanding
     `(x, y, X_1, ..., X_m)` around `P` (`x - x₀ ↦ X_0`, `y - y₀` via the recursive formal square
     root of `(x₀ + X_0)^3 + A (x₀ + X_0) + B` when `y₀ ≠ 0`, and
     `X_i - c_i - g_i(x - x₀) ↦ X_{i.succ}`).
   - Proves `formalExpand_centreWeightedIdeal_pow_le`: `centreWeightedIdeal P d₀ d_aff g ^ n` maps
     into `centreMonomialIdeal ℂ d_all ^ n`, and proves the induced quotient map
     `concreteLocalToFormal` is surjective (`concrete_localToFormal_surjective`).

3. **Concrete Jet Surjectivity from Blow-up `H^1 = 0` (`concrete_jet_surjectivity_of_H1_zero`):**
   - Constructs `globalQuotToLocal` on the affine chart `D_+(X_0)` (`vertexSimplex 0`) and proves
     `globalQuotToLocal_surjective` directly from `ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow`
     and finite-dimensionality of `R_EA ⧸ I_λ ^ n`.
   - Combines Parts 1–2 with `RelativeBlowupVanishing.jet_surjectivity_of_H1_ideal_pow_zero` to prove
     that whenever `Subsingleton (CechH 1 (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J_n hJ_n) (n : ℤ)))`,
     BOTH `ev_unif` and `ev_formal` are surjective on
     `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`.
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
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.EllipticCurveInequality
open EllipticLog.SimplexAsymptotics

namespace EllipticLog.ConcreteBlowupAmpleness

/-! ### Section 1: Concrete Projective Model of `E° × 𝔸^m` -/

section ConcreteProjectiveModel

/-- The constant index `⟨fun _ => 0, (0, 0)⟩` lies in `polarSectionIndexSet w₀ w hw R` whenever
`0 < R`. -/
lemma zeroIndex_mem_polarSectionIndexSet {m : ℕ} {w₀ : ℝ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R) :
    (⟨fun _ : Fin m => 0, (0, (0 : Fin 2))⟩ : Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈
      polarSectionIndexSet w₀ w hw R := by
  unfold polarSectionIndexSet
  rw [Finset.mem_sigma]
  constructor
  · rw [mem_weightedSimplex hR.le]
    simp [hR.le]
  · rw [mem_polarBasisFinset]
    simp

/-- The polar basis element at `⟨fun _ => 0, (0, 0)⟩` is `1` in `R_EA A B m`. -/
lemma polarBasisElem_zero (A B : ℂ) {m : ℕ} :
    polarBasisElem A B (fun _ : Fin m => 0) (0, (0 : Fin 2)) = (1 : R_EA A B m) := by
  unfold polarBasisElem
  have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin m => 0) = (0 : Fin m →₀ ℕ) := by
    ext i
    rfl
  rw [h0]
  simp only [↓reduceIte, pow_zero]
  have h1 : (⟨1, 0⟩ : WeierstrassCoordRing ℂ A B) = 1 := rfl
  rw [h1, MvPolynomial.monomial_zero', map_one]

/-- Every multi-index `d : Fin (N + 1) →₀ ℕ` of degree `n` can be written as a product of `n`
factors `u (f k)`. -/
lemma exists_fin_prod_eq_finsupp_prod {N : ℕ} {R : Type*} [CommMonoid R]
    (u : Fin (N + 1) → R) :
    ∀ (n : ℕ) (d : Fin (N + 1) →₀ ℕ), d.degree = n →
      ∃ f : Fin n → Fin (N + 1), ∏ k : Fin n, u (f k) = d.prod fun j e => u j ^ e := by
  intro n
  induction n with
  | zero =>
    intro d hd
    have hd0 : d = 0 := by
      ext j
      have hsum : ∑ i : Fin (N + 1), d i = 0 := by rwa [← Finsupp.degree_eq_sum]
      exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    subst hd0
    exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    intro d hd
    have hpos : 0 < ∑ i : Fin (N + 1), d i := by
      rw [← Finsupp.degree_eq_sum, hd]
      omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    let d' : Fin (N + 1) →₀ ℕ := d - Finsupp.single i 1
    have hsplit : d' + Finsupp.single i 1 = d := by
      ext j
      simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hji]
        omega
    have hsingle_deg : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = 1 := by
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne hji
      · intro h; exact absurd (Finset.mem_univ i) h
    have hd'_deg : d'.degree = n := by
      have hsum : d'.degree + (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = d.degree := by
        rw [← hsplit, map_add]
      omega
    obtain ⟨f', hf'⟩ := ih d' hd'_deg
    refine ⟨Fin.snoc f' i, ?_⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hf', ← hsplit]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have hsing : (Finsupp.single i 1).prod (fun j e => u j ^ e) = u i := by
      simp [Finsupp.prod_single_index]
    rw [hsing]

/-- A concrete projective model of `E° × 𝔸^m` determined by a finite family
`basisSec : Fin (N + 1) → R_EA A B m` of sections in `polarSectionSubmodule A B w₀ hw₀.le w R`
with `basisSec 0 = 1`. -/
structure ConcreteProjectiveModel (A B : ℂ) (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (R : ℝ) (hR : 0 < R) where
  N : ℕ
  basisSec : Fin (N + 1) → R_EA A B m
  basisSec_zero : basisSec 0 = 1
  basisSec_mem : ∀ j : Fin (N + 1), basisSec j ∈ polarSectionSubmodule A B w₀ hw₀.le w R

/-- Canonical dimension `N = |polarSectionIndexSet w₀ w hw R| - 1`. -/
def canonicalModelDim {m : ℕ} (w₀ : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (R : ℝ) : ℕ :=
  (polarSectionIndexSet w₀ w hw R).card - 1

/-- Canonical bijection `Fin (N + 1) ≃ {s // s ∈ polarSectionIndexSet w₀ w hw R}` sending `0` to
the constant index `⟨fun _ => 0, (0, 0)⟩`. -/
def canonicalBasisEquiv {m : ℕ} {w₀ : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) :
    Fin (canonicalModelDim w₀ w hw R + 1) ≃ {s // s ∈ polarSectionIndexSet w₀ w hw R} :=
  let S := polarSectionIndexSet w₀ w hw R
  let idx0 : {s // s ∈ S} := ⟨⟨fun _ => 0, (0, 0)⟩, zeroIndex_mem_polarSectionIndexSet hw hR⟩
  have hpos : 0 < (polarSectionIndexSet w₀ w hw R).card := Finset.card_pos.mpr ⟨idx0.1, idx0.2⟩
  have hcard : Fintype.card {s // s ∈ S} = canonicalModelDim w₀ w hw R + 1 := by
    rw [Fintype.card_coe]
    change (polarSectionIndexSet w₀ w hw R).card = (polarSectionIndexSet w₀ w hw R).card - 1 + 1
    omega
  let e' : Fin (canonicalModelDim w₀ w hw R + 1) ≃ {s // s ∈ S} :=
    (Fintype.equivFinOfCardEq hcard).symm
  (Equiv.swap (0 : Fin (canonicalModelDim w₀ w hw R + 1)) (e'.symm idx0)).trans e'

lemma canonicalBasisEquiv_zero {m : ℕ} {w₀ : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) :
    (canonicalBasisEquiv (w₀ := w₀) hw hR 0).1 = ⟨fun _ : Fin m => 0, (0, (0 : Fin 2))⟩ := by
  simp [canonicalBasisEquiv]

/-- The canonical concrete projective model obtained by enumerating the finite basis
`polarSectionIndexSet w₀ w hw R` of `polarSectionSubmodule A B w₀ hw₀.le w R` so that index `0`
maps to `1`. -/
def ConcreteProjectiveModel.mkCanonical (A B : ℂ) (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (R : ℝ) (hR : 0 < R) : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR where
  N := canonicalModelDim w₀ w hw R
  basisSec := fun j =>
    polarBasisElem A B
      (canonicalBasisEquiv (w₀ := w₀) hw hR j).1.1
      (canonicalBasisEquiv (w₀ := w₀) hw hR j).1.2
  basisSec_zero := by
    have h0 := canonicalBasisEquiv_zero (w₀ := w₀) hw hR
    rw [h0]
    exact polarBasisElem_zero A B
  basisSec_mem := fun j =>
    polarBasisElem_mem_polarSectionSubmodule A B hw₀ hw hR.le
      (canonicalBasisEquiv (w₀ := w₀) hw hR j)

namespace ConcreteProjectiveModel

variable {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i}
  {R : ℝ} {hR : 0 < R}

/-- The concrete graded evaluation `ℂ`-algebra homomorphism
`φ_R : PolyRing ℂ M.N →ₐ[ℂ] R_EA A B m` sending `X_j ↦ M.basisSec j` (with `X_0 ↦ 1`). -/
def phi (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) :
    PolyRing ℂ M.N →ₐ[ℂ] R_EA A B m :=
  MvPolynomial.aeval M.basisSec

@[simp]
lemma phi_X (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) (j : Fin (M.N + 1)) :
    M.phi (MvPolynomial.X j) = M.basisSec j := by
  simp [phi]

@[simp]
lemma phi_X_zero (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) :
    M.phi (MvPolynomial.X 0) = 1 := by
  rw [phi_X, M.basisSec_zero]

lemma phi_C (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) (c : ℂ) :
    M.phi (MvPolynomial.C c) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) := by
  simp only [phi, MvPolynomial.aeval_C]
  rfl

/-- `φ_R` maps homogeneous polynomials of degree `n` into
`polarSectionSubmodule A B w₀ hw₀.le w (n * R)`, using
`ProjectiveEmbedding.symPow_mem_polarSectionSpace`. -/
theorem phi_homogeneous_mem_polarSectionSubmodule
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) (n : ℕ)
    {p : PolyRing ℂ M.N} (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n) :
    M.phi p ∈ polarSectionSubmodule A B w₀ hw₀.le w ((n : ℝ) * R) := by
  have hp_hom : p.IsHomogeneous n := hp
  have hchoose : ∀ d ∈ p.support,
      ∃ f : Fin n → Fin (M.N + 1),
        ∏ k : Fin n, M.basisSec (f k) = d.prod fun j e => M.basisSec j ^ e := by
    intro d hd
    have hdeg : d.degree = n := by
      have h1 := hp_hom (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply] at h1
      have h2 : d.sum (fun _ e => e) = n := by simpa using h1
      rw [Finsupp.degree_eq_sum]
      exact (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm.trans h2
    exact exists_fin_prod_eq_finsupp_prod M.basisSec n d hdeg
  choose f_idx hf_idx using hchoose
  have hphi_eq :
      M.phi p =
        ∑ d ∈ p.support.attach,
          MvPolynomial.C (WeierstrassCoordRing.ofBase A B (p.coeff d.1)) *
            ∏ k : Fin n, M.basisSec (f_idx d.1 d.2 k) := by
    conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, M.phi_C, hf_idx d.1 d.2]
    congr 1
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, M.phi_X]
  rw [hphi_eq]
  exact ProjectiveEmbedding.symPow_mem_polarSectionSpace
    p.support.attach hw₀.le n
    (fun d => p.coeff d.1)
    (fun d k => M.basisSec (f_idx d.1 d.2 k))
    (fun d _ k => M.basisSec_mem (f_idx d.1 d.2 k))

/-- The restricted `ℂ`-linear map `φ_R : S_n →ₗ[ℂ] polarSectionSubmodule A B w₀ hw₀.le w (n * R)`. -/
def phiHomogeneous (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR) (n : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n →ₗ[ℂ]
      polarSectionSubmodule A B w₀ hw₀.le w ((n : ℝ) * R) where
  toFun p := ⟨M.phi p.1, M.phi_homogeneous_mem_polarSectionSubmodule n p.2⟩
  map_add' p q := Subtype.ext (map_add M.phi p.1 q.1)
  map_smul' c p := Subtype.ext (map_smul M.phi c p.1)

/-- If `x`, `y`, and every `X_i` lie in the range of `M.phi`, then `M.phi` is surjective. -/
theorem phi_surjective_of_gens_mem_range
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    (hx_mem : MvPolynomial.C (WeierstrassCoordRing.xGen A B) ∈ Set.range M.phi)
    (hy_mem : MvPolynomial.C (WeierstrassCoordRing.yGen A B) ∈ Set.range M.phi)
    (hX_mem : ∀ i : Fin m, (MvPolynomial.X i : R_EA A B m) ∈ Set.range M.phi) :
    Function.Surjective M.phi := by
  have hC_poly : ∀ p : Polynomial ℂ,
      MvPolynomial.C (⟨p, 0⟩ : WeierstrassCoordRing ℂ A B) ∈ Set.range M.phi := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁⟩
      rcases ih₂ with ⟨a₂, ha₂⟩
      refine ⟨a₁ + a₂, ?_⟩
      rw [map_add, ha₁, ha₂, ← map_add]
      congr 1
      apply WeierstrassCoordRing.ext <;> simp
    | monomial k c =>
      rcases hx_mem with ⟨px, hpx⟩
      refine ⟨MvPolynomial.C c * px ^ k, ?_⟩
      rw [map_mul, M.phi_C, map_pow, hpx, ← map_pow, ← map_mul]
      congr 1
      have hxpow : ∀ t : ℕ, (WeierstrassCoordRing.xGen A B : WeierstrassCoordRing ℂ A B) ^ t =
          ⟨Polynomial.X ^ t, 0⟩ := by
        intro t
        induction t with
        | zero => apply WeierstrassCoordRing.ext <;> simp
        | succ t iht =>
          rw [pow_succ, iht]
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
      rw [hxpow k]
      apply WeierstrassCoordRing.ext
      · simp [WeierstrassCoordRing.ofBase, Polynomial.C_mul_X_pow_eq_monomial]
      · simp [WeierstrassCoordRing.ofBase]
  have hC_w : ∀ u : WeierstrassCoordRing ℂ A B, MvPolynomial.C u ∈ Set.range M.phi := by
    intro u
    rcases hC_poly u.p with ⟨ap, hap⟩
    rcases hC_poly u.q with ⟨aq, haq⟩
    rcases hy_mem with ⟨py, hpy⟩
    refine ⟨ap + aq * py, ?_⟩
    rw [map_add, map_mul, hap, haq, hpy, ← map_mul, ← map_add]
    congr 1
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
  intro f
  induction f using MvPolynomial.induction_on with
  | C u => exact hC_w u
  | add f₁ f₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, ha₁⟩
    rcases ih₂ with ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
  | mul_X f i ih =>
    rcases ih with ⟨a, ha⟩
    rcases hX_mem i with ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩

lemma mkCanonical_basisElem_mem_range (A B : ℂ) (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (R : ℝ) (hR : 0 < R)
    (d : Fin m → ℕ) (ab : ℕ × Fin 2)
    (hs : (⟨d, ab⟩ : Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R) :
    polarBasisElem A B d ab ∈ Set.range (mkCanonical A B m w₀ hw₀ w hw R hR).phi := by
  let j : Fin ((mkCanonical A B m w₀ hw₀ w hw R hR).N + 1) :=
    (canonicalBasisEquiv (w₀ := w₀) hw hR).symm ⟨⟨d, ab⟩, hs⟩
  refine ⟨MvPolynomial.X j, ?_⟩
  rw [phi_X]
  simp [mkCanonical, j]

/-- When `3 * w₀ ≤ R` and `∀ i, w i ≤ R`, the generators `x`, `y`, and `X_i` of `R_EA A B m` all
lie in the canonical basis of `S_W(R)`, so `φ_R : PolyRing ℂ N →ₐ[ℂ] R_EA A B m` is surjective. -/
theorem mkCanonical_phi_surjective (A B : ℂ) (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (R : ℝ) (hR : 0 < R) (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R) :
    Function.Surjective (mkCanonical A B m w₀ hw₀ w hw R hR).phi := by
  apply phi_surjective_of_gens_mem_range
  · have hs : (⟨fun _ : Fin m => 0, (1, (0 : Fin 2))⟩ :
        Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R := by
      unfold polarSectionIndexSet
      rw [Finset.mem_sigma]
      refine ⟨(mem_weightedSimplex hR.le _).mpr (by simp [hR.le]), mem_polarBasisFinset.mpr ?_⟩
      simp only [Fin.val_zero, mul_zero, add_zero, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
      exact Nat.le_floor (by rw [le_div_iff₀ hw₀]; norm_num; linarith)
    have hpb : polarBasisElem A B (fun _ : Fin m => 0) (1, (0 : Fin 2)) =
        MvPolynomial.C (WeierstrassCoordRing.xGen A B) := by
      unfold polarBasisElem
      have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin m => 0) = (0 : Fin m →₀ ℕ) := by
        ext i; rfl
      rw [h0, MvPolynomial.monomial_zero']
      apply congrArg MvPolynomial.C
      simp only [↓reduceIte, pow_one]
      rfl
    rw [← hpb]
    exact mkCanonical_basisElem_mem_range A B m w₀ hw₀ w hw R hR _ _ hs
  · have hs : (⟨fun _ : Fin m => 0, (0, (1 : Fin 2))⟩ :
        Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R := by
      unfold polarSectionIndexSet
      rw [Finset.mem_sigma]
      refine ⟨(mem_weightedSimplex hR.le _).mpr (by simp [hR.le]), mem_polarBasisFinset.mpr ?_⟩
      simp only [Fin.val_one, mul_zero, zero_add, mul_one, Nat.cast_zero, Finset.sum_const_zero,
        sub_zero]
      exact Nat.le_floor (by rw [le_div_iff₀ hw₀]; norm_num; linarith)
    have hpb : polarBasisElem A B (fun _ : Fin m => 0) (0, (1 : Fin 2)) =
        MvPolynomial.C (WeierstrassCoordRing.yGen A B) := by
      unfold polarBasisElem
      have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin m => 0) = (0 : Fin m →₀ ℕ) := by
        ext i; rfl
      rw [h0, MvPolynomial.monomial_zero']
      apply congrArg MvPolynomial.C
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h10, ↓reduceIte, pow_zero]
      rfl
    rw [← hpb]
    exact mkCanonical_basisElem_mem_range A B m w₀ hw₀ w hw R hR _ _ hs
  · intro i
    let d : Fin m → ℕ := fun j => if j = i then 1 else 0
    have hsum_d : ∑ j : Fin m, w j * (d j : ℝ) = w i := by
      rw [Finset.sum_eq_single i]
      · simp [d]
      · intro j _ hji; simp [d, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs : (⟨d, (0, (0 : Fin 2))⟩ :
        Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈ polarSectionIndexSet w₀ w hw R := by
      unfold polarSectionIndexSet
      rw [Finset.mem_sigma]
      refine ⟨(mem_weightedSimplex hR.le _).mpr ?_, mem_polarBasisFinset.mpr (by simp)⟩
      rw [hsum_d]
      exact hRw i
    have hpb : polarBasisElem A B d (0, (0 : Fin 2)) = (MvPolynomial.X i : R_EA A B m) := by
      unfold polarBasisElem
      have hd_eq : Finsupp.equivFunOnFinite.symm d = Finsupp.single i 1 := by
        ext j
        change d j = Finsupp.single i 1 j
        by_cases hji : j = i
        · subst hji; simp [d]
        · simp [d, hji]
      rw [hd_eq]
      simp only [↓reduceIte, pow_zero]
      rfl
    rw [← hpb]
    exact mkCanonical_basisElem_mem_range A B m w₀ hw₀ w hw R hR _ _ hs

end ConcreteProjectiveModel

/-- The homogenization of an ideal `I_target : Ideal (R_EA A B m)` along a `ℂ`-algebra
homomorphism `φ : PolyRing ℂ N →ₐ[ℂ] R_EA A B m`: the ideal of polynomials whose every
homogeneous component maps into `I_target`. -/
def homogeneousPreimageIdeal {A B : ℂ} {m N : ℕ}
    (φ : PolyRing ℂ N →ₐ[ℂ] R_EA A B m) (I_target : Ideal (R_EA A B m)) :
    Ideal (PolyRing ℂ N) where
  carrier := {p : PolyRing ℂ N | ∀ d : ℕ, φ (MvPolynomial.homogeneousComponent d p) ∈ I_target}
  zero_mem' d := by simp
  add_mem' {p q} hp hq d := by
    rw [map_add, map_add]
    exact I_target.add_mem (hp d) (hq d)
  smul_mem' a {p} hp d := by
    change φ (MvPolynomial.homogeneousComponent d (a * p)) ∈ I_target
    rw [← MvPolynomial.sum_homogeneousComponent a, Finset.sum_mul, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum, map_sum]
    apply Submodule.sum_mem
    intro j _
    have hhom :
        (MvPolynomial.homogeneousComponent i a *
          MvPolynomial.homogeneousComponent j p).IsHomogeneous (i + j) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j p)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    by_cases hij : d = i + j
    · simp only [hij, ↓reduceIte, map_mul]
      exact Ideal.mul_mem_left _ _ (hp j)
    · simp only [hij, ↓reduceIte, map_zero]
      exact I_target.zero_mem

lemma mem_homogeneousPreimageIdeal_iff {A B : ℂ} {m N : ℕ}
    (φ : PolyRing ℂ N →ₐ[ℂ] R_EA A B m) (I_target : Ideal (R_EA A B m)) (p : PolyRing ℂ N) :
    p ∈ homogeneousPreimageIdeal φ I_target ↔
      ∀ d : ℕ, φ (MvPolynomial.homogeneousComponent d p) ∈ I_target :=
  Iff.rfl

lemma mem_homogeneousPreimageIdeal_of_isHomogeneous {A B : ℂ} {m N d : ℕ}
    (φ : PolyRing ℂ N →ₐ[ℂ] R_EA A B m) (I_target : Ideal (R_EA A B m))
    {p : PolyRing ℂ N} (hp : p.IsHomogeneous d) :
    p ∈ homogeneousPreimageIdeal φ I_target ↔ φ p ∈ I_target := by
  constructor
  · intro h
    have hd := h d
    rw [MvPolynomial.homogeneousComponent_of_mem hp] at hd
    simpa using hd
  · intro h k
    rw [MvPolynomial.homogeneousComponent_of_mem hp]
    split_ifs
    · exact h
    · simp

/-- `homogeneousPreimageIdeal φ I_target` is a graded submodule (homogeneous ideal) of
`GradedSModule.polyModule ℂ N`. -/
theorem homogeneousPreimageIdeal_isGradedSubmodule {A B : ℂ} {m N : ℕ}
    (φ : PolyRing ℂ N →ₐ[ℂ] R_EA A B m) (I_target : Ideal (R_EA A B m)) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ N) (homogeneousPreimageIdeal φ I_target) := by
  intro d p hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈
    homogeneousPreimageIdeal φ I_target
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    rw [mem_homogeneousPreimageIdeal_of_isHomogeneous φ I_target
      (MvPolynomial.homogeneousComponent_isHomogeneous d.toNat p)]
    exact hp d.toNat
  · simp only [hd, ↓reduceIte]
    exact (homogeneousPreimageIdeal φ I_target).zero_mem

/-- For pairwise distinct centres `P : Λ → AffinePoint ℂ A B m`, the product of the `n`-th powers
of the weighted centre ideals equals their intersection (by
`ProjectiveEmbedding.centreWeightedIdeal_pairwise_coprime`). -/
theorem prod_centreWeightedIdeal_pow_eq_iInf {A B : ℂ} {m : ℕ} {Λ : Type*} [Fintype Λ]
    (P : Λ → AffinePoint ℂ A B m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    (∏ lam : Λ, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) =
      (⨅ lam : Λ, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) := by
  have hcop := ProjectiveEmbedding.centreWeightedIdeal_pairwise_coprime P hP d₀ d_aff g hg n
  have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (s := (Finset.univ : Finset Λ))
    (J := fun lam => centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)
    (fun i _ j _ hij => hcop hij)
  simpa using h

/-- The concrete homogeneous ideal `J_n ⊆ PolyRing ℂ M.N` of homogeneous polynomials whose
`M.phi`-image lies in `⨅ lam, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n`. -/
def concreteCentreIdeal {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ) :
    Ideal (PolyRing ℂ M.N) :=
  homogeneousPreimageIdeal M.phi
    (⨅ lam : Λ, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)

theorem concreteCentreIdeal_isGradedSubmodule {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ M.N)
      (concreteCentreIdeal M P d₀ d_aff g n) :=
  homogeneousPreimageIdeal_isGradedSubmodule M.phi _

end ConcreteProjectiveModel

/-! ### Section 2: Concrete Local-to-Formal Expansion and Surjectivity -/

section ConcreteLocalToFormal

/-- The shifted cubic `Q(T) = (3 x₀² + A) T + 3 x₀ T² + T³` satisfying
`y₀² + Q(T) = (x₀ + T)³ + A (x₀ + T) + B`. -/
def shiftedCubicCoeff (A x₀ : ℂ) : ℕ → ℂ
  | 1 => 3 * x₀ ^ 2 + A
  | 2 => 3 * x₀
  | 3 => 1
  | _ => 0

/-- Recursive coefficients of the formal square root `Y(T) = y₀ + ∑_{n ≥ 1} a_n T^n` of
`(x₀ + T)³ + A (x₀ + T) + B` when `y₀ ≠ 0`. -/
def ySeriesCoeff (A x₀ y₀ : ℂ) : ℕ → ℂ
  | 0 => y₀
  | n + 1 =>
    (2 * y₀)⁻¹ *
      (shiftedCubicCoeff A x₀ (n + 1) -
        ∑ k : Fin n, ySeriesCoeff A x₀ y₀ (k.1 + 1) * ySeriesCoeff A x₀ y₀ (n - k.1))
termination_by n => n
decreasing_by
  · omega
  · omega

lemma ySeriesCoeff_zero (A x₀ y₀ : ℂ) : ySeriesCoeff A x₀ y₀ 0 = y₀ := by
  rw [ySeriesCoeff]

lemma ySeriesCoeff_succ (A x₀ y₀ : ℂ) (n : ℕ) :
    ySeriesCoeff A x₀ y₀ (n + 1) =
      (2 * y₀)⁻¹ *
        (shiftedCubicCoeff A x₀ (n + 1) -
          ∑ k : Fin n, ySeriesCoeff A x₀ y₀ (k.1 + 1) * ySeriesCoeff A x₀ y₀ (n - k.1)) := by
  rw [ySeriesCoeff]

/-- The univariate formal power series `Y(T) = ∑ a_n T^n ∈ ℂ[[T]]` solving the shifted Weierstrass
equation `Y(T)² = (x₀ + T)³ + A (x₀ + T) + B` with `Y(0) = y₀`. -/
def yPowerSeries (A x₀ y₀ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (ySeriesCoeff A x₀ y₀)

@[simp]
lemma coeff_yPowerSeries (A x₀ y₀ : ℂ) (n : ℕ) :
    PowerSeries.coeff n (yPowerSeries A x₀ y₀) = ySeriesCoeff A x₀ y₀ n :=
  PowerSeries.coeff_mk n _

lemma yPowerSeries_sq (A B x₀ y₀ : ℂ) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (hy₀ : y₀ ≠ 0) :
    yPowerSeries A x₀ y₀ ^ 2 =
      (PowerSeries.C x₀ + PowerSeries.X) ^ 3 +
        PowerSeries.C A * (PowerSeries.C x₀ + PowerSeries.X) + PowerSeries.C B := by
  have h2y : (2 : ℂ) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀
  ext n
  rw [sq, PowerSeries.coeff_mul]
  have hrhs_eq :
      (PowerSeries.C x₀ + PowerSeries.X) ^ 3 +
          PowerSeries.C A * (PowerSeries.C x₀ + PowerSeries.X) + PowerSeries.C B =
        PowerSeries.C (y₀ ^ 2) +
          PowerSeries.C (3 * x₀ ^ 2 + A) * PowerSeries.X +
          PowerSeries.C (3 * x₀) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3 := by
    have hc : PowerSeries.C (y₀ ^ 2) =
        PowerSeries.C (x₀ ^ 3 + A * x₀ + B) := congrArg PowerSeries.C hcurve
    rw [hc]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs_eq]
  cases n with
  | zero =>
    simp [ySeriesCoeff_zero, sq]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (yPowerSeries A x₀ y₀) *
        PowerSeries.coeff j (yPowerSeries A x₀ y₀)) (m + 1)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [coeff_yPowerSeries, ySeriesCoeff_zero, Nat.sub_zero, Nat.sub_self,
      Nat.succ_sub_succ_eq_sub]
    have hsplit :
        (∑ k ∈ Finset.range m, ySeriesCoeff A x₀ y₀ (k + 1) * ySeriesCoeff A x₀ y₀ (m - k)) +
            y₀ * ySeriesCoeff A x₀ y₀ (m + 1) +
            ySeriesCoeff A x₀ y₀ (m + 1) * y₀ =
          2 * y₀ * ySeriesCoeff A x₀ y₀ (m + 1) +
            ∑ k : Fin m, ySeriesCoeff A x₀ y₀ (k.1 + 1) * ySeriesCoeff A x₀ y₀ (m - k.1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ySeriesCoeff A x₀ y₀ (k + 1) *
        ySeriesCoeff A x₀ y₀ (m - k)) m]
      ring
    rw [hsplit, ySeriesCoeff_succ, mul_inv_cancel_left₀ h2y, sub_add_cancel]
    have hrhs_c : ∀ k : ℕ,
        PowerSeries.coeff (k + 1)
          (PowerSeries.C (y₀ ^ 2) +
            PowerSeries.C (3 * x₀ ^ 2 + A) * PowerSeries.X +
            PowerSeries.C (3 * x₀) * PowerSeries.X ^ 2 +
            PowerSeries.X ^ 3) = shiftedCubicCoeff A x₀ (k + 1) := by
      intro k
      rw [map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      rcases k with _ | _ | _ | k' <;> simp [shiftedCubicCoeff]
    exact (hrhs_c m).symm

/-- `Y(T) - y₀` is divisible by `T` in `PowerSeries ℂ`. -/
lemma yPowerSeries_sub_C_eq_X_mul (A x₀ y₀ : ℂ) :
    yPowerSeries A x₀ y₀ - PowerSeries.C y₀ =
      PowerSeries.X * PowerSeries.mk (fun n => ySeriesCoeff A x₀ y₀ (n + 1)) := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, coeff_yPowerSeries, ySeriesCoeff_zero, PowerSeries.coeff_zero_C, sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ m =>
    simp [PowerSeries.coeff_succ_X_mul]

/-- Underlying function of the embedding `ℂ[[T]] →+* ℂ[[X_0, ..., X_m]]` sending `T ↦ X_0`. -/
def embedT0Fun (m : ℕ) (f : PowerSeries ℂ) : MvPowerSeries (Fin (m + 1)) ℂ :=
  fun α => if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) f else 0

/-- Embedding `ℂ[[T]] →+* ℂ[[X_0, ..., X_m]]` sending `T ↦ X_0`. -/
def embedT0 (m : ℕ) : PowerSeries ℂ →+* MvPowerSeries (Fin (m + 1)) ℂ where
  toFun := embedT0Fun m
  map_one' := by
    ext α
    change (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) 1 else 0) =
      MvPowerSeries.coeff α 1
    rw [MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · subst hα; simp
    · simp only [hα, ↓reduceIte]
      by_cases hsucc : ∀ i : Fin m, α i.succ = 0
      · have h0 : α 0 ≠ 0 := by
          intro h0
          apply hα
          ext a
          exact Fin.cases h0 hsucc a
        simp [hsucc, PowerSeries.coeff_one, h0]
      · simp [hsucc]
  map_zero' := by
    ext α
    change (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) 0 else 0) = 0
    simp
  map_add' f g := by
    ext α
    change (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) (f + g) else 0) =
      (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) f else 0) +
      (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) g else 0)
    split_ifs <;> simp
  map_mul' f g := by
    ext α
    change (if ∀ i : Fin m, α i.succ = 0 then PowerSeries.coeff (α 0) (f * g) else 0) =
      MvPowerSeries.coeff α (embedT0Fun m f * embedT0Fun m g)
    rw [MvPowerSeries.coeff_mul]
    by_cases hsucc : ∀ i : Fin m, α i.succ = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), PowerSeries.coeff_mul]
      have hα_eq : α = Finsupp.single (0 : Fin (m + 1)) (α 0) := by
        ext a
        refine Fin.cases ?_ (fun i => ?_) a
        · simp
        · rw [hsucc i, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
      refine Finset.sum_nbij'
        (s := Finset.HasAntidiagonal.antidiagonal (α 0))
        (t := Finset.HasAntidiagonal.antidiagonal α)
        (fun p : ℕ × ℕ => (Finsupp.single (0 : Fin (m + 1)) p.1,
          Finsupp.single (0 : Fin (m + 1)) p.2))
        (fun q : (Fin (m + 1) →₀ ℕ) × (Fin (m + 1) →₀ ℕ) => (q.1 0, q.2 0)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        rw [← Finsupp.single_add, hp, ← hα_eq]
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        have := congrFun (congrArg DFunLike.coe hq) 0
        simpa using this
      · intro p _
        ext <;> simp
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hq1 : ∀ i : Fin m, q.1 i.succ = 0 := by
          intro i
          have := congrFun (congrArg DFunLike.coe hq) i.succ
          simp only [Finsupp.coe_add, Pi.add_apply, hsucc i] at this
          omega
        have hq2 : ∀ i : Fin m, q.2 i.succ = 0 := by
          intro i
          have := congrFun (congrArg DFunLike.coe hq) i.succ
          simp only [Finsupp.coe_add, Pi.add_apply, hsucc i] at this
          omega
        ext a
        · refine Fin.cases (by simp) (fun i => ?_) a
          rw [hq1 i, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
        · refine Fin.cases (by simp) (fun i => ?_) a
          rw [hq2 i, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
      · intro p _
        have h1 : ∀ i : Fin m, (Finsupp.single (0 : Fin (m + 1)) p.1) i.succ = 0 :=
          fun i => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
        have h2 : ∀ i : Fin m, (Finsupp.single (0 : Fin (m + 1)) p.2) i.succ = 0 :=
          fun i => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
        change PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
          embedT0Fun m f (Finsupp.single (0 : Fin (m + 1)) p.1) *
          embedT0Fun m g (Finsupp.single (0 : Fin (m + 1)) p.2)
        simp [embedT0Fun, h1, h2]
    · simp only [hsucc, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      have hq' : q.1 + q.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      push Not at hsucc
      rcases hsucc with ⟨i, hi⟩
      have hadd := congrFun (congrArg DFunLike.coe hq') i.succ
      simp only [Finsupp.coe_add, Pi.add_apply] at hadd
      change embedT0Fun m f q.1 * embedT0Fun m g q.2 = 0
      by_cases h1 : q.1 i.succ = 0
      · have h2 : q.2 i.succ ≠ 0 := by omega
        have hn2 : ¬ ∀ j : Fin m, q.2 j.succ = 0 := fun h => h2 (h i)
        simp [embedT0Fun, hn2]
      · have hn1 : ¬ ∀ j : Fin m, q.1 j.succ = 0 := fun h => h1 (h i)
        simp [embedT0Fun, hn1]

@[simp]
lemma embedT0_C (m : ℕ) (c : ℂ) :
    embedT0 m (PowerSeries.C c) = MvPowerSeries.C c := by
  ext α
  change embedT0Fun m (PowerSeries.C c) α = MvPowerSeries.coeff α (MvPowerSeries.C c)
  rw [MvPowerSeries.coeff_C]
  by_cases hα : α = 0
  · subst hα; simp [embedT0Fun]
  · simp only [hα, ↓reduceIte]
    by_cases hsucc : ∀ i : Fin m, α i.succ = 0
    · have h0 : α 0 ≠ 0 := fun h0 => hα (by ext a; exact Fin.cases h0 hsucc a)
      simp [embedT0Fun, hsucc, PowerSeries.coeff_C, h0]
    · simp [embedT0Fun, hsucc]

@[simp]
lemma embedT0_X (m : ℕ) :
    embedT0 m PowerSeries.X = MvPowerSeries.X (0 : Fin (m + 1)) := by
  ext α
  change embedT0Fun m PowerSeries.X α =
    MvPowerSeries.coeff α (MvPowerSeries.X (0 : Fin (m + 1)))
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial]
  by_cases hα : α = Finsupp.single (0 : Fin (m + 1)) 1
  · subst hα
    have hsucc : ∀ i : Fin m, (Finsupp.single (0 : Fin (m + 1)) 1) i.succ = 0 :=
      fun i => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
    simp [embedT0Fun, hsucc, PowerSeries.coeff_X]
  · simp only [hα, ↓reduceIte]
    by_cases hsucc : ∀ i : Fin m, α i.succ = 0
    · have h0 : α 0 ≠ 1 := by
        intro h0
        apply hα
        ext a
        refine Fin.cases (by simpa using h0) (fun i => ?_) a
        rw [hsucc i, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]
      dsimp only [embedT0Fun]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsucc), ← pow_one (PowerSeries.X : PowerSeries ℂ), PowerSeries.coeff_X_pow]
      simp [h0]
    · simp [embedT0Fun, hsucc]

/-- Formal power series expansion of `WeierstrassCoordRing ℂ A B` around `(x₀, y₀)` with `y₀ ≠ 0`
into `ℂ[[X_0, ..., X_m]]`, sending `x ↦ x₀ + X_0` and `y ↦ embedT0 m (yPowerSeries A x₀ y₀)`. -/
def formalExpandWeierstrass {A B : ℂ} (m : ℕ) (x₀ y₀ : ℂ)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (hy₀ : y₀ ≠ 0) :
    WeierstrassCoordRing ℂ A B →+* MvPowerSeries (Fin (m + 1)) ℂ where
  toFun u :=
    let T0 : MvPowerSeries (Fin (m + 1)) ℂ := MvPowerSeries.X 0
    let xS : MvPowerSeries (Fin (m + 1)) ℂ := MvPowerSeries.C x₀ + T0
    let yS : MvPowerSeries (Fin (m + 1)) ℂ := embedT0 m (yPowerSeries A x₀ y₀)
    u.p.eval₂ MvPowerSeries.C xS + yS * u.q.eval₂ MvPowerSeries.C xS
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp [Polynomial.eval₂_add]; ring
  map_mul' u v := by
    simp only [WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
      Polynomial.eval₂_add, Polynomial.eval₂_mul]
    have hy2 : (embedT0 m (yPowerSeries A x₀ y₀)) ^ 2 =
        (weierstrassCubic A B).eval₂ MvPowerSeries.C
          (MvPowerSeries.C x₀ + MvPowerSeries.X 0) := by
      rw [← map_pow, yPowerSeries_sq A B x₀ y₀ hcurve hy₀]
      simp only [map_add, map_mul, map_pow, embedT0_C, embedT0_X, weierstrassCubic,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
    linear_combination (u.q.eval₂ MvPowerSeries.C (MvPowerSeries.C x₀ + MvPowerSeries.X 0) *
      v.q.eval₂ MvPowerSeries.C (MvPowerSeries.C x₀ + MvPowerSeries.X 0)) * (-hy2)

@[simp]
lemma formalExpandWeierstrass_ofBase {A B : ℂ} (m : ℕ) (x₀ y₀ : ℂ)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (hy₀ : y₀ ≠ 0) (c : ℂ) :
    formalExpandWeierstrass (A := A) (B := B) m x₀ y₀ hcurve hy₀
      (WeierstrassCoordRing.ofBase A B c) = MvPowerSeries.C c := by
  simp [formalExpandWeierstrass, WeierstrassCoordRing.ofBase]

@[simp]
lemma formalExpandWeierstrass_xGen {A B : ℂ} (m : ℕ) (x₀ y₀ : ℂ)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (hy₀ : y₀ ≠ 0) :
    formalExpandWeierstrass (A := A) (B := B) m x₀ y₀ hcurve hy₀
      (WeierstrassCoordRing.xGen A B) = MvPowerSeries.C x₀ + MvPowerSeries.X 0 := by
  simp [formalExpandWeierstrass, WeierstrassCoordRing.xGen]

@[simp]
lemma formalExpandWeierstrass_yGen {A B : ℂ} (m : ℕ) (x₀ y₀ : ℂ)
    (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (hy₀ : y₀ ≠ 0) :
    formalExpandWeierstrass (A := A) (B := B) m x₀ y₀ hcurve hy₀
      (WeierstrassCoordRing.yGen A B) = embedT0 m (yPowerSeries A x₀ y₀) := by
  simp [formalExpandWeierstrass, WeierstrassCoordRing.yGen]

/-- **Concrete Formal Expansion Homomorphism (`formalExpand`):**
Ring homomorphism `R_EA A B m →+* MvPowerSeries (Fin (m + 1)) ℂ` expanding around a non-2-torsion
centre `P` (`P.y₀ ≠ 0`):
- `x - x₀ ↦ X_0`,
- `y - y₀ ↦ embedT0 m (Y(T) - y₀)` (a multiple of `X_0`),
- `X_i - c_i - g_i(x - x₀) ↦ X_{i.succ}`. -/
def formalExpand {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) :
    R_EA A B m →+* MvPowerSeries (Fin (m + 1)) ℂ :=
  MvPolynomial.eval₂Hom
    (formalExpandWeierstrass (A := A) (B := B) m P.x₀ P.y₀ P.onCurve hy₀)
    (fun i : Fin m =>
      MvPowerSeries.C (P.c i) +
        (g i).eval₂ MvPowerSeries.C (MvPowerSeries.X 0) +
        MvPowerSeries.X i.succ)

@[simp]
lemma formalExpand_C_ofBase {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (c : ℂ) :
    formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)) =
      MvPowerSeries.C c := by
  simp [formalExpand]

@[simp]
lemma formalExpand_xShift {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) :
    formalExpand P hy₀ g (xShift P) = MvPowerSeries.X 0 := by
  simp [formalExpand, xShift]

lemma formalExpand_yShift {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) :
    formalExpand P hy₀ g (yShift P) =
      MvPowerSeries.X 0 *
        embedT0 m (PowerSeries.mk (fun n => ySeriesCoeff A P.x₀ P.y₀ (n + 1))) := by
  simp only [formalExpand, yShift, MvPolynomial.eval₂Hom_C, map_sub,
    formalExpandWeierstrass_yGen, formalExpandWeierstrass_ofBase]
  rw [← embedT0_C m P.y₀, ← map_sub, yPowerSeries_sub_C_eq_X_mul, map_mul, embedT0_X]

@[simp]
lemma formalExpand_polyOfXShift {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (q : Polynomial ℂ) :
    formalExpand P hy₀ g (polyOfXShift P q) =
      q.eval₂ MvPowerSeries.C (MvPowerSeries.X 0) := by
  unfold polyOfXShift
  rw [Polynomial.hom_eval₂]
  have hcomp :
      (formalExpand P hy₀ g).comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A B)) =
        MvPowerSeries.C := by
    ext c
    simp
  rw [hcomp, formalExpand_xShift]

@[simp]
lemma formalExpand_coordShift {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (i : Fin m) :
    formalExpand P hy₀ g (coordShift P g i) = MvPowerSeries.X i.succ := by
  unfold coordShift
  simp only [map_sub, formalExpand_C_ofBase, formalExpand_polyOfXShift]
  simp only [formalExpand, MvPolynomial.eval₂Hom_X']
  ring

/-- `formalExpand P hy₀ g` maps `centreWeightedIdeal P d₀ d_aff g ^ n` into
`centreMonomialIdeal ℂ d_all ^ n` whenever `d_all 0 ≤ d₀` and `∀ i, d_all i.succ ≤ d_aff i`. -/
theorem formalExpand_centreWeightedIdeal_pow_le {A B : ℂ} {m : ℕ}
    (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (d₀ : ℕ) (d_aff : Fin m → ℕ) (g : Fin m → Polynomial ℂ)
    (d_all : Fin (m + 1) → ℕ) (hd0 : d_all 0 ≤ d₀) (hds : ∀ i : Fin m, d_all i.succ ≤ d_aff i)
    (n : ℕ) :
    Ideal.map (formalExpand P hy₀ g) (centreWeightedIdeal P d₀ d_aff g ^ n) ≤
      centreMonomialIdeal ℂ d_all ^ n := by
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap, centreWeightedIdeal, Ideal.span_le]
  rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
  · change formalExpand P hy₀ g (xShift P ^ d₀) ∈ centreMonomialIdeal ℂ d_all
    rw [map_pow, formalExpand_xShift]
    have hsplit : (MvPowerSeries.X (0 : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) ℂ) ^ d₀ =
        MvPowerSeries.X 0 ^ (d_all 0) * MvPowerSeries.X 0 ^ (d₀ - d_all 0) := by
      rw [← pow_add, Nat.add_sub_of_le hd0]
    rw [hsplit]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · change formalExpand P hy₀ g (yShift P ^ d₀) ∈ centreMonomialIdeal ℂ d_all
    rw [map_pow, formalExpand_yShift, mul_pow]
    have hsplit : (MvPowerSeries.X (0 : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) ℂ) ^ d₀ =
        MvPowerSeries.X 0 ^ (d_all 0) * MvPowerSeries.X 0 ^ (d₀ - d_all 0) := by
      rw [← pow_add, Nat.add_sub_of_le hd0]
    rw [hsplit, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · change formalExpand P hy₀ g (coordShift P g i ^ d_aff i) ∈ centreMonomialIdeal ℂ d_all
    rw [map_pow, formalExpand_coordShift]
    have hsplit : (MvPowerSeries.X i.succ : MvPowerSeries (Fin (m + 1)) ℂ) ^ d_aff i =
        MvPowerSeries.X i.succ ^ (d_all i.succ) *
          MvPowerSeries.X i.succ ^ (d_aff i - d_all i.succ) := by
      rw [← pow_add, Nat.add_sub_of_le (hds i)]
    rw [hsplit]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.succ, rfl⟩)

/-- The concrete quotient ring homomorphism
`localToFormal : R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n) →+* ℂ[[X_0, ..., X_m]] ⧸ (centreMonomialIdeal ℂ d_all ^ n)`. -/
def concreteLocalToFormal {A B : ℂ} {m : ℕ}
    (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (d₀ : ℕ) (d_aff : Fin m → ℕ) (g : Fin m → Polynomial ℂ)
    (d_all : Fin (m + 1) → ℕ) (hd0 : d_all 0 ≤ d₀) (hds : ∀ i : Fin m, d_all i.succ ≤ d_aff i)
    (n : ℕ) :
    (R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n)) →+*
      (MvPowerSeries (Fin (m + 1)) ℂ ⧸ (centreMonomialIdeal ℂ d_all ^ n)) :=
  Ideal.quotientMap (centreMonomialIdeal ℂ d_all ^ n) (formalExpand P hy₀ g)
    (Ideal.map_le_iff_le_comap.mp
      (formalExpand_centreWeightedIdeal_pow_le P hy₀ d₀ d_aff g d_all hd0 hds n))

/-- Helper: power of `MvPowerSeries.X a` as a monomial. -/
lemma mvPowerSeries_X_pow {K : Type*} [CommRing K] {m : ℕ} (a : Fin (m + 1)) (k : ℕ) :
    (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) K) ^ k =
      MvPowerSeries.monomial (Finsupp.single a k) (1 : K) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

/-- Every power series supported on `{α | n * d_all a ≤ α a}` is divisible by `X_a ^ (n * d_all a)`
and therefore lies in `centreMonomialIdeal ℂ d_all ^ n`. -/
lemma mvPowerSeries_mem_centreMonomialIdeal_pow_of_support {m : ℕ}
    (d_all : Fin (m + 1) → ℕ) (n : ℕ) (a : Fin (m + 1))
    (G : MvPowerSeries (Fin (m + 1)) ℂ)
    (hG : ∀ α : Fin (m + 1) →₀ ℕ, MvPowerSeries.coeff α G ≠ 0 → n * d_all a ≤ α a) :
    G ∈ centreMonomialIdeal ℂ d_all ^ n := by
  let k : ℕ := n * d_all a
  let H : MvPowerSeries (Fin (m + 1)) ℂ := fun β => G (β + Finsupp.single a k)
  have hfact : G = (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ k * H := by
    ext α
    rw [mvPowerSeries_X_pow, MvPowerSeries.coeff_monomial_mul]
    by_cases hle : Finsupp.single a k ≤ α
    · simp only [hle, ↓reduceIte, one_mul]
      change G α = G ((α - Finsupp.single a k) + Finsupp.single a k)
      rw [tsub_add_cancel_of_le hle]
    · simp only [hle, ↓reduceIte]
      by_contra hne
      apply hle
      intro b
      by_cases hba : b = a
      · subst hba
        simpa [k] using hG α hne
      · rw [Finsupp.single_eq_of_ne hba]
        exact Nat.zero_le _
  rw [hfact]
  have hgen : (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ (d_all a) ∈
      centreMonomialIdeal ℂ d_all :=
    Ideal.subset_span ⟨a, rfl⟩
  have hpow : (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ k ∈
      centreMonomialIdeal ℂ d_all ^ n := by
    have hk : (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ k =
        ((MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ (d_all a)) ^ n := by
      dsimp only [k]
      rw [mul_comm, pow_mul]
    rw [hk]
    exact Ideal.pow_mem_pow hgen n
  exact Ideal.mul_mem_right _ _ hpow

/-- **Required Theorem 2 (`concrete_localToFormal_surjective`):**
The concrete local-to-formal quotient ring homomorphism
`R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n) →+* ℂ[[X_0, ..., X_m]] ⧸ (centreMonomialIdeal ℂ d_all ^ n)`
is **surjective**. -/
theorem concrete_localToFormal_surjective {A B : ℂ} {m : ℕ}
    (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (d₀ : ℕ) (d_aff : Fin m → ℕ) (g : Fin m → Polynomial ℂ)
    (d_all : Fin (m + 1) → ℕ) (hd0 : d_all 0 ≤ d₀) (hds : ∀ i : Fin m, d_all i.succ ≤ d_aff i)
    (n : ℕ) :
    Function.Surjective (concreteLocalToFormal P hy₀ d₀ d_aff g d_all hd0 hds n) := by
  intro q
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  let box : Finset (Fin (m + 1) →₀ ℕ) :=
    (Fintype.piFinset fun a : Fin (m + 1) => Finset.range (n * d_all a)).image
      Finsupp.equivFunOnFinite.symm
  have hmem_box : ∀ α : Fin (m + 1) →₀ ℕ, α ∈ box ↔ ∀ a : Fin (m + 1), α a < n * d_all a := by
    intro α
    simp only [box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨f, hf, rfl⟩ a
      exact hf a
    · intro h
      exact ⟨fun a => α a, h, by ext a; rfl⟩
  let r : R_EA A B m :=
    ∑ α ∈ box,
      MvPolynomial.C (WeierstrassCoordRing.ofBase A B (MvPowerSeries.coeff α F)) *
        (xShift P ^ (α 0) * ∏ i : Fin m, coordShift P g i ^ (α i.succ))
  refine ⟨Ideal.Quotient.mk _ r, ?_⟩
  change Ideal.Quotient.mk (centreMonomialIdeal ℂ d_all ^ n) (formalExpand P hy₀ g r) =
    Ideal.Quotient.mk (centreMonomialIdeal ℂ d_all ^ n) F
  rw [Ideal.Quotient.eq]
  have hmon : ∀ α : Fin (m + 1) →₀ ℕ,
      formalExpand P hy₀ g
        (MvPolynomial.C (WeierstrassCoordRing.ofBase A B (MvPowerSeries.coeff α F)) *
          (xShift P ^ (α 0) * ∏ i : Fin m, coordShift P g i ^ (α i.succ))) =
      MvPowerSeries.monomial α (MvPowerSeries.coeff α F) := by
    intro α
    rw [map_mul, formalExpand_C_ofBase, map_mul, map_pow, formalExpand_xShift, map_prod]
    simp_rw [map_pow, formalExpand_coordShift]
    have hprod_fin :
        (MvPowerSeries.X (0 : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) ℂ) ^ (α 0) *
          ∏ i : Fin m, (MvPowerSeries.X i.succ : MvPowerSeries (Fin (m + 1)) ℂ) ^ (α i.succ) =
        ∏ a : Fin (m + 1), (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ (α a) := by
      rw [Fin.prod_univ_succ]
    rw [hprod_fin]
    have hprod_mon : ∀ s : Finset (Fin (m + 1)),
        (∏ a ∈ s, (MvPowerSeries.X a : MvPowerSeries (Fin (m + 1)) ℂ) ^ (α a)) =
          MvPowerSeries.monomial (∑ a ∈ s, Finsupp.single a (α a)) (1 : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPowerSeries.monomial_zero_eq_C]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mvPowerSeries_X_pow,
          MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [hprod_mon Finset.univ]
    have hsum_single : (∑ a : Fin (m + 1), Finsupp.single a (α a)) = α := by
      ext b
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        exact Finsupp.single_eq_of_ne (Ne.symm hab)
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsum_single, ← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
      zero_add, mul_one]
  have htrunc : formalExpand P hy₀ g r =
      ∑ α ∈ box, MvPowerSeries.monomial α (MvPowerSeries.coeff α F) := by
    dsimp only [r]
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => hmon α
  let firstIdx : (Fin (m + 1) →₀ ℕ) → Option (Fin (m + 1)) := fun α =>
    if h : ∃ b : Fin (m + 1), n * d_all b ≤ α b then some (Classical.choose h) else none
  let G : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) ℂ := fun a α =>
    if firstIdx α = some a then MvPowerSeries.coeff α F else 0
  have hG_mem : ∀ a : Fin (m + 1), G a ∈ centreMonomialIdeal ℂ d_all ^ n := by
    intro a
    apply mvPowerSeries_mem_centreMonomialIdeal_pow_of_support d_all n a (G a)
    intro α hne
    change (if firstIdx α = some a then MvPowerSeries.coeff α F else 0) ≠ 0 at hne
    by_cases hfind : firstIdx α = some a
    · dsimp only [firstIdx] at hfind
      split_ifs at hfind with hex
      have heq : Classical.choose hex = a := Option.some.inj hfind
      rw [← heq]
      exact Classical.choose_spec hex
    · simp [hfind] at hne
  have hdiff : formalExpand P hy₀ g r - F = -(∑ a : Fin (m + 1), G a) := by
    rw [htrunc]
    ext α
    rw [map_sub, map_neg, map_sum, map_sum]
    simp_rw [MvPowerSeries.coeff_monomial]
    by_cases hα : α ∈ box
    · have hlt : ∀ b : Fin (m + 1), α b < n * d_all b := (hmem_box α).mp hα
      have hno : ¬ ∃ b : Fin (m + 1), n * d_all b ≤ α b := by
        rintro ⟨b, hb⟩
        exact Nat.not_le_of_lt (hlt b) hb
      have hnone : firstIdx α = none := by simp [firstIdx, hno]
      have hsum_box : (∑ x ∈ box, if α = x then MvPowerSeries.coeff x F else 0) =
          MvPowerSeries.coeff α F := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro x _ hxa; simp [Ne.symm hxa]
        · intro h; exact absurd hα h
      have hsum_G : ∑ a : Fin (m + 1), MvPowerSeries.coeff α (G a) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        change (if firstIdx α = some a then MvPowerSeries.coeff α F else 0) = 0
        simp [hnone]
      rw [hsum_box, hsum_G, sub_self, neg_zero]
    · have hex : ∃ b : Fin (m + 1), n * d_all b ≤ α b := by
        have hnot := mt (hmem_box α).mpr hα
        push Not at hnot
        exact hnot
      let a₀ : Fin (m + 1) := Classical.choose hex
      have ha₀ : firstIdx α = some a₀ := by simp [firstIdx, hex, a₀]
      have hsum_box : (∑ x ∈ box, if α = x then MvPowerSeries.coeff x F else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxa : α ≠ x := fun h => hα (h ▸ hx)
        simp [hxa]
      have hsum_G : ∑ a : Fin (m + 1), MvPowerSeries.coeff α (G a) = MvPowerSeries.coeff α F := by
        rw [Finset.sum_eq_single a₀]
        · change (if firstIdx α = some a₀ then MvPowerSeries.coeff α F else 0) =
            MvPowerSeries.coeff α F
          simp [ha₀]
        · intro a _ ha
          change (if firstIdx α = some a then MvPowerSeries.coeff α F else 0) = 0
          rw [ha₀]
          simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [hsum_box, hsum_G, zero_sub]
  rw [hdiff]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => hG_mem a)

end ConcreteLocalToFormal

/-! ### Section 3: Affine Chart Global-to-Local Map & Concrete Jet Surjectivity -/

section ConcreteJetSurjectivity

/-- On `R_EA A B m`, the quotient `R_EA ⧸ (maxIdeal P) ^ L` is finite-dimensional over `ℂ` for
every `L : ℕ`. -/
lemma module_finite_quotient_maxIdeal_pow {A B : ℂ} {m : ℕ}
    (P : AffinePoint ℂ A B m) (L : ℕ) :
    Module.Finite ℂ (R_EA A B m ⧸ (maxIdeal P) ^ L) := by
  have hmax_fg : (maxIdeal P).FG := by
    rw [maxIdeal_eq_span_shifts P]
    refine ⟨{xShift P, yShift P} ∪ Finset.univ.image (fun i : Fin m =>
      MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i))), ?_⟩
    congr 1
    ext z
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range]
  have hpow_fg : ∀ k : ℕ, ((maxIdeal P) ^ k).FG := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨{1}, by simp⟩
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul hmax_fg
  induction L with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R_EA A B m ⧸ (⊤ : Ideal (R_EA A B m))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | succ k ih =>
    have : Module.Finite ℂ (R_EA A B m ⧸ (maxIdeal P) ^ k) := ih
    let f : (R_EA A B m ⧸ (maxIdeal P) ^ (k + 1)) →ₗ[ℂ] (R_EA A B m ⧸ (maxIdeal P) ^ k) :=
      ((maxIdeal P ^ (k + 1)).restrictScalars ℂ).liftQ
        ((maxIdeal P ^ k).mkQ.restrictScalars ℂ)
        (fun x hx => by
          change Ideal.Quotient.mk ((maxIdeal P) ^ k) x = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_le_pow_right (Nat.le_succ k) hx)
    have hf_surj : Function.Surjective f := by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    rcases hpow_fg k with ⟨S, hS⟩
    have hker_fin : Module.Finite ℂ (LinearMap.ker f) := by
      rw [Module.finite_def]
      let g : S → LinearMap.ker f := fun s =>
        ⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) s.1, by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk ((maxIdeal P) ^ k) s.1 = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hS]
          exact Ideal.subset_span s.2⟩
      refine ⟨Finset.univ.image g, ?_⟩
      rw [eq_top_iff]
      rintro ⟨q, hq⟩ _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_ker] at hq
      have hr : r ∈ (maxIdeal P) ^ k :=
        (Ideal.Quotient.eq_zero_iff_mem).mp hq
      rw [← hS] at hr
      have hspan : ∀ x (hx : x ∈ Ideal.span (S : Set (R_EA A B m))),
          (⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) x, by
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk ((maxIdeal P) ^ k) x = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, ← hS]
            exact hx⟩ : LinearMap.ker f) ∈
          Submodule.span ℂ ((Finset.univ.image g : Finset (LinearMap.ker f)) : Set (LinearMap.ker f)) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem s hs =>
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
        | zero =>
          have h0 : (⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) 0, by simp⟩ : LinearMap.ker f) = 0 := by
            ext; simp
          rw [h0]
          exact Submodule.zero_mem _
        | add x y hx hy ihx ihy =>
          have hadd : (⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) (x + y), by
                rw [LinearMap.mem_ker]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hS ▸ Submodule.add_mem _ hx hy)⟩ : LinearMap.ker f) =
              ⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) x, by
                rw [LinearMap.mem_ker]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hS ▸ hx)⟩ +
              ⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) y, by
                rw [LinearMap.mem_ker]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hS ▸ hy)⟩ := by
            ext; simp
          rw [hadd]
          exact Submodule.add_mem _ ihx ihy
        | smul a x hx ihx =>
          let c : ℂ := evalPoint P a
          let m_a : R_EA A B m := a - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c)
          have hm_a : m_a ∈ maxIdeal P := by
            change evalPoint P m_a = 0
            simp [m_a, c]
          have hmul_zero : m_a * x ∈ (maxIdeal P) ^ (k + 1) := by
            rw [pow_succ']
            exact Ideal.mul_mem_mul hm_a (hS ▸ hx)
          have heq : (⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) (a • x), by
                rw [LinearMap.mem_ker]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hS ▸ Submodule.smul_mem _ a hx)⟩ : LinearMap.ker f) =
              c • ⟨Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) x, by
                rw [LinearMap.mem_ker]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hS ▸ hx)⟩ := by
            apply Subtype.ext
            change Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) (a * x) =
              c • Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) x
            have hcx : c • Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) x =
                Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1))
                  (MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) * x) := by
              change Ideal.Quotient.mk ((maxIdeal P) ^ (k + 1)) (c • x) = _
              rw [Algebra.smul_def]
              rfl
            rw [hcx, Ideal.Quotient.eq]
            have hsub : a * x - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) * x = m_a * x := by
              dsimp only [m_a]; ring
            rw [hsub]
            exact hmul_zero
          rw [heq]
          exact Submodule.smul_mem _ c ihx
      exact hspan r hr
    have hquot_fin : Module.Finite ℂ ((R_EA A B m ⧸ (maxIdeal P) ^ (k + 1)) ⧸ LinearMap.ker f) :=
      Module.Finite.equiv (f.quotKerEquivOfSurjective hf_surj).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

/-- `R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n)` is finite-dimensional over `ℂ`. -/
lemma module_finite_quotient_centreWeightedIdeal_pow {A B : ℂ} {m : ℕ}
    (P : AffinePoint ℂ A B m) (d₀ : ℕ) (d_aff : Fin m → ℕ)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, (g i).eval 0 = 0) (n : ℕ) :
    Module.Finite ℂ (R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n)) := by
  let M_exp : ℕ := 2 * d₀ + (∑ i : Fin m, d_aff i) + 1
  have hle : (maxIdeal P) ^ (M_exp * n) ≤ centreWeightedIdeal P d₀ d_aff g ^ n := by
    rw [pow_mul]
    exact Ideal.pow_right_mono (maxIdeal_pow_le_centreWeightedIdeal P d₀ d_aff g hg) n
  have : Module.Finite ℂ (R_EA A B m ⧸ (maxIdeal P) ^ (M_exp * n)) :=
    module_finite_quotient_maxIdeal_pow P (M_exp * n)
  let surj : (R_EA A B m ⧸ (maxIdeal P) ^ (M_exp * n)) →ₗ[ℂ]
      (R_EA A B m ⧸ (centreWeightedIdeal P d₀ d_aff g ^ n)) :=
    ((maxIdeal P ^ (M_exp * n)).restrictScalars ℂ).liftQ
      ((centreWeightedIdeal P d₀ d_aff g ^ n).mkQ.restrictScalars ℂ)
      (fun x hx => by
        change Ideal.Quotient.mk (centreWeightedIdeal P d₀ d_aff g ^ n) x = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hle hx)
  exact Module.Finite.of_surjective surj fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩

/-- Helper: `simplexProd ℂ (vertexSimplex a) = MvPolynomial.X a`. -/
lemma simplexProd_vertexSimplex {N : ℕ} (a : Fin (N + 1)) :
    simplexProd ℂ (vertexSimplex a) = (MvPolynomial.X a : PolyRing ℂ N) := by
  unfold simplexProd vertexSimplex
  rw [Fin.prod_univ_one]
  rfl

/-- Canonical quotient map `PolyRing ℂ N → ((gradedQuotient (polyModule ℂ N) J hJ).twist d).carrier`. -/
def mkGradedQuot {N : ℕ} (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J) (d : ℤ)
    (p : PolyRing ℂ N) :
    ((gradedQuotient (GradedSModule.polyModule ℂ N) J hJ).twist d).carrier :=
  ((gradedQuotientMk (GradedSModule.polyModule ℂ N) J hJ).twist d) p

/-- Helper: if `m ∈ ((gradedQuotient (polyModule ℂ N) J hJ).twist (n : ℤ)).piece (k : ℤ)`,
then `m` lifts to a homogeneous polynomial `p : PolyRing ℂ N` of degree `k + n`. -/
lemma exists_hom_rep_of_mem_gradedQuotient_twist {N : ℕ}
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (n k : ℕ) (m : ((gradedQuotient (GradedSModule.polyModule ℂ N) J hJ).twist (n : ℤ)).carrier)
    (hm : m ∈ ((gradedQuotient (GradedSModule.polyModule ℂ N) J hJ).twist (n : ℤ)).piece
      ((k : ℤ) * (0 + 1))) :
    ∃ p : PolyRing ℂ N, p.IsHomogeneous (k + n) ∧ mkGradedQuot J hJ (n : ℤ) p = m := by
  rcases hm with ⟨p, hp, rfl⟩
  have hp_hom : p.IsHomogeneous (k + n) := by
    have hnn : (0 : ℤ) ≤ (k : ℤ) * (0 + 1) + (n : ℤ) := by omega
    have htoNat : ((k : ℤ) * (0 + 1) + (n : ℤ)).toNat = k + n := by omega
    change p ∈ (if 0 ≤ (k : ℤ) * (0 + 1) + (n : ℤ) then
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((k : ℤ) * (0 + 1) + (n : ℤ)).toNat
      else ⊥) at hp
    simp only [hnn, ↓reduceIte, htoNat] at hp
    exact hp
  exact ⟨p, hp_hom, rfl⟩

/-- **Concrete Affine-Chart Restriction Map (`globalQuotToLocal`):**
Evaluates a global section `c ∈ CechH0 ((S ⧸ J_n)(n))` on the affine chart `D_+(X_0)`
(`vertexSimplex 0`) by sending a representative `p / X_0 ^ k` (with `p` homogeneous of degree `k + n`)
to `(Ideal.Quotient.mk (I_λ ^ n) (M.phi p))_λ`. -/
def globalQuotToLocal {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (c : CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ M.N)
      (concreteCentreIdeal M P d₀ d_aff g n)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)).twist (n : ℤ))) :
    ∀ lam : Λ, R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) :=
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  let σ₀ : Simplex M.N 0 := vertexSimplex 0
  let hrep := (c.1 σ₀).prop
  let k := hrep.choose
  let q := hrep.choose_spec.choose
  let hq_mem := hrep.choose_spec.choose_spec.1
  let p := (exists_hom_rep_of_mem_gradedQuotient_twist J_n hJ_n n k q hq_mem).choose
  fun lam => Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p)

/-- Independence of `globalQuotToLocal` from the chosen homogeneous representative `p / X_0^k` on
the affine chart `D_+(X_0)`. -/
lemma globalQuotToLocal_eq_of_rep {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (c : CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ M.N)
      (concreteCentreIdeal M P d₀ d_aff g n)
      (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)).twist (n : ℤ)))
    (k : ℕ) (p : PolyRing ℂ M.N) (hp : p.IsHomogeneous (k + n))
    (hval : (c.1 (vertexSimplex 0)).val =
      LocalizedModule.mk
        (mkGradedQuot (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n) (n : ℤ) p)
        (simplexPow ℂ (vertexSimplex 0) k)) :
    globalQuotToLocal M P d₀ d_aff g n c =
      fun lam => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p) := by
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  let σ₀ : Simplex M.N 0 := vertexSimplex 0
  let hrep := (c.1 σ₀).prop
  let k₁ := hrep.choose
  let q₁ := hrep.choose_spec.choose
  let hq₁_mem := hrep.choose_spec.choose_spec.1
  let hq₁_val := hrep.choose_spec.choose_spec.2
  let hp₁_ex := exists_hom_rep_of_mem_gradedQuotient_twist J_n hJ_n n k₁ q₁ hq₁_mem
  let p₁ := hp₁_ex.choose
  have hp₁_hom : p₁.IsHomogeneous (k₁ + n) := hp₁_ex.choose_spec.1
  have hp₁_mk : mkGradedQuot J_n hJ_n (n : ℤ) p₁ = q₁ := hp₁_ex.choose_spec.2
  have heq_loc :
      LocalizedModule.mk (mkGradedQuot J_n hJ_n (n : ℤ) p₁) (simplexPow ℂ σ₀ k₁) =
      LocalizedModule.mk (mkGradedQuot J_n hJ_n (n : ℤ) p) (simplexPow ℂ σ₀ k) := by
    rw [hp₁_mk, ← hq₁_val, hval]
  rw [LocalizedModule.mk_eq] at heq_loc
  rcases heq_loc with ⟨⟨_, t, rfl⟩, ht⟩
  have hmem_J :
      (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
          (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p) ∈ J_n := by
    have ht1 : (simplexProd ℂ σ₀ ^ t) •
        ((simplexProd ℂ σ₀ ^ k) • (Submodule.Quotient.mk p₁ : PolyRing ℂ M.N ⧸ J_n)) =
        (simplexProd ℂ σ₀ ^ t) •
        ((simplexProd ℂ σ₀ ^ k₁) • (Submodule.Quotient.mk p : PolyRing ℂ M.N ⧸ J_n)) := ht
    rw [simplexProd_vertexSimplex] at ht1
    have ht2 : (Submodule.Quotient.mk
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t * ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁)) :
          PolyRing ℂ M.N ⧸ J_n) =
        Submodule.Quotient.mk
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t * ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)) := by
      exact ht1
    have h0 : (Submodule.Quotient.mk
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
          ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
            (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)) : PolyRing ℂ M.N ⧸ J_n) = 0 := by
      rw [mul_sub, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ht2
    exact (Submodule.Quotient.mk_eq_zero J_n).mp h0
  have hhom_diff :
      ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
          (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)).IsHomogeneous (t + (k + (k₁ + n))) := by
    have hX : ∀ r : ℕ, ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ r).IsHomogeneous r := fun r => by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow r
    have h1 : ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁).IsHomogeneous (k + (k₁ + n)) :=
      (hX k).mul hp₁_hom
    have h2 : ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p).IsHomogeneous (k + (k₁ + n)) := by
      have h := (hX k₁).mul hp
      rwa [show k₁ + (k + n) = k + (k₁ + n) by omega] at h
    exact (hX t).mul (h1.sub h2)
  have hphi_mem :=
    (mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hhom_diff).mp hmem_J
  have hphi_eq :
      M.phi ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
          (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)) = M.phi p₁ - M.phi p := by
    simp [map_mul, map_sub, map_pow, M.phi_X_zero]
  rw [hphi_eq] at hphi_mem
  funext lam
  change Ideal.Quotient.mk _ (M.phi p₁) = Ideal.Quotient.mk _ (M.phi p)
  rw [Ideal.Quotient.eq]
  exact (Submodule.mem_iInf
    (p := fun lam : Λ => centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)).mp
    hphi_mem lam

/-- Compatibility of `globalQuotToLocal` with `polyDegToCechH0 ℂ M.N n`: for every homogeneous
degree-`n` polynomial `p`, `globalQuotToLocal` sends the image of `p` to
`(Ideal.Quotient.mk (I_λ ^ n) (M.phi p))_λ`. -/
theorem globalQuotToLocal_comp_polyDegToCechH0 {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n) :
    globalQuotToLocal M P d₀ d_aff g n
      (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
        (concreteCentreIdeal M P d₀ d_aff g n)
        (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)).twist (n : ℤ))
        (polyDegToCechH0 ℂ M.N n p)) =
    fun lam => Ideal.Quotient.mk
      (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p.1) := by
  have hp_hom : p.1.IsHomogeneous (0 + n) := by
    rw [zero_add]
    exact p.2
  apply globalQuotToLocal_eq_of_rep M P d₀ d_aff g n _ 0 p.1 hp_hom
  let pM : ((GradedSModule.polyModule ℂ M.N).twist (n : ℤ)).carrier := p.1
  change LocDegZero.mapLoc
      ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
        (concreteCentreIdeal M P d₀ d_aff g n)
        (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)).twist (n : ℤ))
      (vertexSimplex 0)
      (LocalizedModule.mk pM (simplexPow ℂ (vertexSimplex 0) 0)) = _
  rw [LocDegZero.mapLoc_mk]
  rfl

/-- Homogenizing any `f : PolyRing ℂ M.N` with `X_0` to degree `D ≥ f.totalDegree` yields a
homogeneous polynomial of degree `D` with the same image under `M.phi`. -/
lemma exists_homogeneous_phi_eq {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    (f : PolyRing ℂ M.N) (D : ℕ) (hD : f.totalDegree ≤ D) :
    ∃ F : PolyRing ℂ M.N, F.IsHomogeneous D ∧ M.phi F = M.phi f := by
  let F : PolyRing ℂ M.N :=
    ∑ k ∈ Finset.range (D + 1),
      (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ (D - k) * MvPolynomial.homogeneousComponent k f
  refine ⟨F, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hX : ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ (D - k)).IsHomogeneous (D - k) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (D - k)
    have hmul := hX.mul (MvPolynomial.homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel hkD] at hmul
  · dsimp only [F]
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (D + 1),
        M.phi ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ (D - k) *
          MvPolynomial.homogeneousComponent k f) =
        M.phi (MvPolynomial.homogeneousComponent k f) := by
      intro k _
      rw [map_mul, map_pow, M.phi_X_zero, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    congr 1
    have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (Nat.succ_le_succ hD)
    rw [← Finset.sum_subset hsub]
    · exact MvPolynomial.sum_homogeneousComponent f
    · intro k _ hk_not
      have hgt : f.totalDegree < k := by
        rw [Finset.mem_range] at hk_not
        omega
      exact MvPolynomial.homogeneousComponent_eq_zero k f hgt

/-- **Surjectivity of `globalQuotToLocal` (`globalQuotToLocal_surjective`):**
Whenever `M.phi` is surjective (e.g., for `mkCanonical` when `3 * w₀ ≤ R` and `∀ i, w i ≤ R`) and
the centres `P : Λ → AffinePoint ℂ A B m` are pairwise distinct, `globalQuotToLocal` is
**surjective** onto `Π λ, R_EA ⧸ (centreWeightedIdeal (P λ) ... ^ n)`, proved directly from
`ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow` and finite-dimensionality
of `R_EA ⧸ I_λ ^ n`. -/
theorem globalQuotToLocal_surjective {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A B m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Function.Surjective (globalQuotToLocal M P d₀ d_aff g n) := by
  let Q := ∀ lam : Λ, R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)
  have : ∀ lam : Λ, Module.Finite ℂ
      (R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n)) :=
    fun lam => module_finite_quotient_centreWeightedIdeal_pow (P lam) (d₀ lam) (d_aff lam)
      (g lam) (hg lam) n
  have : Module.Finite ℂ Q := inferInstance
  obtain ⟨S_span, hS_span⟩ := (Module.finite_def.mp (inferInstance : Module.Finite ℂ Q))
  have hcrt := ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow
    P hP d₀ d_aff g hg n
  have hlift : ∀ v ∈ S_span, ∃ f : PolyRing ℂ M.N,
      (fun lam : Λ => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi f)) = v := by
    intro v _
    obtain ⟨r, hr⟩ := hcrt v
    obtain ⟨f, hf⟩ := hphi r
    exact ⟨f, by simpa [hf] using hr⟩
  choose f_lift hf_lift using hlift
  let K : ℕ := S_span.attach.sup (fun v => (f_lift v.1 v.2).totalDegree)
  have hhom_span : ∀ v : {x // x ∈ S_span}, ∃ F : PolyRing ℂ M.N,
      F.IsHomogeneous K ∧
      (fun lam : Λ => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi F)) = v.1 := by
    intro v
    have hle : (f_lift v.1 v.2).totalDegree ≤ K :=
      Finset.le_sup (f := fun x : {x // x ∈ S_span} => (f_lift x.1 x.2).totalDegree)
        (Finset.mem_attach S_span v)
    obtain ⟨F, hF_hom, hF_eq⟩ := exists_homogeneous_phi_eq M (f_lift v.1 v.2) K hle
    exact ⟨F, hF_hom, by rw [hF_eq]; exact hf_lift v.1 v.2⟩
  choose F_span hF_span_hom hF_span_eq using hhom_span
  have hdegK_surj : ∀ y : Q, ∃ F : PolyRing ℂ M.N,
      F.IsHomogeneous K ∧
      (fun lam : Λ => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi F)) = y := by
    intro y
    have hy_mem : y ∈ Submodule.span ℂ (S_span : Set Q) := by rw [hS_span]; trivial
    induction hy_mem using Submodule.span_induction with
    | mem v hv => exact ⟨F_span ⟨v, hv⟩, hF_span_hom ⟨v, hv⟩, hF_span_eq ⟨v, hv⟩⟩
    | zero =>
      refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ K, ?_⟩
      funext lam
      rw [map_zero, map_zero]
      rfl
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨F₁, hF₁, h1⟩
      rcases ih₂ with ⟨F₂, hF₂, h2⟩
      refine ⟨F₁ + F₂, hF₁.add hF₂, ?_⟩
      funext lam
      rw [map_add, map_add, congrFun h1 lam, congrFun h2 lam]
      rfl
    | smul c x _ ih =>
      rcases ih with ⟨F, hF, h1⟩
      refine ⟨c • F, ?_, ?_⟩
      · rw [MvPolynomial.smul_eq_C_mul]
        simpa using (MvPolynomial.isHomogeneous_C _ c).mul hF
      · funext lam
        rw [map_smul]
        have hmk : Ideal.Quotient.mk
            (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (c • M.phi F) =
          c • Ideal.Quotient.mk
            (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi F) := rfl
        rw [hmk, congrFun h1 lam]
        rfl
  intro q_ea
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  let M_quot := (gradedQuotient (GradedSModule.polyModule ℂ M.N) J_n hJ_n).twist (n : ℤ)
  have hQ_j : ∀ j : Fin (M.N + 1), ∃ Q_j : PolyRing ℂ M.N,
      Q_j.IsHomogeneous K ∧
      (fun lam : Λ => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi Q_j)) =
      (fun lam : Λ => (Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.basisSec j)) ^ K *
        q_ea lam) :=
    fun j => hdegK_surj _
  choose Q_j hQ_j_hom hQ_j_eq using hQ_j
  let P_j : Fin (M.N + 1) → PolyRing ℂ M.N := fun j =>
    (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ n * Q_j j
  have hP_j_hom : ∀ j : Fin (M.N + 1), (P_j j).IsHomogeneous (K + n) := by
    intro j
    have hX : ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ n).IsHomogeneous n := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow n
    have h := hX.mul (hQ_j_hom j)
    rwa [Nat.add_comm n K] at h
  have hP_j_phi : ∀ j : Fin (M.N + 1), M.phi (P_j j) = M.phi (Q_j j) := by
    intro j
    simp [P_j, map_mul, map_pow, M.phi_X_zero]
  have hP_j_mem : ∀ σ : Simplex M.N 0,
      mkGradedQuot J_n hJ_n (n : ℤ) (P_j (σ 0)) ∈ M_quot.piece ((K : ℤ) * (0 + 1)) := by
    intro σ
    refine ⟨P_j (σ 0), ?_, rfl⟩
    have hnn : (0 : ℤ) ≤ (K : ℤ) * (0 + 1) + (n : ℤ) := by omega
    have htoNat : ((K : ℤ) * (0 + 1) + (n : ℤ)).toNat = K + n := by omega
    change P_j (σ 0) ∈ (if 0 ≤ (K : ℤ) * (0 + 1) + (n : ℤ) then
      MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ ((K : ℤ) * (0 + 1) + (n : ℤ)).toNat
      else ⊥)
    simp only [hnn, ↓reduceIte, htoNat]
    exact hP_j_hom (σ 0)
  let c : CechCochain M_quot 0 := fun σ =>
    LocDegZero.mkFrac (M := M_quot) K (mkGradedQuot J_n hJ_n (n : ℤ) (P_j (σ 0))) (hP_j_mem σ)
  have hcocycle : cechDiff M_quot 0 c = 0 := by
    ext τ
    change (∑ r : Fin 2, ((-1 : ℂ) ^ (r : ℕ)) •
      LocDegZero.resMap M_quot τ r (c (face τ r))).val = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      LocDegZero.val_add, LocDegZero.val_neg]
    rw [add_neg_eq_zero]
    change LocDegZero.resLoc M_quot τ 0
        (LocalizedModule.mk (mkGradedQuot J_n hJ_n (n : ℤ) (P_j (face τ 0 0)))
          (simplexPow ℂ (face τ 0) K)) =
      LocDegZero.resLoc M_quot τ 1
        (LocalizedModule.mk (mkGradedQuot J_n hJ_n (n : ℤ) (P_j (face τ 1 0)))
          (simplexPow ℂ (face τ 1) K))
    rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
    have hf0 : face τ 0 0 = τ 1 := rfl
    have hf1 : face τ 1 0 = τ 0 := rfl
    rw [hf0, hf1]
    have hdiff_J :
        (MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ K * P_j (τ 1) -
          (MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ K * P_j (τ 0) ∈ J_n := by
      have hhom :
          ((MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ K * P_j (τ 1) -
            (MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ K * P_j (τ 0)).IsHomogeneous (K + (K + n)) := by
        have hX : ∀ a : Fin (M.N + 1),
            ((MvPolynomial.X a : PolyRing ℂ M.N) ^ K).IsHomogeneous K := fun a => by
          simpa using (MvPolynomial.isHomogeneous_X ℂ a).pow K
        exact ((hX (τ 0)).mul (hP_j_hom (τ 1))).sub ((hX (τ 1)).mul (hP_j_hom (τ 0)))
      dsimp only [J_n, concreteCentreIdeal]
      rw [mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hhom]
      rw [Submodule.mem_iInf]
      intro lam
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [P_j, map_sub, map_mul, map_pow, M.phi_X, M.basisSec_zero, one_pow, one_mul]
      have h1 := congrFun (hQ_j_eq (τ 1)) lam
      have h0 := congrFun (hQ_j_eq (τ 0)) lam
      rw [h1, h0]
      ring
    have hmk0 : (Submodule.Quotient.mk
        ((MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ K * P_j (τ 1) -
          (MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ K * P_j (τ 0)) : PolyRing ℂ M.N ⧸ J_n) = 0 :=
      (Submodule.Quotient.mk_eq_zero J_n).mpr hdiff_J
    have heq_sub :
        ((MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ K) •
          (Submodule.Quotient.mk (P_j (τ 1)) : PolyRing ℂ M.N ⧸ J_n) =
        ((MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ K) •
          (Submodule.Quotient.mk (P_j (τ 0)) : PolyRing ℂ M.N ⧸ J_n) := by
      apply sub_eq_zero.mp
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
      exact hmk0
    have hmul := congrArg (fun x : PolyRing ℂ M.N ⧸ J_n => (simplexProd ℂ τ ^ K) • x) heq_sub
    exact hmul
  refine ⟨⟨c, hcocycle⟩, ?_⟩
  have heval := globalQuotToLocal_eq_of_rep M P d₀ d_aff g n ⟨c, hcocycle⟩ K (P_j 0)
    (hP_j_hom 0) (by
      change (c (vertexSimplex 0)).val = _
      rfl)
  rw [heval]
  funext lam
  rw [hP_j_phi 0]
  have h0 := congrFun (hQ_j_eq 0) lam
  rw [h0, M.basisSec_zero, map_one, one_pow, one_mul]

/-- **Required Theorem 3 (`concrete_jet_surjectivity_of_H1_zero`):**
Combining:
1. `ConcreteProjectiveModel` (`Sym^n S_W(R) ⊆ S_W(n * R)`),
2. `concrete_localToFormal_surjective` (concrete formal power series expansion at each non-2-torsion
   centre `P_λ` surjects onto `ℂ[[X_0, ..., X_m]] ⧸ centreMonomialIdeal^n`),
3. `globalQuotToLocal_surjective` (Chinese Remainder Theorem + affine chart `D_+(X_0)`), and
4. `RelativeBlowupVanishing.jet_surjectivity_of_H1_ideal_pow_zero`:

whenever `H^1(ℙ^N, \widetilde{J_n}(n)) = 0` (i.e.
`Subsingleton (CechH 1 (GradedSModule.twist (gradedSubmodule (GradedSModule.polyModule ℂ M.N) J_n hJ_n) (n : ℤ)))`),
BOTH `ev_unif` and `ev_formal` are **surjective** on
`polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)`. -/
theorem concrete_jet_surjectivity_of_H1_zero
    {m : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (n : ℕ)
    (hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n))
        (n : ℤ))))
    (ev_unif ev_formal :
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R), ∀ lam : Λ,
      ev_formal s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1)))
    (hintertwine : ∀ s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R),
      ev_formal s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif s)) :
    Function.Surjective ev_unif ∧ Function.Surjective ev_formal := by
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  have hcomp :=
    RelativeBlowupVanishing.jet_surjectivity_of_H1_ideal_pow_zero
      (N := M.N) (m := m) (A_int := A_int) (B_int := B_int) (A_c := A_c) (B_c := B_c)
      (SymSpace := MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n)
      J_n hJ_n n n hH1
      LinearMap.id Function.surjective_id
      P hP d₀ d_aff g hg v hv hv0 R d_all hd_all
      (globalQuotToLocal M P d₀ d_aff g n)
      (globalQuotToLocal_surjective M hphi P hP d₀ d_aff g hg n)
      (fun lam => concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
        (d_all lam) (hd0 lam) (hds lam) n)
      (fun lam => concrete_localToFormal_surjective (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
        (d_all lam) (hd0 lam) (hds lam) n)
      (fun p => ev_unif (M.phiHomogeneous n p))
      (fun p => ev_formal (M.phiHomogeneous n p))
      (fun p lam => by
        rw [hev_formal (M.phiHomogeneous n p) lam]
        have hgl := congrFun (globalQuotToLocal_comp_polyDegToCechH0 M P d₀ d_aff g n p) lam
        simpa [ConcreteProjectiveModel.phiHomogeneous] using
          congrArg (fun x => centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
            (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
              (d_all lam) (hd0 lam) (hds lam) n x)) hgl.symm)
      (fun p => hintertwine (M.phiHomogeneous n p))
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨p, hp⟩ := hcomp.1 y
    exact ⟨M.phiHomogeneous n p, hp⟩
  · intro y
    obtain ⟨p, hp⟩ := hcomp.2 y
    exact ⟨M.phiHomogeneous n p, hp⟩

/-- Canonical specialization of `concrete_jet_surjectivity_of_H1_zero` using
`ConcreteProjectiveModel.mkCanonical` whenever `3 * w₀ ≤ R` and `∀ i, w i ≤ R`. -/
theorem canonical_jet_surjectivity_of_H1_zero
    {m : ℕ} {A_int B_int : ℤ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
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
    (n : ℕ)
    (hH1 : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule
          (GradedSModule.polyModule ℂ
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
          (concreteCentreIdeal
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n)
          (concreteCentreIdeal_isGradedSubmodule
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g n))
        (n : ℤ))))
    (ev_unif ev_formal :
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R), ∀ lam : Λ,
      ev_formal s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1)))
    (hintertwine : ∀ s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R),
      ev_formal s = piReparamWeightedJet A_int B_int v hv0 ((n : ℝ) * R) (ev_unif s)) :
    Function.Surjective ev_unif ∧ Function.Surjective ev_formal :=
  concrete_jet_surjectivity_of_H1_zero hw₀ hw hR
    (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
    (ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw)
    P hP hy₀ d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all n hH1
    ev_unif ev_formal hev_formal hintertwine

end ConcreteJetSurjectivity

end EllipticLog.ConcreteBlowupAmpleness
