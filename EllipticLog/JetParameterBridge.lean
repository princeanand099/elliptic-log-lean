import EllipticLog.SectionSpaceEquiv
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.RelativeBlowupVanishing
import EllipticLog.FormalToUnifEquiv
import EllipticLog.FormalJetIntertwining
import EllipticLog.ConcreteEvalAndRowExpansion
import EllipticLog.OriginPeriodEval
import EllipticLog.BlowupIntersectionSystem

/-!
# Ideal-Power Surjectivity Transfer and Formal Parameter-Change Jet Bridge

This module constructs two zero-`sorry` bridges connecting the blow-up cohomology vanishing
machinery (`BlowupIntersectionSystem`, `ConcreteBlowupAmpleness`, `RelativeBlowupVanishing`) to
the concrete formal jet evaluation maps (`SectionSpaceEquiv`, `ConcreteEvalAndRowExpansion`,
`OriginPeriodEval`):

1. **Ideal-Power `J_1 ^ n ≤ J_n` Surjectivity Transfer
   (`concrete_jet_surjectivity_of_H1_J1_pow_zero`, `canonical_jet_surjectivity_of_H1_J1_pow_zero`):**
   - Using `BlowupIntersectionSystem.concreteCentreIdeal_pow_le` (`J_1 ^ n ≤ J_n`), proves that
     `Subsingleton (CechH 1 (GradedSModule.twist (gradedSubmodule (polyModule ℂ M.N) (J_1 ^ n) ...) (n : ℤ)))`
     ALREADY implies surjectivity of BOTH `ev_unif` and `ev_formal` on
     `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)` (without needing the reverse
     inclusion `J_n ≤ J_1 ^ n`), by constructing an explicit global Čech 0-cocycle lift on
     `Proj(S / J_1 ^ n)` supported on `D_+(X_0)`.

2. **Parameter-Change Equivalence
   (`surjective_polarEvFormal_of_jet_surjective`, `surjective_concreteEvFormal_of_jet_surjective`,
    `surjective_polarOriginEvFormal_of_jet_surjective`, `surjective_originEvFormal_of_jet_surjective`):**
   - **Non-torsion branch:** For `Q_l = (X_l, Y_l, Z_l)` on `Y² Z = X³ + A X Z² + B Z³` with
     `Y_l ≠ 0, Z_l ≠ 0`, `x_l = X_l / Z_l`, `y_l = Y_l / Z_l`, proves that
     `t_l(z) := (F0Formal / F2Formal) - x_l` has `t_l(0) = 0` and `coeff 1 t_l = 2 y_l ≠ 0`,
     identifies `F1Formal / F2Formal = yPowerSeries(t_l(z))`, and proves that when `g_{l, i}` is
     the Taylor truncation of `ℓ(z(x - x_l))` to degree `< H / v₀`, the induced change of
     variables is a **bijective** (invertible lower-triangular) linear automorphism on
     `WeightedJetIdx v H → ℂ`, transferring surjectivity of `ev_formal` directly to
     `SectionSpaceEquiv.polarEvFormal` and `ConcreteEvalAndRowExpansion.concreteEvFormal`.
   - **Origin-centered period branch:** Shows that `SectionSpaceEquiv.polarOriginEvFormal` (and
     hence `OriginPeriodEval.originEvFormal`) is surjective whenever the weighted jet map around
     the `K` centres `(0, c_{l,1}, ..., c_{l,m})` in `(z, X_1, ..., X_m)` is surjective.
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
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.EllipticCurveInequality
open EllipticLog.SimplexAsymptotics
open EllipticLog.FormalToUnifEquiv
open EllipticLog.TruncatedEvalMap
open EllipticLog.ConcreteEvalAndRowExpansion
open EllipticLog.OriginPeriodEval
open EllipticLog.SectionSpaceEquiv

namespace EllipticLog.JetParameterBridge

/-! ### Section 1: Ideal-Power `J_1 ^ n ≤ J_n` Surjectivity Transfer -/

section IdealPowerTransfer

/-- For two homogeneous ideals `J ≤ K` of `PolyRing ℂ N`, the canonical graded quotient
epimorphism `S ⧸ J → S ⧸ K` as a `GradedSHom`. -/
def gradedQuotientFactor {N : ℕ}
    {J K : Ideal (PolyRing ℂ N)}
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hK : IsGradedSubmodule (GradedSModule.polyModule ℂ N) K)
    (hle : J ≤ K) :
    GradedSHom
      (gradedQuotient (GradedSModule.polyModule ℂ N) J hJ)
      (gradedQuotient (GradedSModule.polyModule ℂ N) K hK) where
  toLinearMap := Submodule.factor hle
  map_piece d := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma gradedQuotientFactor_comp_mk {N : ℕ}
    {J K : Ideal (PolyRing ℂ N)}
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hK : IsGradedSubmodule (GradedSModule.polyModule ℂ N) K)
    (hle : J ≤ K) (p : PolyRing ℂ N) :
    gradedQuotientFactor hJ hK hle
      (gradedQuotientMk (GradedSModule.polyModule ℂ N) J hJ p) =
    gradedQuotientMk (GradedSModule.polyModule ℂ N) K hK p :=
  rfl

/-- Affine-chart restriction map from `CechH0 ((S ⧸ J_1 ^ n)(n))` to
`Π λ, R_EA ⧸ (centreWeightedIdeal (P λ) ... ^ n)`, factored through `J_1 ^ n ≤ J_n`. -/
def globalQuotToLocalPow {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (c : CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ M.N)
      (concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
      (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n)).twist
        (n : ℤ))) :
    ∀ lam : Λ, R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) :=
  globalQuotToLocal M P d₀ d_aff g n
    (cechH0Map
      ((gradedQuotientFactor
        (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n)
        (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n)
        (concreteCentreIdeal_pow_le M P d₀ d_aff g n)).twist (n : ℤ))
      c)

theorem globalQuotToLocalPow_comp_polyDegToCechH0 {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A B m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n) :
    globalQuotToLocalPow M P d₀ d_aff g n
      (cechH0Map
        ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
          (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n)).twist
            (n : ℤ))
        (polyDegToCechH0 ℂ M.N n p)) =
    fun lam => Ideal.Quotient.mk
      (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p.1) := by
  let hJ₁_pow := isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  let hle := concreteCentreIdeal_pow_le M P d₀ d_aff g n
  have hcomp_c :
      cechH0Map ((gradedQuotientFactor hJ₁_pow hJ_n hle).twist (n : ℤ))
        (cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g 1 ^ n) hJ₁_pow).twist (n : ℤ))
          (polyDegToCechH0 ℂ M.N n p)) =
      cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n) hJ_n).twist (n : ℤ))
        (polyDegToCechH0 ℂ M.N n p) := by
    apply Subtype.ext
    funext σ
    ext
    let pM : ((GradedSModule.polyModule ℂ M.N).twist (n : ℤ)).carrier := p.1
    change LocDegZero.mapLoc ((gradedQuotientFactor hJ₁_pow hJ_n hle).twist (n : ℤ)) σ
        (LocDegZero.mapLoc ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
            (concreteCentreIdeal M P d₀ d_aff g 1 ^ n) hJ₁_pow).twist (n : ℤ)) σ
          (LocalizedModule.mk pM (simplexPow ℂ σ 0))) =
      LocDegZero.mapLoc ((gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
          (concreteCentreIdeal M P d₀ d_aff g n) hJ_n).twist (n : ℤ)) σ
        (LocalizedModule.mk pM (simplexPow ℂ σ 0))
    rw [LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
    rfl
  unfold globalQuotToLocalPow
  rw [hcomp_c]
  exact globalQuotToLocal_comp_polyDegToCechH0 M P d₀ d_aff g n p

/-- Expanding `∏ lam ∈ s, (X_j - C (c lam) * X_0) = X_j ^ s.card - X_0 * R` with `R` homogeneous
of degree `s.card - 1` whenever `s.Nonempty`. -/
private lemma prod_X_sub_C_mul_X0_eq {N : ℕ} {Λ : Type*}
    (j : Fin (N + 1)) (c : Λ → ℂ) (s : Finset Λ) :
    ∃ R : PolyRing ℂ N,
      (s.Nonempty → R.IsHomogeneous (s.card - 1)) ∧
      (∏ lam ∈ s, ((MvPolynomial.X j : PolyRing ℂ N) - MvPolynomial.C (c lam) * MvPolynomial.X 0)) =
        (MvPolynomial.X j : PolyRing ℂ N) ^ s.card - (MvPolynomial.X 0 : PolyRing ℂ N) * R := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun h => False.elim (Finset.not_nonempty_empty h), ?_⟩
    simp
  | @insert a s ha ih =>
    rcases ih with ⟨R, hR_hom, hR_eq⟩
    let R' : PolyRing ℂ N :=
      (MvPolynomial.X j : PolyRing ℂ N) * R +
        MvPolynomial.C (c a) * (MvPolynomial.X j : PolyRing ℂ N) ^ s.card -
        MvPolynomial.C (c a) * (MvPolynomial.X 0 : PolyRing ℂ N) * R
    refine ⟨R', ?_, ?_⟩
    · intro _
      rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      by_cases hs : s.Nonempty
      · have hR_h := hR_hom hs
        have hcard : 1 ≤ s.card := Finset.card_pos.mpr hs
        have hXj : (MvPolynomial.X j : PolyRing ℂ N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
        have hX0 : (MvPolynomial.X 0 : PolyRing ℂ N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
        have hCa : (MvPolynomial.C (c a) : PolyRing ℂ N).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
        have h1 : ((MvPolynomial.X j : PolyRing ℂ N) * R).IsHomogeneous s.card := by
          have h := hXj.mul hR_h
          rwa [Nat.add_sub_of_le hcard] at h
        have h2 : (MvPolynomial.C (c a) * (MvPolynomial.X j : PolyRing ℂ N) ^ s.card).IsHomogeneous s.card := by
          have h := hCa.mul (by simpa using hXj.pow s.card)
          simpa using h
        have h3 : (MvPolynomial.C (c a) * (MvPolynomial.X 0 : PolyRing ℂ N) * R).IsHomogeneous s.card := by
          have h := (hCa.mul hX0).mul hR_h
          simp only [zero_add] at h
          rwa [Nat.add_sub_of_le hcard] at h
        exact (h1.add h2).sub h3
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        have hR0 : (MvPolynomial.X 0 : PolyRing ℂ N) * R = 0 := by
          have h1 : (1 : PolyRing ℂ N) = 1 - MvPolynomial.X 0 * R := by simpa using hR_eq
          linear_combination h1
        have hR_zero : R = 0 := by
          have hne : (MvPolynomial.X 0 : PolyRing ℂ N) ≠ 0 := MvPolynomial.X_ne_zero 0
          exact (mul_eq_zero.mp hR0).resolve_left hne
        simp only [R', hR_zero, mul_zero, zero_add, sub_zero, Finset.card_empty, pow_zero, mul_one]
        exact MvPolynomial.isHomogeneous_C _ _
    · rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hR_eq]
      dsimp only [R']
      rw [pow_succ']
      ring

/-- Raising `X_j ^ d - X_0 * R` (with `d ≥ 1` and `R` homogeneous of degree `d - 1`) to any power
`E ≥ 1` yields `X_j ^ (d * E) - X_0 * S` with `S` homogeneous of degree `d * E - 1`. -/
private lemma pow_sub_X0_mul_eq {N : ℕ} (j : Fin (N + 1)) {d : ℕ} (hd : 1 ≤ d)
    (R : PolyRing ℂ N) (hR : R.IsHomogeneous (d - 1)) :
    ∀ E : ℕ, 1 ≤ E →
      ∃ S : PolyRing ℂ N,
        S.IsHomogeneous (d * E - 1) ∧
        ((MvPolynomial.X j : PolyRing ℂ N) ^ d - (MvPolynomial.X 0 : PolyRing ℂ N) * R) ^ E =
          (MvPolynomial.X j : PolyRing ℂ N) ^ (d * E) - (MvPolynomial.X 0 : PolyRing ℂ N) * S := by
  intro E hE
  induction E with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨R, by simpa using hR, by simp⟩
    | succ k' =>
      rcases ih (by omega) with ⟨S, hS_hom, hS_eq⟩
      let S' : PolyRing ℂ N :=
        (MvPolynomial.X j : PolyRing ℂ N) ^ d * S +
          R * (MvPolynomial.X j : PolyRing ℂ N) ^ (d * (k' + 1)) -
          (MvPolynomial.X 0 : PolyRing ℂ N) * R * S
      refine ⟨S', ?_, ?_⟩
      · have hXj : (MvPolynomial.X j : PolyRing ℂ N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ j
        have hX0 : (MvPolynomial.X 0 : PolyRing ℂ N).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
        have hXj_d : ((MvPolynomial.X j : PolyRing ℂ N) ^ d).IsHomogeneous d := by
          simpa using hXj.pow d
        have hXj_dk : ((MvPolynomial.X j : PolyRing ℂ N) ^ (d * (k' + 1))).IsHomogeneous (d * (k' + 1)) := by
          simpa using hXj.pow (d * (k' + 1))
        have hd_mul : 1 ≤ d * (k' + 1) := by nlinarith
        have hd_mul2 : 1 ≤ d * (k' + 2) := by nlinarith
        have h1 : ((MvPolynomial.X j : PolyRing ℂ N) ^ d * S).IsHomogeneous (d * (k' + 2) - 1) := by
          have h := hXj_d.mul hS_hom
          have hdeg : d + (d * (k' + 1) - 1) = d * (k' + 2) - 1 := by
            zify [hd_mul, hd_mul2]; ring
          rwa [hdeg] at h
        have h2 : (R * (MvPolynomial.X j : PolyRing ℂ N) ^ (d * (k' + 1))).IsHomogeneous (d * (k' + 2) - 1) := by
          have h := hR.mul hXj_dk
          have hdeg : (d - 1) + d * (k' + 1) = d * (k' + 2) - 1 := by
            zify [hd, hd_mul2]; ring
          rwa [hdeg] at h
        have h3 : ((MvPolynomial.X 0 : PolyRing ℂ N) * R * S).IsHomogeneous (d * (k' + 2) - 1) := by
          have h := (hX0.mul hR).mul hS_hom
          have hdeg : 1 + (d - 1) + (d * (k' + 1) - 1) = d * (k' + 2) - 1 := by
            zify [hd, hd_mul, hd_mul2]; ring
          rwa [hdeg] at h
        exact (h1.add h2).sub h3
      · rw [pow_succ', hS_eq]
        dsimp only [S']
        rw [show d * (k' + 2) = d + d * (k' + 1) by ring, pow_add]
        ring

/-- **Surjectivity of `globalQuotToLocalPow`:**
Whenever `M.phi` is surjective and the centres `P : Λ → AffinePoint ℂ A B m` are pairwise distinct,
`globalQuotToLocalPow` is **surjective** from `CechH0 ((S ⧸ J_1 ^ n)(n))` onto
`Π λ, R_EA ⧸ (centreWeightedIdeal (P λ) ... ^ n)` (without needing `J_n ≤ J_1 ^ n`). -/
theorem globalQuotToLocalPow_surjective {A B : ℂ} {m : ℕ} {w₀ : ℝ} {hw₀ : 0 < w₀}
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A B m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A B m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Function.Surjective (globalQuotToLocalPow M P d₀ d_aff g n) := by
  intro q_ea
  let J₁ := concreteCentreIdeal M P d₀ d_aff g 1
  let hJ₁ := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1
  let J₁_pow := J₁ ^ n
  let hJ₁_pow := isGradedSubmodule_pow J₁ hJ₁ n
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hJ_n := concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g n
  let hle : J₁_pow ≤ J_n := concreteCentreIdeal_pow_le M P d₀ d_aff g n
  let M_quot := (gradedQuotient (GradedSModule.polyModule ℂ M.N) J₁_pow hJ₁_pow).twist (n : ℤ)
  -- Trivial cases: `Λ` empty or `n = 0`
  by_cases hΛ : Nonempty Λ
  swap
  · refine ⟨0, ?_⟩
    funext lam
    exact False.elim (hΛ ⟨lam⟩)
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    funext lam
    have htop : centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ 0 = ⊤ := by
      rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R_EA A B m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ 0)) := by
      rw [htop]
      exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  -- Step 1: Lift `q_ea` to a homogeneous polynomial `F` of degree `K + n` via CRT + `M.phi`
  have hcrt := ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow
    P hP d₀ d_aff g hg n
  obtain ⟨r_ea, hr_ea⟩ := hcrt q_ea
  obtain ⟨f_poly, hf_poly⟩ := hphi r_ea
  let K : ℕ := f_poly.totalDegree
  obtain ⟨F, hF_hom, hF_phi⟩ := exists_homogeneous_phi_eq M f_poly (K + n) (Nat.le_add_right K n)
  have hF_q : (fun lam : Λ =>
      Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi F)) =
      q_ea := by
    rw [hF_phi, hf_poly]
    exact hr_ea
  -- Step 2: Uniform exponent `M_exp` so `L_j ^ M_exp ∈ J₁`, hence `L_j ^ (M_exp * n) ∈ J₁ ^ n`
  let M_exp : ℕ := (Finset.univ.sup fun lam : Λ => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1) + 1
  have hM_exp_ge : ∀ lam : Λ, 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1 ≤ M_exp := fun lam =>
    le_trans (Finset.le_sup (f := fun lam : Λ => 2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1)
      (Finset.mem_univ lam)) (Nat.le_succ _)
  let E : ℕ := M_exp * n
  have hE1 : 1 ≤ E := by
    have hM1 : 1 ≤ M_exp := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.mul_le_mul hM1 hn1
  let d : ℕ := Fintype.card Λ
  have hd1 : 1 ≤ d := Fintype.card_pos_iff.mpr hΛ
  -- Step 3: For each chart `j`, construct `S_j` homogeneous of degree `d * E - 1` with
  -- `X_j ^ (d * E) - X_0 * S_j ∈ J₁ ^ n`
  have hS_exists : ∀ j : Fin (M.N + 1), ∃ S : PolyRing ℂ M.N,
      S.IsHomogeneous (d * E - 1) ∧
      (MvPolynomial.X j : PolyRing ℂ M.N) ^ (d * E) - (MvPolynomial.X 0 : PolyRing ℂ M.N) * S ∈ J₁_pow := by
    intro j
    let c : Λ → ℂ := fun lam => evalPoint (P lam) (M.basisSec j)
    let L_j : PolyRing ℂ M.N :=
      ∏ lam : Λ, ((MvPolynomial.X j : PolyRing ℂ M.N) - MvPolynomial.C (c lam) * MvPolynomial.X 0)
    have hL_hom : L_j.IsHomogeneous d := by
      have hfin : ∀ s : Finset Λ,
          (∏ lam ∈ s, ((MvPolynomial.X j : PolyRing ℂ M.N) -
            MvPolynomial.C (c lam) * MvPolynomial.X 0)).IsHomogeneous s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (M.N + 1)) ℂ
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hlin : ((MvPolynomial.X j : PolyRing ℂ M.N) -
              MvPolynomial.C (c a) * MvPolynomial.X 0).IsHomogeneous 1 := by
            have h1 := MvPolynomial.isHomogeneous_X ℂ j
            have h2 := (MvPolynomial.isHomogeneous_C (Fin (M.N + 1)) (c a)).mul
              (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
            simpa using h1.sub h2
          have hmul := hlin.mul ih
          rwa [Nat.add_comm 1 s.card] at hmul
      exact hfin Finset.univ
    have hL_mem_J1 : L_j ^ M_exp ∈ J₁ := by
      have hpow_hom : (L_j ^ M_exp).IsHomogeneous (d * M_exp) := hL_hom.pow M_exp
      dsimp only [J₁, concreteCentreIdeal]
      rw [mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hpow_hom, Submodule.mem_iInf]
      intro lam
      rw [pow_one, map_pow]
      have hL_max : M.phi L_j ∈ maxIdeal (P lam) := by
        dsimp only [L_j]
        rw [map_prod]
        have hfac : M.phi ((MvPolynomial.X j : PolyRing ℂ M.N) -
            MvPolynomial.C (c lam) * MvPolynomial.X 0) ∈ maxIdeal (P lam) := by
          change evalPoint (P lam) (M.phi ((MvPolynomial.X j : PolyRing ℂ M.N) -
            MvPolynomial.C (c lam) * MvPolynomial.X 0)) = 0
          simp [map_sub, map_mul, M.phi_X, M.phi_C, M.basisSec_zero, c]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lam)]
        exact Ideal.mul_mem_right _ _ hfac
      have hpow_max : (M.phi L_j) ^ M_exp ∈ (maxIdeal (P lam)) ^ M_exp :=
        Ideal.pow_mem_pow hL_max M_exp
      exact maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
        (Ideal.pow_le_pow_right (hM_exp_ge lam) hpow_max)
    have hL_E_mem : L_j ^ E ∈ J₁_pow := by
      dsimp only [J₁_pow, E]
      rw [pow_mul]
      exact Ideal.pow_mem_pow hL_mem_J1 n
    obtain ⟨R_j, hR_j_hom, hR_j_eq⟩ := prod_X_sub_C_mul_X0_eq j c Finset.univ
    have hR_j_h : R_j.IsHomogeneous (d - 1) := hR_j_hom Finset.univ_nonempty
    obtain ⟨S_j, hS_j_hom, hS_j_eq⟩ := pow_sub_X0_mul_eq j hd1 R_j hR_j_h E hE1
    refine ⟨S_j, hS_j_hom, ?_⟩
    have hL_eq : L_j = (MvPolynomial.X j : PolyRing ℂ M.N) ^ d - (MvPolynomial.X 0 : PolyRing ℂ M.N) * R_j :=
      hR_j_eq
    rw [← hS_j_eq, ← hL_eq]
    exact hL_E_mem
  choose S_j hS_j_hom hS_j_mem using hS_exists
  -- Step 4: For each `j`, `X_j ^ (d * E * K) ≡ X_0 ^ K * S_j ^ K (mod J₁ ^ n)`
  let M_deg : ℕ := d * E * K
  have hcong : ∀ j : Fin (M.N + 1),
      Ideal.Quotient.mk J₁_pow ((MvPolynomial.X j : PolyRing ℂ M.N) ^ M_deg) =
      Ideal.Quotient.mk J₁_pow ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ K * (S_j j) ^ K) := by
    intro j
    have h1 : Ideal.Quotient.mk J₁_pow ((MvPolynomial.X j : PolyRing ℂ M.N) ^ (d * E)) =
        Ideal.Quotient.mk J₁_pow ((MvPolynomial.X 0 : PolyRing ℂ M.N) * S_j j) :=
      Ideal.Quotient.eq.mpr (hS_j_mem j)
    have hK := congrArg (fun x => x ^ K) h1
    simp only [← map_pow, mul_pow, ← pow_mul] at hK
    exact hK
  -- Step 5: Build the Čech 0-cocycle `c` with `c (vertexSimplex j) = (S_j ^ K * F) / X_j ^ M_deg`
  let P_j : Fin (M.N + 1) → PolyRing ℂ M.N := fun j => (S_j j) ^ K * F
  have hP_j_hom : ∀ j : Fin (M.N + 1), (P_j j).IsHomogeneous (M_deg + n) := by
    intro j
    have h1 : ((S_j j) ^ K).IsHomogeneous ((d * E - 1) * K) := (hS_j_hom j).pow K
    have h2 := h1.mul hF_hom
    have hdeg : (d * E - 1) * K + (K + n) = M_deg + n := by
      have hdE : 1 ≤ d * E := Nat.mul_le_mul hd1 hE1
      dsimp only [M_deg]
      zify [hdE]
      ring
    rwa [hdeg] at h2
  have hP_j_mem : ∀ σ : Simplex M.N 0,
      mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) (P_j (σ 0)) ∈ M_quot.piece ((M_deg : ℤ) * (0 + 1)) := by
    intro σ
    refine ⟨P_j (σ 0), ?_, rfl⟩
    have hnn : (0 : ℤ) ≤ (M_deg : ℤ) * (0 + 1) + (n : ℤ) := by omega
    have htoNat : ((M_deg : ℤ) * (0 + 1) + (n : ℤ)).toNat = M_deg + n := by omega
    change P_j (σ 0) ∈ (if 0 ≤ (M_deg : ℤ) * (0 + 1) + (n : ℤ) then
      MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ ((M_deg : ℤ) * (0 + 1) + (n : ℤ)).toNat
      else ⊥)
    simp only [hnn, ↓reduceIte, htoNat]
    exact hP_j_hom (σ 0)
  let c : CechCochain M_quot 0 := fun σ =>
    LocDegZero.mkFrac (M := M_quot) M_deg (mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) (P_j (σ 0))) (hP_j_mem σ)
  have hcocycle : cechDiff M_quot 0 c = 0 := by
    ext τ
    change (∑ r : Fin 2, ((-1 : ℂ) ^ (r : ℕ)) •
      LocDegZero.resMap M_quot τ r (c (face τ r))).val = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      LocDegZero.val_add, LocDegZero.val_neg]
    rw [add_neg_eq_zero]
    change LocDegZero.resLoc M_quot τ 0
        (LocalizedModule.mk (mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) (P_j (face τ 0 0)))
          (simplexPow ℂ (face τ 0) M_deg)) =
      LocDegZero.resLoc M_quot τ 1
        (LocalizedModule.mk (mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) (P_j (face τ 1 0)))
          (simplexPow ℂ (face τ 1) M_deg))
    rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
    have hf0 : face τ 0 0 = τ 1 := rfl
    have hf1 : face τ 1 0 = τ 0 := rfl
    rw [hf0, hf1]
    have hdiff_eq :
        Ideal.Quotient.mk J₁_pow ((MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ M_deg * P_j (τ 1)) =
        Ideal.Quotient.mk J₁_pow ((MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ M_deg * P_j (τ 0)) := by
      dsimp only [P_j]
      simp only [map_mul]
      rw [hcong (τ 0), hcong (τ 1)]
      simp only [map_mul]
      ring
    have heq_sub :
        ((MvPolynomial.X (τ 0) : PolyRing ℂ M.N) ^ M_deg) •
          (Submodule.Quotient.mk (P_j (τ 1)) : PolyRing ℂ M.N ⧸ J₁_pow) =
        ((MvPolynomial.X (τ 1) : PolyRing ℂ M.N) ^ M_deg) •
          (Submodule.Quotient.mk (P_j (τ 0)) : PolyRing ℂ M.N ⧸ J₁_pow) := hdiff_eq
    exact congrArg (fun x : PolyRing ℂ M.N ⧸ J₁_pow => (simplexProd ℂ τ ^ M_deg) • x) heq_sub
  refine ⟨⟨c, hcocycle⟩, ?_⟩
  -- Step 6: Evaluate `globalQuotToLocalPow` on `⟨c, hcocycle⟩` via `F / X_0 ^ K`
  unfold globalQuotToLocalPow
  have hval_F :
      ((cechH0Map ((gradedQuotientFactor hJ₁_pow hJ_n hle).twist (n : ℤ)) ⟨c, hcocycle⟩).1
        (vertexSimplex 0)).val =
      LocalizedModule.mk (mkGradedQuot J_n hJ_n (n : ℤ) F) (simplexPow ℂ (vertexSimplex 0) K) := by
    change LocDegZero.mapLoc ((gradedQuotientFactor hJ₁_pow hJ_n hle).twist (n : ℤ)) (vertexSimplex 0)
        (LocalizedModule.mk (mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) (P_j 0))
          (simplexPow ℂ (vertexSimplex 0) M_deg)) = _
    rw [LocDegZero.mapLoc_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul, simplexProd_vertexSimplex]
    change Ideal.Quotient.mk J_n ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ K * ((S_j 0) ^ K * F)) =
      Ideal.Quotient.mk J_n ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ M_deg * F)
    rw [Ideal.Quotient.eq]
    apply hle
    rw [← Ideal.Quotient.eq]
    simp only [map_mul, ← mul_assoc]
    rw [hcong 0]
    simp only [map_mul]
  rw [globalQuotToLocal_eq_of_rep M P d₀ d_aff g n _ K F hF_hom hval_F]
  exact hF_q

/-- **Concrete Ideal-Power `J_1 ^ n ≤ J_n` Surjectivity Transfer
(`concrete_jet_surjectivity_of_H1_J1_pow_zero`):**
Vanishing of `H^1(ℙ^N, \widetilde{J_1 ^ n}(n))` ALREADY implies surjectivity of BOTH `ev_unif`
and `ev_formal` on `polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R)` (without needing
the reverse inclusion `J_n ≤ J_1 ^ n`). -/
theorem concrete_jet_surjectivity_of_H1_J1_pow_zero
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
          (concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
          (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n))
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
  let J₁_pow := concreteCentreIdeal M P d₀ d_aff g 1 ^ n
  let hJ₁_pow := isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n
  have hcomp :=
    RelativeBlowupVanishing.jet_surjectivity_of_H1_ideal_pow_zero
      (N := M.N) (m := m) (A_int := A_int) (B_int := B_int) (A_c := A_c) (B_c := B_c)
      (SymSpace := MvPolynomial.homogeneousSubmodule (Fin (M.N + 1)) ℂ n)
      J₁_pow hJ₁_pow n n hH1
      LinearMap.id Function.surjective_id
      P hP d₀ d_aff g hg v hv hv0 R d_all hd_all
      (globalQuotToLocalPow M P d₀ d_aff g n)
      (globalQuotToLocalPow_surjective M hphi P hP d₀ d_aff g hg n)
      (fun lam => concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
        (d_all lam) (hd0 lam) (hds lam) n)
      (fun lam => concrete_localToFormal_surjective (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
        (d_all lam) (hd0 lam) (hds lam) n)
      (fun p => ev_unif (M.phiHomogeneous n p))
      (fun p => ev_formal (M.phiHomogeneous n p))
      (fun p lam => by
        rw [hev_formal (M.phiHomogeneous n p) lam]
        have hgl := congrFun (globalQuotToLocalPow_comp_polyDegToCechH0 M P d₀ d_aff g n p) lam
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

/-- **Canonical Ideal-Power `J_1 ^ n ≤ J_n` Surjectivity Transfer
(`canonical_jet_surjectivity_of_H1_J1_pow_zero`):**
Canonical specialization of `concrete_jet_surjectivity_of_H1_J1_pow_zero` using
`ConcreteProjectiveModel.mkCanonical` whenever `3 * w₀ ≤ R` and `∀ i, w i ≤ R`. -/
theorem canonical_jet_surjectivity_of_H1_J1_pow_zero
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
            (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1 ^ n)
          (isGradedSubmodule_pow _
            (concreteCentreIdeal_isGradedSubmodule
              (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) P d₀ d_aff g 1) n))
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
  concrete_jet_surjectivity_of_H1_J1_pow_zero hw₀ hw hR
    (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
    (ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw)
    P hP hy₀ d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all n hH1
    ev_unif ev_formal hev_formal hintertwine

end IdealPowerTransfer

/-! ### Section 2: General Formal Parameter Change & Triangular Jet Automorphism -/

section FormalParameterChange

/-- For any formal power series `t ∈ ℂ[[z]]` with `t(0) = 0`, `coeff k (t ^ k) = (coeff 1 t) ^ k`. -/
theorem coeff_pow_self_eq_pow {t : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff t = 0) (k : ℕ) :
    PowerSeries.coeff k (t ^ k) = (PowerSeries.coeff 1 t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
    · rw [ih]
    · intro p hp hne
      have hadd : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      · have hp1 : p.1 < k := by
          by_contra hge
          have : p.1 = k ∧ p.2 = 1 := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [coeff_pow_eq_zero_of_lt h0 hp1, zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

/-- For any formal power series `t ∈ ℂ[[z]]` with `t(0) = 0`, `reparamMatrix t T` is lower
triangular with diagonal `(coeff 1 t) ^ k`, so its determinant is `∏ k : Fin T, (coeff 1 t) ^ k`. -/
theorem reparamMatrix_det_of_coeff_one {t : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff t = 0) (T : ℕ) :
    (reparamMatrix t T).det = ∏ k : Fin T, (PowerSeries.coeff 1 t) ^ k.val := by
  rw [Matrix.det_of_isLowerTriangular (reparamMatrix t T) (reparamMatrix_isLowerTriangular h0 T)]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact coeff_pow_self_eq_pow h0 k.val

/-- If `t(0) = 0` and `coeff 1 t ≠ 0`, then `Matrix.mulVecLin (reparamMatrix t T)` is bijective. -/
theorem reparamMatrix_bijective_of_coeff_one {t : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff t = 0) (h1 : PowerSeries.coeff 1 t ≠ 0) (T : ℕ) :
    Function.Bijective (Matrix.mulVecLin (reparamMatrix t T)) := by
  let M := reparamMatrix t T
  have hdet_ne : M.det ≠ 0 := by
    rw [reparamMatrix_det_of_coeff_one h0 T]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero k.val h1
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.mulVecLin M⁻¹, ?_, ?_⟩
  · intro x
    change M⁻¹.mulVec (M.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · intro x
    change M.mulVec (M⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Fiberwise application of `reparamMatrix t` on `WeightedJetIdx v H → ℂ`. -/
def reparamFiberApplyOfSeries (t : PowerSeries ℂ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) (β : Fin m → ℕ) (k : Fin (fiberBound v H β)) : ℂ :=
  Matrix.mulVecLin (reparamMatrix t (fiberBound v H β)) (fiberVec hv0 y β) k

lemma reparamFiberApplyOfSeries_congr (t : PowerSeries ℂ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) {β₁ β₂ : Fin m → ℕ} (hβ : β₁ = β₂)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ < fiberBound v H β₁) (h₂ : k₂ < fiberBound v H β₂) :
    reparamFiberApplyOfSeries t v hv0 H y β₁ ⟨k₁, h₁⟩ =
      reparamFiberApplyOfSeries t v hv0 H y β₂ ⟨k₂, h₂⟩ := by
  subst hβ; subst hk; rfl

/-- The `ℂ`-linear automorphism on `WeightedJetIdx v H → ℂ` induced by substituting an arbitrary
formal power series `t ∈ ℂ[[z]]` (with `t(0) = 0`, `coeff 1 t ≠ 0`) on the `0`-th coordinate. -/
def reparamWeightedJetOfSeries (t : PowerSeries ℂ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    (WeightedJetIdx v H → ℂ) →ₗ[ℂ] (WeightedJetIdx v H → ℂ) where
  toFun y α :=
    reparamFiberApplyOfSeries t v hv0 H y (tailOfFinsupp α.1)
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) (tailOfFinsupp α.1)).mp (by
        simpa [consFinsupp_tail] using α.2)⟩
  map_add' y₁ y₂ := by
    funext α
    exact congrFun (map_add
      (Matrix.mulVecLin (reparamMatrix t (fiberBound v H (tailOfFinsupp α.1))))
      (fiberVec hv0 y₁ (tailOfFinsupp α.1))
      (fiberVec hv0 y₂ (tailOfFinsupp α.1))) _
  map_smul' c y := by
    funext α
    exact congrFun (map_smul
      (Matrix.mulVecLin (reparamMatrix t (fiberBound v H (tailOfFinsupp α.1))))
      c (fiberVec hv0 y (tailOfFinsupp α.1))) _

lemma reparamWeightedJetOfSeries_apply_cons (t : PowerSeries ℂ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ)
    (y : WeightedJetIdx v H → ℂ) (β : Fin m → ℕ) (k : Fin (fiberBound v H β)) :
    reparamWeightedJetOfSeries t v hv0 H y
      ⟨consFinsupp k.1 β, (vWeight_consFinsupp_lt_iff v hv0 H k.1 β).mpr k.2⟩ =
    Matrix.mulVecLin (reparamMatrix t (fiberBound v H β)) (fiberVec hv0 y β) k :=
  reparamFiberApplyOfSeries_congr t v hv0 H y (tailOfFinsupp_consFinsupp k.1 β)
    (consFinsupp_zero k.1 β) _ k.2

/-- **Bijectivity of `reparamWeightedJetOfSeries`:**
Whenever `t(0) = 0` and `coeff 1 t ≠ 0`, `reparamWeightedJetOfSeries t v hv0 H` is a `ℂ`-linear
automorphism of `WeightedJetIdx v H → ℂ`. -/
theorem reparamWeightedJetOfSeries_bijective {t : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff t = 0) (h1 : PowerSeries.coeff 1 t ≠ 0)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    Function.Bijective (reparamWeightedJetOfSeries t v hv0 H) := by
  constructor
  · intro y₁ y₂ h
    funext α
    let β := tailOfFinsupp α.1
    have hbij := reparamMatrix_bijective_of_coeff_one h0 h1 (fiberBound v H β)
    have hmul :
        Matrix.mulVecLin (reparamMatrix t (fiberBound v H β)) (fiberVec hv0 y₁ β) =
        Matrix.mulVecLin (reparamMatrix t (fiberBound v H β)) (fiberVec hv0 y₂ β) := by
      funext k
      rw [← reparamWeightedJetOfSeries_apply_cons t v hv0 H y₁ β k,
          ← reparamWeightedJetOfSeries_apply_cons t v hv0 H y₂ β k, h]
    have hveq : fiberVec hv0 y₁ β = fiberVec hv0 y₂ β := hbij.1 hmul
    let k₀ : Fin (fiberBound v H β) :=
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) β).mp (by
        simpa [β, consFinsupp_tail] using α.2)⟩
    have hk₀ := congrFun hveq k₀
    have hcons : (⟨consFinsupp k₀.1 β, (vWeight_consFinsupp_lt_iff v hv0 H k₀.1 β).mpr k₀.2⟩ :
        WeightedJetIdx v H) = α := Subtype.ext (consFinsupp_tail α.1)
    simpa only [fiberVec, hcons] using hk₀
  · intro z
    have hinv : ∀ β : Fin m → ℕ, ∃ w : Fin (fiberBound v H β) → ℂ,
        Matrix.mulVecLin (reparamMatrix t (fiberBound v H β)) w = fiberVec hv0 z β :=
      fun β => (reparamMatrix_bijective_of_coeff_one h0 h1 (fiberBound v H β)).2 (fiberVec hv0 z β)
    choose w hw using hinv
    let y : WeightedJetIdx v H → ℂ := fun α =>
      w (tailOfFinsupp α.1) ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0)
        (tailOfFinsupp α.1)).mp (by simpa [consFinsupp_tail] using α.2)⟩
    refine ⟨y, ?_⟩
    funext α
    let β := tailOfFinsupp α.1
    let k₀ : Fin (fiberBound v H β) :=
      ⟨α.1 0, (vWeight_consFinsupp_lt_iff v hv0 H (α.1 0) β).mp (by
        simpa [β, consFinsupp_tail] using α.2)⟩
    have hcons : (⟨consFinsupp k₀.1 β, (vWeight_consFinsupp_lt_iff v hv0 H k₀.1 β).mpr k₀.2⟩ :
        WeightedJetIdx v H) = α := Subtype.ext (consFinsupp_tail α.1)
    have hfiber : fiberVec hv0 y β = w β := by
      funext k
      have hcongr : ∀ (β' : Fin m → ℕ) (hβ : β' = β) (k' : ℕ) (hk : k' = k.1)
          (hlt : k' < fiberBound v H β'), w β' ⟨k', hlt⟩ = w β k := by
        rintro _ rfl _ rfl _; rfl
      exact hcongr (tailOfFinsupp (consFinsupp k.1 β)) (tailOfFinsupp_consFinsupp k.1 β)
        (consFinsupp k.1 β 0) (consFinsupp_zero k.1 β) _
    rw [← hcons, reparamWeightedJetOfSeries_apply_cons t v hv0 H y β k₀, hfiber, hw β]
    rfl

/-- Product of `reparamWeightedJetOfSeries` across centres `l : Λ` with per-centre series `t l`. -/
def piReparamWeightedJetOfSeries {Λ : Type*} (t : Λ → PowerSeries ℂ) {m : ℕ}
    (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    (Λ → WeightedJetIdx v H → ℂ) →ₗ[ℂ] (Λ → WeightedJetIdx v H → ℂ) where
  toFun y l := reparamWeightedJetOfSeries (t l) v hv0 H (y l)
  map_add' y₁ y₂ := funext fun l => map_add _ (y₁ l) (y₂ l)
  map_smul' c y := funext fun l => map_smul _ c (y l)

theorem piReparamWeightedJetOfSeries_bijective {Λ : Type*} {t : Λ → PowerSeries ℂ}
    (h0 : ∀ l, PowerSeries.constantCoeff (t l) = 0)
    (h1 : ∀ l, PowerSeries.coeff 1 (t l) ≠ 0)
    {m : ℕ} (v : Fin (m + 1) → ℝ) (hv0 : 0 < v 0) (H : ℝ) :
    Function.Bijective (piReparamWeightedJetOfSeries t v hv0 H) := by
  constructor
  · intro y₁ y₂ h
    funext l
    exact (reparamWeightedJetOfSeries_bijective (h0 l) (h1 l) v hv0 H).1 (congrFun h l)
  · intro z
    have hpull : ∀ l : Λ, ∃ y, reparamWeightedJetOfSeries (t l) v hv0 H y = z l :=
      fun l => (reparamWeightedJetOfSeries_bijective (h0 l) (h1 l) v hv0 H).2 (z l)
    choose y hy using hpull
    exact ⟨y, funext hy⟩

/-- Explicit formal power series substitution `f(T) ↦ f(t(z))` as a ring homomorphism
`PowerSeries ℂ →+* PowerSeries ℂ`, defined whenever `t(0) = 0`. -/
def substT (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0) :
    PowerSeries ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk fun k =>
    ∑ r ∈ Finset.range (k + 1), PowerSeries.coeff r f * PowerSeries.coeff k (t ^ r)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro r _ hr0
      simp [PowerSeries.coeff_one, hr0]
    · intro h0
      exfalso
      exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
  map_zero' := by
    ext k
    simp [PowerSeries.coeff_mk]
  map_add' f g := by
    ext k
    simp only [map_add, PowerSeries.coeff_mk, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hlhs :
        (∑ r ∈ Finset.range (k + 1),
          PowerSeries.coeff r (f * g) * PowerSeries.coeff k (t ^ r)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ a ∈ Finset.range (p.1 + 1),
            ∑ b ∈ Finset.range (p.2 + 1),
              PowerSeries.coeff a f * PowerSeries.coeff b g *
                (PowerSeries.coeff p.1 (t ^ a) * PowerSeries.coeff p.2 (t ^ b)) := by
      have h1 :
          (∑ r ∈ Finset.range (k + 1),
            PowerSeries.coeff r (f * g) * PowerSeries.coeff k (t ^ r)) =
          ∑ r ∈ Finset.range (k + 1),
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
                PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
                  (PowerSeries.coeff p.1 (t ^ q.1) * PowerSeries.coeff p.2 (t ^ q.2)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_add : q.1 + q.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        rw [← hq_add, pow_add, PowerSeries.coeff_mul, Finset.mul_sum]
      have hswap :
          (∑ r ∈ Finset.range (k + 1),
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
                PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
                  (PowerSeries.coeff p.1 (t ^ q.1) * PowerSeries.coeff p.2 (t ^ q.2))) =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            ∑ r ∈ Finset.range (k + 1),
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
                PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
                  (PowerSeries.coeff p.1 (t ^ q.1) * PowerSeries.coeff p.2 (t ^ q.2)) := by
        trans (∑ r ∈ Finset.range (k + 1),
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
                PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
                  (PowerSeries.coeff p.1 (t ^ q.1) * PowerSeries.coeff p.2 (t ^ q.2)))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [h1, hswap]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_add : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      let F : ℕ × ℕ → ℂ := fun q =>
        PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g *
          (PowerSeries.coeff p.1 (t ^ q.1) * PowerSeries.coeff p.2 (t ^ q.2))
      have hF_zero : ∀ q : ℕ × ℕ, ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) → F q = 0 := by
        intro q hq
        dsimp only [F]
        by_cases h1 : q.1 ≤ p.1
        · have h2 : p.2 < q.2 := by omega
          rw [coeff_pow_eq_zero_of_lt ht h2, mul_zero, mul_zero]
        · have h1' : p.1 < q.1 := by omega
          rw [coeff_pow_eq_zero_of_lt ht h1', zero_mul, mul_zero]
      have hrect :
          (∑ a ∈ Finset.range (p.1 + 1), ∑ b ∈ Finset.range (p.2 + 1), F (a, b)) =
          ∑ q ∈ (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)), F q := by
        rw [Finset.sum_product]
      have hbi :
          (∑ q ∈ (Finset.range (k + 1)).biUnion (fun r => Finset.HasAntidiagonal.antidiagonal r), F q) =
          ∑ r ∈ Finset.range (k + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, F q := by
        rw [Finset.sum_biUnion]
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        have e1 : q.1 + q.2 = r₁ := Finset.HasAntidiagonal.mem_antidiagonal.mp hq₁
        have e2 : q.1 + q.2 = r₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hq₂
        exact hne (e1.symm.trans e2)
      change (∑ r ∈ Finset.range (k + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, F q) =
        ∑ a ∈ Finset.range (p.1 + 1), ∑ b ∈ Finset.range (p.2 + 1), F (a, b)
      rw [hrect, ← hbi]
      symm
      apply Finset.sum_subset
      · intro q hq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
        rw [Finset.mem_biUnion]
        exact ⟨q.1 + q.2, Finset.mem_range.mpr (by omega),
          Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
      · intro q _ hq_not
        apply hF_zero q
        intro ⟨h1, h2⟩
        apply hq_not
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by omega, by omega⟩
    rw [hlhs]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

@[simp]
lemma coeff_substT (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0)
    (f : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k (substT t ht f) =
      ∑ r ∈ Finset.range (k + 1), PowerSeries.coeff r f * PowerSeries.coeff k (t ^ r) := by
  dsimp [substT]
  exact PowerSeries.coeff_mk k _

@[simp]
lemma constantCoeff_substT (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0)
    (f : PowerSeries ℂ) :
    PowerSeries.constantCoeff (substT t ht f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_substT]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma substT_C (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0) (c : ℂ) :
    substT t ht (PowerSeries.C c) = PowerSeries.C c := by
  ext k
  rw [coeff_substT, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  · intro r _ hr0
    simp [PowerSeries.coeff_C, hr0]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))

@[simp]
lemma substT_X (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0) :
    substT t ht PowerSeries.X = t := by
  ext k
  rw [coeff_substT]
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, ht]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro r _ hr1
      simp [PowerSeries.coeff_X, hr1]
    · intro h1
      exfalso
      exact h1 (Finset.mem_range.mpr (by omega))

lemma substT_eval₂_C (t : PowerSeries ℂ) (ht : PowerSeries.constantCoeff t = 0)
    (q : Polynomial ℂ) (a : PowerSeries ℂ) :
    substT t ht (q.eval₂ PowerSeries.C a) = q.eval₂ PowerSeries.C (substT t ht a) := by
  rw [Polynomial.hom_eval₂]
  have hc : (substT t ht).comp PowerSeries.C = PowerSeries.C := by
    ext c
    simp
  rw [hc]

/-- **Taylor Truncation Construction (`exists_truncPoly_for_series`):**
Given `t, ell ∈ ℂ[[z]]` with `t(0) = 0`, `coeff 1 t ≠ 0`, `ell(0) = 0`, and any order `N : ℕ`,
there exists a polynomial `g : Polynomial ℂ` with `g.eval 0 = 0` such that
`ell - g(t)` vanishes to order `≥ N` (i.e. `∀ j < N, coeff j (ell - g.eval₂ C t) = 0`). -/
theorem exists_truncPoly_for_series {t ell : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 0) (ht1 : PowerSeries.coeff 1 t ≠ 0)
    (hell0 : PowerSeries.constantCoeff ell = 0) (N : ℕ) :
    ∃ g : Polynomial ℂ, g.eval 0 = 0 ∧
      ∀ j < N, PowerSeries.coeff j (ell - g.eval₂ PowerSeries.C t) = 0 := by
  induction N with
  | zero =>
    exact ⟨0, by simp, fun j hj => by omega⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, by simp, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hell0]
    | succ m =>
      rcases ih with ⟨g, hg0, hg⟩
      let r : ℂ := PowerSeries.coeff (m + 1) (ell - g.eval₂ PowerSeries.C t)
      let c : ℂ := PowerSeries.coeff 1 t
      have hc_pow : c ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht1
      let g' : Polynomial ℂ := g + Polynomial.C (r / c ^ (m + 1)) * Polynomial.X ^ (m + 1)
      refine ⟨g', ?_, ?_⟩
      · simp [g', hg0]
      · intro j hj
        have heval : g'.eval₂ PowerSeries.C t =
            g.eval₂ PowerSeries.C t + PowerSeries.C (r / c ^ (m + 1)) * t ^ (m + 1) := by
          simp [g', Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_pow, Polynomial.eval₂_X]
        rw [heval, ← sub_sub, map_sub, PowerSeries.coeff_C_mul]
        by_cases hjm : j < m + 1
        · rw [hg j hjm, coeff_pow_eq_zero_of_lt ht0 hjm, mul_zero, sub_zero]
        · have hjeq : j = m + 1 := by omega
          subst hjeq
          rw [coeff_pow_self_eq_pow ht0 (m + 1)]
          change r - (r / c ^ (m + 1)) * c ^ (m + 1) = 0
          rw [div_mul_cancel₀ _ hc_pow, sub_self]

/-- Helper: agreement of two formal power series on coefficients `≤ k` is preserved by
multiplication. -/
lemma coeff_mul_congr_of_le {f₁ f₂ g₁ g₂ : PowerSeries ℂ} {k : ℕ}
    (hf : ∀ j ≤ k, PowerSeries.coeff j f₁ = PowerSeries.coeff j f₂)
    (hg : ∀ j ≤ k, PowerSeries.coeff j g₁ = PowerSeries.coeff j g₂) :
    ∀ j ≤ k, PowerSeries.coeff j (f₁ * g₁) = PowerSeries.coeff j (f₂ * g₂) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hadd : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- Helper: agreement of two formal power series on coefficients `≤ k` is preserved by powers. -/
lemma coeff_pow_congr_of_le {f₁ f₂ : PowerSeries ℂ} {k : ℕ}
    (hf : ∀ j ≤ k, PowerSeries.coeff j f₁ = PowerSeries.coeff j f₂) (n : ℕ) :
    ∀ j ≤ k, PowerSeries.coeff j (f₁ ^ n) = PowerSeries.coeff j (f₂ ^ n) := by
  induction n with
  | zero => intro j _; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr_of_le ih hf

/-- Helper: agreement of finite products of formal power series on coefficients `≤ k`. -/
lemma coeff_prod_congr_of_le {ι : Type*} (s : Finset ι) (f₁ f₂ : ι → PowerSeries ℂ) {k : ℕ}
    (hf : ∀ i ∈ s, ∀ j ≤ k, PowerSeries.coeff j (f₁ i) = PowerSeries.coeff j (f₂ i)) :
    ∀ j ≤ k, PowerSeries.coeff j (∏ i ∈ s, f₁ i) = PowerSeries.coeff j (∏ i ∈ s, f₂ i) := by
  induction s using Finset.induction_on with
  | empty => intro j _; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_congr_of_le
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end FormalParameterChange

/-! ### Section 3: Non-Torsion Bosma–Lenstra Parameter Change -/

section NonTorsionParameterChange

/-- Formal affine `x`-series `F₀(Q, R(z)) / F₂(Q, R(z)) ∈ ℂ[[z]]`. -/
def bosmaXSeries (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  F0Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁

/-- Formal affine `y`-series `F₁(Q, R(z)) / F₂(Q, R(z)) ∈ ℂ[[z]]`. -/
def bosmaYSeries (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  F1Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁

/-- Shifted formal `x`-parameter `t(z) := (F₀/F₂)(z) - X₁/Z₁ ∈ ℂ[[z]]`. -/
def bosmaTSeries (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  bosmaXSeries A B X₁ Y₁ Z₁ - PowerSeries.C (X₁ / Z₁)

lemma constantCoeff_F2Inv (A B : ℤ) (X₁ : ℂ) {Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    PowerSeries.constantCoeff (F2Inv A B X₁ Y₁ Z₁) = (Y₁ * Z₁)⁻¹ := by
  have hmul := congrArg PowerSeries.constantCoeff (F2Formal_mul_F2Inv A B (X₁ := X₁) hY hZ)
  rw [map_mul, map_one] at hmul
  have h0 : PowerSeries.constantCoeff (F2Formal A B X₁ Y₁ Z₁) = Y₁ * Z₁ := by
    unfold F2Formal
    exact BosmaLenstra.coeff_zero_F2_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)
  rw [h0] at hmul
  have hYZ : Y₁ * Z₁ ≠ 0 := mul_ne_zero hY hZ
  apply mul_left_cancel₀ hYZ
  rw [hmul, mul_inv_cancel₀ hYZ]

lemma constantCoeff_bosmaXSeries (A B : ℤ) (X₁ : ℂ) {Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    PowerSeries.constantCoeff (bosmaXSeries A B X₁ Y₁ Z₁) = X₁ / Z₁ := by
  unfold bosmaXSeries
  rw [map_mul, constantCoeff_F2Inv A B X₁ hY hZ]
  have h0 : PowerSeries.constantCoeff (F0Formal A B X₁ Y₁ Z₁) = Y₁ * X₁ := by
    unfold F0Formal
    exact BosmaLenstra.coeff_zero_F0_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)
  rw [h0]
  field_simp [hY, hZ]

lemma constantCoeff_bosmaYSeries (A B : ℤ) (X₁ : ℂ) {Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    PowerSeries.constantCoeff (bosmaYSeries A B X₁ Y₁ Z₁) = Y₁ / Z₁ := by
  unfold bosmaYSeries
  rw [map_mul, constantCoeff_F2Inv A B X₁ hY hZ]
  have h0 : PowerSeries.constantCoeff (F1Formal A B X₁ Y₁ Z₁) = Y₁ * Y₁ := by
    unfold F1Formal
    exact BosmaLenstra.coeff_zero_F1_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)
  rw [h0]
  field_simp [hY, hZ]

lemma constantCoeff_bosmaTSeries (A B : ℤ) (X₁ : ℂ) {Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    PowerSeries.constantCoeff (bosmaTSeries A B X₁ Y₁ Z₁) = 0 := by
  unfold bosmaTSeries
  rw [map_sub, constantCoeff_bosmaXSeries A B X₁ hY hZ, PowerSeries.constantCoeff_C, sub_self]

private lemma coeff_one_mul_ps (f g : PowerSeries ℂ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_one_wSeriesComplex (A B : ℤ) :
    PowerSeries.coeff 1 (wSeriesComplex A B) = 0 := by
  unfold wSeriesComplex
  rw [PowerSeries.coeff_map, FormalGroup.coeff_wSeries, FormalGroup.wCoeff_one, map_zero]

private lemma coeff_one_F0Formal (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    PowerSeries.coeff 1 (F0Formal A B X₁ Y₁ Z₁) =
      -(Y₁ ^ 2) + 2 * (A : ℂ) * X₁ * Z₁ + 3 * (B : ℂ) * Z₁ ^ 2 := by
  unfold F0Formal BosmaLenstra.F0
  have hw0 : PowerSeries.constantCoeff (wSeriesComplex A B) = 0 := constantCoeff_wSeriesComplex A B
  have hw1 : PowerSeries.coeff 1 (wSeriesComplex A B) = 0 := coeff_one_wSeriesComplex A B
  have h3c : PowerSeries.constantCoeff (3 : PowerSeries ℂ) = 3 := map_ofNat PowerSeries.constantCoeff 3
  have h3_1 : PowerSeries.coeff 1 (3 : PowerSeries ℂ) = 0 := by
    rw [← map_ofNat PowerSeries.C 3]
    simp
  simp only [map_sub, map_add, map_neg, coeff_one_mul_ps,
    map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_one, PowerSeries.coeff_C, PowerSeries.coeff_X,
    PowerSeries.coeff_one, hw0, hw1, h3c, h3_1, Nat.one_ne_zero, ↓reduceIte]
  ring

private lemma coeff_one_F2Formal (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    PowerSeries.coeff 1 (F2Formal A B X₁ Y₁ Z₁) =
      -((A : ℂ) * Z₁ ^ 2) - 3 * X₁ ^ 2 := by
  unfold F2Formal BosmaLenstra.F2
  have hw0 : PowerSeries.constantCoeff (wSeriesComplex A B) = 0 := constantCoeff_wSeriesComplex A B
  have hw1 : PowerSeries.coeff 1 (wSeriesComplex A B) = 0 := coeff_one_wSeriesComplex A B
  have h3c : PowerSeries.constantCoeff (3 : PowerSeries ℂ) = 3 := map_ofNat PowerSeries.constantCoeff 3
  have h3_1 : PowerSeries.coeff 1 (3 : PowerSeries ℂ) = 0 := by
    rw [← map_ofNat PowerSeries.C 3]
    simp
  simp only [map_add, map_neg, coeff_one_mul_ps,
    map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_one, PowerSeries.coeff_C, PowerSeries.coeff_X,
    PowerSeries.coeff_one, hw0, hw1, h3c, h3_1, Nat.one_ne_zero, ↓reduceIte]
  ring

/-- **Leading Coefficient of the Bosma–Lenstra Parameter Change (`coeff_one_bosmaTSeries`):**
For `Q = (X₁, Y₁, Z₁)` on `Y² Z = X³ + A X Z² + B Z³` with `Y₁ ≠ 0, Z₁ ≠ 0`,
`coeff 1 ((F₀/F₂)(z) - X₁/Z₁) = 2 * (Y₁ / Z₁) ≠ 0`. -/
theorem coeff_one_bosmaTSeries (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ)) :
    PowerSeries.coeff 1 (bosmaTSeries A B X₁ Y₁ Z₁) = 2 * (Y₁ / Z₁) := by
  have hmul : bosmaTSeries A B X₁ Y₁ Z₁ * F2Formal A B X₁ Y₁ Z₁ =
      F0Formal A B X₁ Y₁ Z₁ - PowerSeries.C (X₁ / Z₁) * F2Formal A B X₁ Y₁ Z₁ := by
    unfold bosmaTSeries bosmaXSeries
    rw [sub_mul, mul_assoc, mul_comm (F2Inv A B X₁ Y₁ Z₁), F2Formal_mul_F2Inv A B (X₁ := X₁) hY hZ,
      mul_one]
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [coeff_one_mul_ps] at hc1
  have ht0 := constantCoeff_bosmaTSeries A B X₁ hY hZ
  have hF2_0 : PowerSeries.constantCoeff (F2Formal A B X₁ Y₁ Z₁) = Y₁ * Z₁ := by
    unfold F2Formal
    exact BosmaLenstra.coeff_zero_F2_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)
  rw [ht0, zero_mul, zero_add, hF2_0, map_sub, PowerSeries.coeff_C_mul,
    coeff_one_F0Formal, coeff_one_F2Formal] at hc1
  have hhom_curve : Y₁ ^ 2 * Z₁ = X₁ ^ 3 + (A : ℂ) * X₁ * Z₁ ^ 2 + (B : ℂ) * Z₁ ^ 3 := by
    field_simp [hZ] at hcurve
    linear_combination hcurve
  have hYZ : Y₁ * Z₁ ≠ 0 := mul_ne_zero hY hZ
  apply mul_right_cancel₀ hYZ
  rw [hc1]
  field_simp [hZ]
  linear_combination -3 * hhom_curve

/-- The formal Bosma–Lenstra coordinates `(F₀/F₂, F₁/F₂)` satisfy the short Weierstrass equation
`y² = x³ + A x + B` in `PowerSeries ℂ`. -/
theorem bosmaYSeries_sq (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ)) :
    bosmaYSeries A B X₁ Y₁ Z₁ ^ 2 =
      bosmaXSeries A B X₁ Y₁ Z₁ ^ 3 +
        PowerSeries.C (A : ℂ) * bosmaXSeries A B X₁ Y₁ Z₁ + PowerSeries.C (B : ℂ) := by
  let K := FractionRing (PowerSeries ℂ)
  let ι : PowerSeries ℂ →+* K := algebraMap (PowerSeries ℂ) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (PowerSeries ℂ) K
  apply hι_inj
  simp only [map_pow, map_add, map_mul]
  let w : PowerSeries ℂ := wSeriesComplex A B
  have hw_ne : w ≠ 0 := by
    intro h0
    have hc3 : PowerSeries.coeff 3 w = 0 := by rw [h0, map_zero]
    have hc3' : PowerSeries.coeff 3 w = 1 := by
      unfold w wSeriesComplex
      rw [PowerSeries.coeff_map, FormalGroup.coeff_wSeries, FormalGroup.wCoeff_three, map_one]
    exact one_ne_zero (hc3'.symm.trans hc3)
  have hιw_ne : ι w ≠ 0 := fun h => hw_ne (hι_inj (by rwa [map_zero]))
  have hιZ_ne : ι (PowerSeries.C Z₁) ≠ 0 := fun h => hZ (by
    have h0 : PowerSeries.C Z₁ = 0 := hι_inj (by rwa [map_zero])
    exact PowerSeries.C_injective (by simpa using h0))
  let x₁ : K := ι (PowerSeries.C (X₁ / Z₁))
  let y₁ : K := ι (PowerSeries.C (Y₁ / Z₁))
  let x₂ : K := ι PowerSeries.X / ι w
  let y₂ : K := (-1 : K) / ι w
  let aK : K := ι (PowerSeries.C (A : ℂ))
  let bK : K := ι (PowerSeries.C (B : ℂ))
  have h1 : y₁ ^ 2 = x₁ ^ 3 + aK * x₁ + bK := by
    have hc := congrArg (fun c => ι (PowerSeries.C c)) hcurve
    simpa only [x₁, y₁, aK, bK, map_pow, map_add, map_mul] using hc
  have h2 : y₂ ^ 2 = x₂ ^ 3 + aK * x₂ + bK := by
    have hweq : w = PowerSeries.X ^ 3 + PowerSeries.C (A : ℂ) * PowerSeries.X * w ^ 2 +
        PowerSeries.C (B : ℂ) * w ^ 3 := by
      have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (FormalGroup.wSeries_eq A B)
      simpa [w, wSeriesComplex, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C] using h
    have hιw_eq := congrArg ι hweq
    simp only [map_add, map_mul, map_pow] at hιw_eq
    apply mul_right_cancel₀ (pow_ne_zero 3 hιw_ne)
    dsimp only [x₂, y₂, aK, bK]
    have hlhs : ((-1 : K) / ι w) ^ 2 * ι w ^ 3 = ι w := by
      rw [div_pow, show (-1 : K) ^ 2 = 1 by ring, one_div]
      calc (ι w ^ 2)⁻¹ * ι w ^ 3 = (ι w ^ 2)⁻¹ * (ι w ^ 2 * ι w) := by ring
        _ = ι w := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hιw_ne), one_mul]
    have hrhs1 : (ι PowerSeries.X / ι w) ^ 3 * ι w ^ 3 = ι PowerSeries.X ^ 3 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hιw_ne)]
    have hrhs2 : ι (PowerSeries.C (A : ℂ)) * (ι PowerSeries.X / ι w) * ι w ^ 3 =
        ι (PowerSeries.C (A : ℂ)) * ι PowerSeries.X * ι w ^ 2 := by
      calc ι (PowerSeries.C (A : ℂ)) * (ι PowerSeries.X / ι w) * ι w ^ 3
          = ι (PowerSeries.C (A : ℂ)) * ((ι PowerSeries.X / ι w) * ι w) * ι w ^ 2 := by ring
        _ = ι (PowerSeries.C (A : ℂ)) * ι PowerSeries.X * ι w ^ 2 := by rw [div_mul_cancel₀ _ hιw_ne]
    rw [hlhs, add_mul, add_mul, hrhs1, hrhs2]
    exact hιw_eq
  have hx12 : x₁ ≠ x₂ := by
    intro heq
    have hmul : ι (PowerSeries.C (X₁ / Z₁) * w) = ι PowerSeries.X := by
      rw [map_mul]
      change x₁ * ι w = ι PowerSeries.X
      rw [heq]
      exact div_mul_cancel₀ _ hιw_ne
    have hps : PowerSeries.C (X₁ / Z₁) * w = PowerSeries.X := hι_inj hmul
    have hc1 := congrArg (PowerSeries.coeff 1) hps
    rw [PowerSeries.coeff_C_mul, coeff_one_wSeriesComplex, mul_zero, PowerSeries.coeff_X] at hc1
    simp at hc1
  have hF0_hom : ι (F0Formal A B X₁ Y₁ Z₁) =
      ι (PowerSeries.C Z₁) ^ 2 * ι w ^ 2 * BosmaLenstra.F0 aK bK x₁ y₁ 1 x₂ y₂ 1 := by
    have h := BosmaLenstra.F0_homog aK bK (ι (PowerSeries.C Z₁)) (ι w) x₁ y₁ 1 x₂ y₂ 1
    have hZx : ι (PowerSeries.C Z₁) * x₁ = ι (PowerSeries.C X₁) := by
      dsimp only [x₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hZy : ι (PowerSeries.C Z₁) * y₁ = ι (PowerSeries.C Y₁) := by
      dsimp only [y₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hwx : ι w * x₂ = ι PowerSeries.X := mul_div_cancel₀ _ hιw_ne
    have hwy : ι w * y₂ = -1 := mul_div_cancel₀ _ hιw_ne
    rw [hZx, hZy, mul_one, hwx, hwy, mul_one] at h
    rw [← h]
    unfold F0Formal BosmaLenstra.F0
    simp only [aK, bK, w, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one]
  have hF1_hom : ι (F1Formal A B X₁ Y₁ Z₁) =
      ι (PowerSeries.C Z₁) ^ 2 * ι w ^ 2 * BosmaLenstra.F1 aK bK x₁ y₁ 1 x₂ y₂ 1 := by
    have h := BosmaLenstra.F1_homog aK bK (ι (PowerSeries.C Z₁)) (ι w) x₁ y₁ 1 x₂ y₂ 1
    have hZx : ι (PowerSeries.C Z₁) * x₁ = ι (PowerSeries.C X₁) := by
      dsimp only [x₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hZy : ι (PowerSeries.C Z₁) * y₁ = ι (PowerSeries.C Y₁) := by
      dsimp only [y₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hwx : ι w * x₂ = ι PowerSeries.X := mul_div_cancel₀ _ hιw_ne
    have hwy : ι w * y₂ = -1 := mul_div_cancel₀ _ hιw_ne
    rw [hZx, hZy, mul_one, hwx, hwy, mul_one] at h
    rw [← h]
    unfold F1Formal BosmaLenstra.F1
    simp only [aK, bK, w, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_one]
  have hF2_hom : ι (F2Formal A B X₁ Y₁ Z₁) =
      ι (PowerSeries.C Z₁) ^ 2 * ι w ^ 2 * BosmaLenstra.F2 aK bK x₁ y₁ 1 x₂ y₂ 1 := by
    have h := BosmaLenstra.F2_homog aK bK (ι (PowerSeries.C Z₁)) (ι w) x₁ y₁ 1 x₂ y₂ 1
    have hZx : ι (PowerSeries.C Z₁) * x₁ = ι (PowerSeries.C X₁) := by
      dsimp only [x₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hZy : ι (PowerSeries.C Z₁) * y₁ = ι (PowerSeries.C Y₁) := by
      dsimp only [y₁]; rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hZ]
    have hwx : ι w * x₂ = ι PowerSeries.X := mul_div_cancel₀ _ hιw_ne
    have hwy : ι w * y₂ = -1 := mul_div_cancel₀ _ hιw_ne
    rw [hZx, hZy, mul_one, hwx, hwy, mul_one] at h
    rw [← h]
    unfold F2Formal BosmaLenstra.F2
    simp only [aK, bK, w, map_add, map_mul, map_neg, map_ofNat, map_one]
  have hF2_ne : BosmaLenstra.F2 aK bK x₁ y₁ 1 x₂ y₂ 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hF2_hom
    have hu := (isUnit_F2Formal A B (X₁ := X₁) hY hZ).map ι
    rw [hF2_hom] at hu
    exact not_isUnit_zero hu
  have hιF2_ne : ι (F2Formal A B X₁ Y₁ Z₁) ≠ 0 := by
    rw [hF2_hom]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hιZ_ne) (pow_ne_zero 2 hιw_ne)) hF2_ne
  have hinv : ι (F2Inv A B X₁ Y₁ Z₁) = (ι (F2Formal A B X₁ Y₁ Z₁))⁻¹ := by
    have hm := congrArg ι (F2Formal_mul_F2Inv A B (X₁ := X₁) hY hZ)
    rw [map_mul, map_one] at hm
    apply mul_left_cancel₀ hιF2_ne
    rw [hm, mul_inv_cancel₀ hιF2_ne]
  have hxS : ι (bosmaXSeries A B X₁ Y₁ Z₁) =
      BosmaLenstra.F0 aK bK x₁ y₁ 1 x₂ y₂ 1 / BosmaLenstra.F2 aK bK x₁ y₁ 1 x₂ y₂ 1 := by
    unfold bosmaXSeries
    rw [map_mul, hinv, ← div_eq_mul_inv, hF0_hom, hF2_hom]
    have hfac : ι (PowerSeries.C Z₁) ^ 2 * ι w ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hιZ_ne) (pow_ne_zero 2 hιw_ne)
    exact mul_div_mul_left _ _ hfac
  have hyS : ι (bosmaYSeries A B X₁ Y₁ Z₁) =
      BosmaLenstra.F1 aK bK x₁ y₁ 1 x₂ y₂ 1 / BosmaLenstra.F2 aK bK x₁ y₁ 1 x₂ y₂ 1 := by
    unfold bosmaYSeries
    rw [map_mul, hinv, ← div_eq_mul_inv, hF1_hom, hF2_hom]
    have hfac : ι (PowerSeries.C Z₁) ^ 2 * ι w ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hιZ_ne) (pow_ne_zero 2 hιw_ne)
    exact mul_div_mul_left _ _ hfac
  rw [hxS, hyS]
  rw [BosmaLenstra.F0_div_F2_eq_affine_add aK bK x₁ y₁ x₂ y₂ h1 h2 hx12 hF2_ne,
      BosmaLenstra.F1_div_F2_eq_affine_add aK bK x₁ y₁ x₂ y₂ h1 h2 hx12 hF2_ne]
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
  have hchord : ∀ (L : Type) [Field L] (a b u₁ v₁ u₂ v₂ : L),
      v₁ ^ 2 = u₁ ^ 3 + a * u₁ + b → v₂ ^ 2 = u₂ ^ 3 + a * u₂ + b → u₂ - u₁ ≠ 0 →
      (((v₂ - v₁) / (u₂ - u₁)) * (u₁ - (((v₂ - v₁) / (u₂ - u₁)) ^ 2 - u₁ - u₂)) - v₁) ^ 2 =
        (((v₂ - v₁) / (u₂ - u₁)) ^ 2 - u₁ - u₂) ^ 3 + a * (((v₂ - v₁) / (u₂ - u₁)) ^ 2 - u₁ - u₂) + b := by
    intro L _ a b u₁ v₁ u₂ v₂ hu₁ hu₂ hu
    field_simp [hu]
    linear_combination
      (u₂ - u₁) ^ 3 * (-a * u₂ - b + u₁ ^ 3 - 3 * u₁ * u₂ ^ 2 + u₂ ^ 3 - v₁ ^ 2 + 2 * v₁ * v₂) * hu₁ -
      (u₂ - u₁) ^ 3 * (-a * u₁ - b + u₁ ^ 3 - 3 * u₁ ^ 2 * u₂ + u₂ ^ 3 + 2 * v₁ * v₂ - v₂ ^ 2) * hu₂
  exact hchord K aK bK x₁ y₁ x₂ y₂ h1 h2 hsub

/-- Substituting `t(z) = (F₀/F₂)(z) - X₁/Z₁` into `yPowerSeries A (X₁/Z₁) (Y₁/Z₁)` recovers
`bosmaYSeries A B X₁ Y₁ Z₁ = F₁/F₂`. -/
theorem substT_yPowerSeries_eq_bosmaYSeries (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ)) :
    substT (bosmaTSeries A B X₁ Y₁ Z₁) (constantCoeff_bosmaTSeries A B X₁ hY hZ)
        (yPowerSeries (A : ℂ) (X₁ / Z₁) (Y₁ / Z₁)) =
      bosmaYSeries A B X₁ Y₁ Z₁ := by
  let t := bosmaTSeries A B X₁ Y₁ Z₁
  have ht0 := constantCoeff_bosmaTSeries A B X₁ hY hZ
  have hy_ne : Y₁ / Z₁ ≠ 0 := div_ne_zero hY hZ
  let y₁ := substT t ht0 (yPowerSeries (A : ℂ) (X₁ / Z₁) (Y₁ / Z₁))
  let y₂ := bosmaYSeries A B X₁ Y₁ Z₁
  have hsq : y₁ ^ 2 = y₂ ^ 2 := by
    dsimp only [y₁, y₂]
    rw [← map_pow, yPowerSeries_sq (A : ℂ) (B : ℂ) (X₁ / Z₁) (Y₁ / Z₁) hcurve hy_ne]
    simp only [map_add, map_mul, map_pow, substT_C, substT_X]
    have hx_eq : PowerSeries.C (X₁ / Z₁) + t = bosmaXSeries A B X₁ Y₁ Z₁ := by
      dsimp only [t, bosmaTSeries]; ring
    rw [hx_eq, bosmaYSeries_sq A B hY hZ hcurve]
  have hmul0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff hadd
    rw [map_add, map_zero] at hc
    have hc1 : PowerSeries.constantCoeff y₁ = Y₁ / Z₁ := by
      dsimp only [y₁]
      rw [constantCoeff_substT, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_yPowerSeries,
        ySeriesCoeff_zero]
    have hc2 : PowerSeries.constantCoeff y₂ = Y₁ / Z₁ := constantCoeff_bosmaYSeries A B X₁ hY hZ
    rw [hc1, hc2] at hc
    apply hy_ne
    linear_combination hc / 2

/-- Helper: extracting the `X_1^{β_1} ⋯ X_m^{β_m}` slice of `formalExpand` as a univariate
`PowerSeries ℂ` in `X_0`. -/
def formalExpandSlice {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (s : R_EA A B m) (β : Fin m → ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun r => MvPowerSeries.coeff (consFinsupp r β) (formalExpand P hy₀ g s)

@[simp]
lemma coeff_formalExpandSlice {A B : ℂ} {m : ℕ} (P : AffinePoint ℂ A B m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (s : R_EA A B m) (β : Fin m → ℕ) (r : ℕ) :
    PowerSeries.coeff r (formalExpandSlice P hy₀ g s β) =
      MvPowerSeries.coeff (consFinsupp r β) (formalExpand P hy₀ g s) :=
  PowerSeries.coeff_mk r _

/-- Helper: `embedT0 m f * ∏ i, (embedT0 m (h i) + X_{i.succ}) ^ (d i)` has `consFinsupp r β`
coefficient equal to `coeff r (f * ∏ i, if β i ≤ d i then C ((d i).choose (β i)) * (h i) ^ (d i - β i) else 0)`. -/
private lemma coeff_embedT0_mul_prod_add_X {m : ℕ} (f : PowerSeries ℂ) (h : Fin m → PowerSeries ℂ)
    (d : Fin m →₀ ℕ) (β : Fin m → ℕ) (r : ℕ) :
    MvPowerSeries.coeff (consFinsupp r β)
        (embedT0 m f *
          ∏ i : Fin m, (embedT0 m (h i) + MvPowerSeries.X i.succ) ^ (d i)) =
      PowerSeries.coeff r
        (f * ∏ i : Fin m,
          if β i ≤ d i then PowerSeries.C ((d i).choose (β i) : ℂ) * (h i) ^ (d i - β i) else 0) := by
  have hprod_expand :
      (∏ i : Fin m, (embedT0 m (h i) + MvPowerSeries.X i.succ) ^ (d i)) =
        ∑ γ ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)),
          embedT0 m (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i)) *
            MvPowerSeries.monomial (consFinsupp 0 γ) (1 : ℂ) := by
    have hpow : ∀ i : Fin m,
        (embedT0 m (h i) + MvPowerSeries.X i.succ) ^ (d i) =
          ∑ k ∈ Finset.range (d i + 1),
            embedT0 m (PowerSeries.C ((d i).choose k : ℂ) * (h i) ^ (d i - k)) *
              MvPowerSeries.X i.succ ^ k := by
      intro i
      rw [add_comm (embedT0 m (h i)) (MvPowerSeries.X i.succ), add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, embedT0_C, map_pow, map_natCast]
      ring
    simp_rw [hpow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
    congr 1
    have hmon : ∀ s : Finset (Fin m),
        (∏ i ∈ s, (MvPowerSeries.X i.succ : MvPowerSeries (Fin (m + 1)) ℂ) ^ (γ i)) =
          MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i.succ (γ i)) (1 : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPowerSeries.monomial_zero_eq_C]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mvPowerSeries_X_pow,
          MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [hmon Finset.univ]
    have hsum_eq : (∑ i : Fin m, Finsupp.single i.succ (γ i)) = consFinsupp 0 γ := by
      ext a
      refine Fin.cases ?_ (fun i => ?_) a
      · rw [consFinsupp_zero, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro j _
        exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm
      · rw [consFinsupp_succ, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          exact Finsupp.single_eq_of_ne (fun heq => hji (Fin.succ_injective _ heq.symm))
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_eq]
  rw [hprod_expand, Finset.mul_sum, map_sum]
  have hterm : ∀ γ : Fin m → ℕ,
      MvPowerSeries.coeff (consFinsupp r β)
        (embedT0 m f *
          (embedT0 m (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i)) *
            MvPowerSeries.monomial (consFinsupp 0 γ) (1 : ℂ))) =
      if β = γ then
        PowerSeries.coeff r
          (f * ∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i))
      else 0 := by
    intro γ
    rw [← mul_assoc, ← map_mul, mul_comm (embedT0 m _), MvPowerSeries.coeff_monomial_mul]
    by_cases hle : consFinsupp 0 γ ≤ consFinsupp r β
    · simp only [hle, ↓reduceIte, one_mul]
      change embedT0Fun m _ (consFinsupp r β - consFinsupp 0 γ) = _
      dsimp only [embedT0Fun]
      have hsucc_iff : (∀ i : Fin m, (consFinsupp r β - consFinsupp 0 γ) i.succ = 0) ↔ β = γ := by
        constructor
        · intro hall
          funext i
          have hi := hall i
          have hlei : γ i ≤ β i := by
            have := hle i.succ
            simpa using this
          simp only [Finsupp.coe_tsub, Pi.sub_apply, consFinsupp_succ] at hi
          omega
        · rintro rfl i
          simp
      by_cases hβγ : β = γ
      · subst hβγ
        simp
      · simp only [mt hsucc_iff.mp hβγ, hβγ, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hne : β ≠ γ := by
        rintro rfl
        apply hle
        intro a
        refine Fin.cases ?_ (fun i => ?_) a <;> simp
      simp only [hne, ↓reduceIte]
  simp_rw [hterm]
  by_cases hβ : ∀ i : Fin m, β i ≤ d i
  · have hmem : β ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hβ i)
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hβ i, ↓reduceIte]
    · intro γ _ hγ; simp [Ne.symm hγ]
    · intro hnot; exact absurd hmem hnot
  · have hnot : β ∉ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro hall
      apply hβ
      intro i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hall i))
    have hlhs0 :
        (∑ γ ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)),
          if β = γ then
            PowerSeries.coeff r
              (f * ∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i))
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro γ hγ
      have hne : β ≠ γ := fun h => hnot (h ▸ hγ)
      simp [hne]
    push Not at hβ
    rcases hβ with ⟨i₀, hi₀⟩
    have hrhs0 : (∏ i : Fin m,
        if β i ≤ d i then PowerSeries.C ((d i).choose (β i) : ℂ) * (h i) ^ (d i - β i) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp only [not_le.mpr hi₀, ↓reduceIte]
    rw [hlhs0, hrhs0, mul_zero, map_zero]

/-- Helper: `MvPolynomial.C f * ∏ i, (MvPolynomial.C (h i) + MvPolynomial.X i) ^ (d i)` has
`Finsupp.equivFunOnFinite.symm β` coefficient equal to
`f * ∏ i, if β i ≤ d i then C ((d i).choose (β i)) * (h i) ^ (d i - β i) else 0`. -/
private lemma coeff_mvPoly_C_mul_prod_add_X {m : ℕ} (f : PowerSeries ℂ) (h : Fin m → PowerSeries ℂ)
    (d : Fin m →₀ ℕ) (β : Fin m → ℕ) :
    (MvPolynomial.C f *
      ∏ i : Fin m, (MvPolynomial.C (h i) + MvPolynomial.X i) ^ (d i)).coeff
        (Finsupp.equivFunOnFinite.symm β) =
      f * ∏ i : Fin m,
        if β i ≤ d i then PowerSeries.C ((d i).choose (β i) : ℂ) * (h i) ^ (d i - β i) else 0 := by
  have hprod_expand :
      (∏ i : Fin m, (MvPolynomial.C (h i) + MvPolynomial.X i) ^ (d i)) =
        ∑ γ ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ)
            (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i)) := by
    have hpow : ∀ i : Fin m,
        (MvPolynomial.C (h i) + MvPolynomial.X i) ^ (d i) =
          ∑ k ∈ Finset.range (d i + 1),
            MvPolynomial.C (PowerSeries.C ((d i).choose k : ℂ) * (h i) ^ (d i - k)) *
              MvPolynomial.X i ^ k := by
      intro i
      rw [add_comm (MvPolynomial.C (h i)) (MvPolynomial.X i), add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_natCast, map_natCast]
      ring
    simp_rw [hpow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    congr 1
  rw [hprod_expand, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ γ : Fin m → ℕ,
      (MvPolynomial.C f *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ)
          (∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i))).coeff
        (Finsupp.equivFunOnFinite.symm β) =
      if β = γ then
        f * ∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i)
      else 0 := by
    intro γ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases hβγ : β = γ
    · subst hβγ; simp
    · have hne : Finsupp.equivFunOnFinite.symm γ ≠ Finsupp.equivFunOnFinite.symm β :=
        fun h => hβγ (Finsupp.equivFunOnFinite.symm.injective h).symm
      simp only [hne, hβγ, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  by_cases hβ : ∀ i : Fin m, β i ≤ d i
  · have hmem : β ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hβ i)
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hβ i, ↓reduceIte]
    · intro γ _ hγ; simp [Ne.symm hγ]
    · intro hnot; exact absurd hmem hnot
  · have hnot : β ∉ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro hall
      apply hβ
      intro i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hall i))
    have hlhs0 :
        (∑ γ ∈ Fintype.piFinset (fun i : Fin m => Finset.range (d i + 1)),
          if β = γ then
            f * ∏ i : Fin m, PowerSeries.C ((d i).choose (γ i) : ℂ) * (h i) ^ (d i - γ i)
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro γ hγ
      have hne : β ≠ γ := fun h => hnot (h ▸ hγ)
      simp [hne]
    push Not at hβ
    rcases hβ with ⟨i₀, hi₀⟩
    have hrhs0 : (∏ i : Fin m,
        if β i ≤ d i then PowerSeries.C ((d i).choose (β i) : ℂ) * (h i) ^ (d i - β i) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp only [not_le.mpr hi₀, ↓reduceIte]
    rw [hlhs0, hrhs0, mul_zero]

/-- **Exact Bosma–Lenstra vs. `formalExpand` Parameter-Change Identity
(`polarFormalSeries_coeff_eq_reparam`):**
If `P : AffinePoint ℂ A_c B_c m` has `P.x₀ = X₁ / Z₁`, `P.y₀ = Y₁ / Z₁` (`Y₁ ≠ 0, Z₁ ≠ 0`),
`P.c i = lam * (p i / q i)`, and `g : Fin m → Polynomial ℂ` matches `ellSeriesComplex A B`
along `t(z) = bosmaTSeries A B X₁ Y₁ Z₁` to order `< N`, then for every `s : R_EA A_c B_c m`,
`k < N`, and `β : Fin m → ℕ`:
`coeff k ((polarFormalSeries ... s).coeff β) = ∑ r ≤ k, coeff (r, β) (formalExpand P hy g s) * coeff k (t ^ r)`. -/
theorem polarFormalSeries_coeff_eq_reparam {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : P.x₀ = X₁ / Z₁) (hyP : P.y₀ = Y₁ / Z₁)
    (hcP : ∀ i : Fin m, P.c i = lam * ((p i : ℂ) / (q i : ℂ)))
    (g : Fin m → Polynomial ℂ) (N : ℕ)
    (hg_trunc : ∀ i : Fin m, ∀ j < N,
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g i).eval₂ PowerSeries.C (bosmaTSeries A B X₁ Y₁ Z₁)) = 0)
    (s : R_EA (A : ℂ) (B : ℂ) m) {k : ℕ} (hk : k < N) (β : Fin m → ℕ) :
    PowerSeries.coeff k
        ((polarFormalSeries A B lam X₁ Y₁ Z₁ p q s).coeff (Finsupp.equivFunOnFinite.symm β)) =
      ∑ r ∈ Finset.range (k + 1),
        MvPowerSeries.coeff (consFinsupp r β)
          (formalExpand P (by rw [hyP]; exact div_ne_zero hY hZ) g s) *
          PowerSeries.coeff k ((bosmaTSeries A B X₁ Y₁ Z₁) ^ r) := by
  let t := bosmaTSeries A B X₁ Y₁ Z₁
  have ht0 := constantCoeff_bosmaTSeries A B X₁ hY hZ
  have hy₀ : P.y₀ ≠ 0 := by rw [hyP]; exact div_ne_zero hY hZ
  have hcurve : (Y₁ / Z₁) ^ 2 = (X₁ / Z₁) ^ 3 + (A : ℂ) * (X₁ / Z₁) + (B : ℂ) := by
    rw [← hxP, ← hyP]; exact P.onCurve
  have hrhs_eq :
      (∑ r ∈ Finset.range (k + 1),
          MvPowerSeries.coeff (consFinsupp r β) (formalExpand P hy₀ g s) *
            PowerSeries.coeff k (t ^ r)) =
        PowerSeries.coeff k (substT t ht0 (formalExpandSlice P hy₀ g s β)) := by
    rw [coeff_substT]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_formalExpandSlice]
  rw [hrhs_eq]
  have hformal_sum :
      formalExpand P hy₀ g s =
        ∑ d ∈ s.support,
          embedT0 m ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X) +
              yPowerSeries (A : ℂ) P.x₀ P.y₀ *
                (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) *
          ∏ i : Fin m,
            (embedT0 m (PowerSeries.C (P.c i) + (g i).eval₂ PowerSeries.C PowerSeries.X) +
              MvPowerSeries.X i.succ) ^ (d i) := by
    conv_lhs => rw [s.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_of_support_subset d (Finset.subset_univ _) _
      (fun _ _ => pow_zero _), map_prod]
    congr 1
    · simp only [formalExpand, MvPolynomial.eval₂Hom_C, formalExpandWeierstrass,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul]
      have heval_embed : ∀ u : Polynomial ℂ,
          u.eval₂ MvPowerSeries.C (MvPowerSeries.C P.x₀ + MvPowerSeries.X 0) =
            embedT0 m (u.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) := by
        intro u
        rw [Polynomial.hom_eval₂]
        have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
        rw [hc, map_add, embedT0_C, embedT0_X]
      rw [heval_embed, heval_embed]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      congr 1
      simp only [formalExpand, MvPolynomial.eval₂Hom_X', map_add, embedT0_C]
      have heval_g : (g i).eval₂ MvPowerSeries.C (MvPowerSeries.X 0) =
          embedT0 m ((g i).eval₂ PowerSeries.C PowerSeries.X) := by
        rw [Polynomial.hom_eval₂]
        have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
        rw [hc, embedT0_X]
      rw [heval_g]
  have hslice_eq :
      formalExpandSlice P hy₀ g s β =
        ∑ d ∈ s.support,
          ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X) +
              yPowerSeries (A : ℂ) P.x₀ P.y₀ *
                (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) *
          ∏ i : Fin m,
            if β i ≤ d i then
              PowerSeries.C ((d i).choose (β i) : ℂ) *
                (PowerSeries.C (P.c i) + (g i).eval₂ PowerSeries.C PowerSeries.X) ^ (d i - β i)
            else 0 := by
    ext r
    rw [coeff_formalExpandSlice, hformal_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact coeff_embedT0_mul_prod_add_X _ _ d β r
  rw [hslice_eq, map_sum, map_sum]
  unfold polarFormalSeries
  rw [MvPolynomial.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_mvPoly_C_mul_prod_add_X]
  rw [map_mul (substT t ht0), map_prod (substT t ht0)]
  have hfirst :
      substT t ht0 ((s.coeff d).p.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X) +
          yPowerSeries (A : ℂ) P.x₀ P.y₀ *
            (s.coeff d).q.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) =
      (s.coeff d).p.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) +
        bosmaYSeries A B X₁ Y₁ Z₁ *
          (s.coeff d).q.eval₂ PowerSeries.C (bosmaXSeries A B X₁ Y₁ Z₁) := by
    rw [map_add, map_mul, substT_eval₂_C, substT_eval₂_C, map_add, substT_C, substT_X, hxP, hyP,
      substT_yPowerSeries_eq_bosmaYSeries A B hY hZ hcurve]
    have hx_eq : PowerSeries.C (X₁ / Z₁) + t = bosmaXSeries A B X₁ Y₁ Z₁ := by
      dsimp only [t, bosmaTSeries]; ring
    rw [hx_eq]
  rw [hfirst]
  apply coeff_mul_congr_of_le (fun _ _ => rfl) _ k le_rfl
  apply coeff_prod_congr_of_le Finset.univ
  intro i _ j hj
  by_cases hβi : β i ≤ d i
  · simp only [hβi, ↓reduceIte, map_mul, substT_C, map_pow, map_add, substT_eval₂_C, substT_X, hcP i]
    apply coeff_mul_congr_of_le (fun _ _ => rfl) _ j le_rfl
    apply coeff_pow_congr_of_le _ (d i - β i)
    intro r hr
    rw [map_add, map_add]
    congr 1
    have h0 := hg_trunc i r (by omega)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  · simp only [hβi, ↓reduceIte, map_zero]

/-- **Non-Torsion Parameter-Change Transfer (`surjective_polarEvFormal_of_jet_surjective`):**
Given `K` centres `Q_l = (X_l, Y_l, Z_l)` on `Y² Z = X³ + A X Z² + B Z³` with `Y_l ≠ 0, Z_l ≠ 0`,
`P l : AffinePoint ℂ (A : ℂ) (B : ℂ) m` with `x_l = X_l / Z_l`, `y_l = Y_l / Z_l`,
`c_{l,i} = lam l * (p i / q i)`, and Taylor truncations `g l i` matching `ellSeriesComplex A B`
along `bosmaTSeries A B (X l) (Y l) (Z l)` to degree `< ⌈H / v 0⌉₊`:
surjectivity of `ev_formal : polarSectionSubmodule → (Fin K → WeightedJetIdx v H → ℂ)`
immediately implies surjectivity of `SectionSpaceEquiv.polarEvFormal`! -/
theorem surjective_polarEvFormal_of_jet_surjective {m K J : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 ≤ w₀_pol) (wR : Fin m → ℝ)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ)
    (hY : ∀ l, Y l ≠ 0) (hZ : ∀ l, Z l ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : Fin K → AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : ∀ l, (P l).x₀ = X l / Z l)
    (hyP : ∀ l, (P l).y₀ = Y l / Z l)
    (hcP : ∀ l i, (P l).c i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j < Nat.ceil (H / v 0),
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C (bosmaTSeries A B (X l) (Y l) (Z l))) = 0)
    (idx : Fin J → JetIdx m) (hidx_inj : Function.Injective idx)
    (hidx_lt : ∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < H)
    (hsurj_jet : Function.Surjective
      (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H =>
        fun l : Fin K =>
          jetTrunc v H
            (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) :
    Function.Surjective (polarEvFormal hw₀_pol wR H A B lam X Y Z p q idx) := by
  let t : Fin K → PowerSeries ℂ := fun l => bosmaTSeries A B (X l) (Y l) (Z l)
  have ht0 : ∀ l, PowerSeries.constantCoeff (t l) = 0 :=
    fun l => constantCoeff_bosmaTSeries A B (X l) (hY l) (hZ l)
  have ht1 : ∀ l, PowerSeries.coeff 1 (t l) ≠ 0 := by
    intro l
    have hcurve : (Y l / Z l) ^ 2 = (X l / Z l) ^ 3 + (A : ℂ) * (X l / Z l) + (B : ℂ) := by
      rw [← hxP l, ← hyP l]; exact (P l).onCurve
    rw [coeff_one_bosmaTSeries A B (hY l) (hZ l) hcurve]
    exact mul_ne_zero two_ne_zero (div_ne_zero (hY l) (hZ l))
  have hbij := piReparamWeightedJetOfSeries_bijective ht0 ht1 v hv0 H
  let restrict : (Fin K → WeightedJetIdx v H → ℂ) → (Fin K × Fin J → ℂ) :=
    fun y lj => y lj.1 ⟨consFinsupp (idx lj.2).1 (idx lj.2).2, hidx_lt lj.2⟩
  have hrestrict_surj : Function.Surjective restrict := by
    intro z
    let y : Fin K → WeightedJetIdx v H → ℂ := fun l α =>
      if h : ∃ j : Fin J, consFinsupp (idx j).1 (idx j).2 = α.1
      then z (l, h.choose) else 0
    refine ⟨y, ?_⟩
    funext ⟨l, j⟩
    dsimp only [restrict, y]
    have hex : ∃ j' : Fin J, consFinsupp (idx j').1 (idx j').2 =
        consFinsupp (idx j).1 (idx j).2 := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    have hch := hex.choose_spec
    have h1 : (idx hex.choose).1 = (idx j).1 := by
      have := congrArg (fun α : Fin (m + 1) →₀ ℕ => α 0) hch
      simpa using this
    have h2 : (idx hex.choose).2 = (idx j).2 := by
      funext i
      have := congrArg (fun α : Fin (m + 1) →₀ ℕ => α i.succ) hch
      simpa using this
    exact Prod.ext rfl (hidx_inj (Prod.ext h1 h2))
  have hfactor : ∀ s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H,
      polarEvFormal hw₀_pol wR H A B lam X Y Z p q idx s =
        restrict (piReparamWeightedJetOfSeries t v hv0 H
          (fun l => jetTrunc v H
            (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) := by
    intro s
    funext ⟨l, j⟩
    dsimp only [restrict, piReparamWeightedJetOfSeries, LinearMap.coe_mk, AddHom.coe_mk]
    let k := (idx j).1
    let β := (idx j).2
    have hlt_fib : k < fiberBound v H β :=
      (vWeight_consFinsupp_lt_iff v hv0 H k β).mp (hidx_lt j)
    have hlt_ceil : k < Nat.ceil (H / v 0) := by
      rw [Nat.lt_ceil, lt_div_iff₀ hv0]
      have hsum_nn : 0 ≤ ∑ i : Fin m, v i.succ * (β i : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hv i.succ) (Nat.cast_nonneg _)
      have hvw := hidx_lt j
      rw [vWeight_consFinsupp] at hvw
      linarith
    have hreparam := reparamWeightedJetOfSeries_apply_cons (t l) v hv0 H
      (jetTrunc v H (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))
      β ⟨k, hlt_fib⟩
    rw [hreparam]
    change PowerSeries.coeff k
        ((polarFormalSeries A B (lam l) (X l) (Y l) (Z l) p q s.1).coeff
          (Finsupp.equivFunOnFinite.symm β)) =
      ∑ r : Fin (fiberBound v H β),
        PowerSeries.coeff k ((t l) ^ r.val) *
          MvPowerSeries.coeff (consFinsupp r.val β)
            (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1)
    rw [polarFormalSeries_coeff_eq_reparam A B (lam l) (X l) (Y l) (Z l) (hY l) (hZ l) p q
      (P l) (hxP l) (hyP l) (hcP l) (g l) (Nat.ceil (H / v 0)) (hg_trunc l) s.1 hlt_ceil β]
    rw [Fin.sum_univ_eq_sum_range (fun r => PowerSeries.coeff k ((t l) ^ r) *
      MvPowerSeries.coeff (consFinsupp r β)
        (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (fiberBound v H β) :=
      Finset.range_mono (Nat.succ_le_of_lt hlt_fib)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · intro r _ hr_not
      have hkr : k < r := by
        rw [Finset.mem_range] at hr_not
        omega
      rw [coeff_pow_eq_zero_of_lt (ht0 l) hkr, zero_mul]
  intro z
  obtain ⟨y, hy⟩ := hrestrict_surj z
  obtain ⟨y', hy'⟩ := hbij.2 y
  obtain ⟨s, hs⟩ := hsurj_jet y'
  dsimp only at hs
  refine ⟨s, ?_⟩
  rw [hfactor s, hs, hy', hy]

/-- Corollary: surjectivity of `ConcreteEvalAndRowExpansion.concreteEvFormal` from weighted jet
surjectivity of `formalExpand` on `polarSectionSubmodule`. -/
theorem surjective_concreteEvFormal_of_jet_surjective {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ)
    (hY : ∀ l, Y l ≠ 0) (hZ : ∀ l, Z l ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (P : Fin K → AffinePoint ℂ (A : ℂ) (B : ℂ) m)
    (hxP : ∀ l, (P l).x₀ = X l / Z l)
    (hyP : ∀ l, (P l).y₀ = Y l / Z l)
    (hcP : ∀ l i, (P l).c i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j < Nat.ceil (H / v 0),
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C (bosmaTSeries A B (X l) (Y l) (Z l))) = 0)
    (idx : Fin J → JetIdx m) (hidx_inj : Function.Injective idx)
    (hidx_lt : ∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < H)
    (hsurj_jet : Function.Surjective
      (fun s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol.le wR H =>
        fun l : Fin K =>
          jetTrunc v H
            (formalExpand (P l) (by rw [hyP l]; exact div_ne_zero (hY l) (hZ l)) (g l) s.1))) :
    Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR H A B lam X Y Z p q idx) :=
  surjective_concreteEvFormal_of_polarEvFormal hw₀_pol hH wR hwR hd_H A B lam X Y Z p q idx
    (surjective_polarEvFormal_of_jet_surjective hw₀_pol.le wR A B lam X Y Z hY hZ p q P hxP hyP hcP
      v hv hv0 g hg_trunc idx hidx_inj hidx_lt hsurj_jet)

end NonTorsionParameterChange

/-! ### Section 4: Origin-Centered Period Branch -/

section OriginCenteredParameterChange

/-- Origin-centered formal series with polynomial affine shifts `g : Fin m → Polynomial ℂ`
(replacing `ellSeriesComplex A B` with `(g i).eval₂ PowerSeries.C PowerSeries.X`) around the
centre `(0, c 0, ..., c (m - 1))` in `(z, X_1, ..., X_m)`. -/
def originFormalSeriesWithPoly {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (c : Fin m → ℂ) (g : Fin m → Polynomial ℂ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ (A : ℂ) (B : ℂ))) :
    MvPolynomial (Fin m) (PowerSeries ℂ) :=
  ∑ d ∈ P.support,
    MvPolynomial.C
      ((∑ a₀ ∈ (P.coeff d).p.support,
          PowerSeries.C ((P.coeff d).p.coeff a₀) *
            (F0_O ^ a₀ * F1_O ^ 0 * (F2_O A B) ^ (d_H - a₀ - 0))) +
       (∑ a₀ ∈ (P.coeff d).q.support,
          PowerSeries.C ((P.coeff d).q.coeff a₀) *
            (F0_O ^ a₀ * F1_O ^ 1 * (F2_O A B) ^ (d_H - a₀ - 1)))) *
    ∏ i : Fin m,
      (MvPolynomial.C (PowerSeries.C (c i) + (g i).eval₂ PowerSeries.C PowerSeries.X) +
        MvPolynomial.X i) ^ (d i)

/-- Weighted jet evaluation of `originFormalSeriesWithPoly` at the `K` centres
`(0, c l 0, ..., c l (m - 1))` on `polarSectionSubmodule`. -/
def originWeightedJetEv {m K : ℕ} {w₀_pol : ℝ} (hw₀_pol : 0 ≤ w₀_pol)
    (wR : Fin m → ℝ) (H : ℝ) (A B : ℤ) (d_H : ℕ)
    (c : Fin K → Fin m → ℂ) (g : Fin K → Fin m → Polynomial ℂ)
    (v : Fin (m + 1) → ℝ)
    (s : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H)
    (l : Fin K) (α : WeightedJetIdx v H) : ℂ :=
  PowerSeries.coeff (α.1 0)
    ((originFormalSeriesWithPoly A B d_H (c l) (g l) s.1).coeff
      (Finsupp.equivFunOnFinite.symm (tailOfFinsupp α.1)))

/-- Agreement of `polarOriginFormalSeries` and `originFormalSeriesWithPoly` on all `[z^k u^β]`
coefficients with `k < N` whenever `g` agrees with `ellSeriesComplex A B` to order `< N`. -/
theorem polarOriginFormalSeries_coeff_eq_withPoly {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (c : Fin m → ℂ) (hc : ∀ i, c i = lam * ((p i : ℂ) / (q i : ℂ)))
    (g : Fin m → Polynomial ℂ) (N : ℕ)
    (hg_trunc : ∀ i : Fin m, ∀ j < N,
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g i).eval₂ PowerSeries.C PowerSeries.X) = 0)
    (s : R_EA (A : ℂ) (B : ℂ) m) {k : ℕ} (hk : k < N) (β : Fin m → ℕ) :
    PowerSeries.coeff k
        ((polarOriginFormalSeries A B d_H lam p q s).coeff (Finsupp.equivFunOnFinite.symm β)) =
      PowerSeries.coeff k
        ((originFormalSeriesWithPoly A B d_H c g s).coeff (Finsupp.equivFunOnFinite.symm β)) := by
  unfold polarOriginFormalSeries originFormalSeriesWithPoly
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_mvPoly_C_mul_prod_add_X, coeff_mvPoly_C_mul_prod_add_X]
  apply coeff_mul_congr_of_le (fun _ _ => rfl) _ k le_rfl
  apply coeff_prod_congr_of_le Finset.univ
  intro i _ j hj
  by_cases hβi : β i ≤ d i
  · simp only [hβi, ↓reduceIte]
    apply coeff_mul_congr_of_le (fun _ _ => rfl) _ j le_rfl
    apply coeff_pow_congr_of_le _ (d i - β i)
    intro r hr
    rw [map_add, map_add, hc i]
    congr 1
    have h0 := hg_trunc i r (by omega)
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  · simp only [hβi, ↓reduceIte]

/-- **Origin-Centered Period Branch Transfer (`surjective_polarOriginEvFormal_of_jet_surjective`):**
Whenever the weighted jet map `originWeightedJetEv` around the `K` centres `(0, c_{l,1}, ..., c_{l,m})`
in `(z, X_1, ..., X_m)` (with polynomial shifts `g l i` matching `ellSeriesComplex A B` to degree
`< ⌈H / v 0⌉₊`) is surjective on `polarSectionSubmodule`, the origin-centered jet evaluation
`SectionSpaceEquiv.polarOriginEvFormal` is **surjective**. -/
theorem surjective_polarOriginEvFormal_of_jet_surjective {m K J : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 ≤ w₀_pol) (wR : Fin m → ℝ)
    (A B : ℤ) (d_H : ℕ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (c : Fin K → Fin m → ℂ) (hc : ∀ l i, c l i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j < Nat.ceil (H / v 0),
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C PowerSeries.X) = 0)
    (idx : Fin J → JetIdx m) (hidx_inj : Function.Injective idx)
    (hidx_lt : ∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < H)
    (hsurj_jet : Function.Surjective (originWeightedJetEv hw₀_pol wR H A B d_H c g v)) :
    Function.Surjective (polarOriginEvFormal hw₀_pol wR H A B d_H lam p q idx) := by
  intro z
  let y : Fin K → WeightedJetIdx v H → ℂ := fun l α =>
    if h : ∃ j : Fin J, consFinsupp (idx j).1 (idx j).2 = α.1
    then z (l, h.choose) else 0
  obtain ⟨s, hs⟩ := hsurj_jet y
  refine ⟨s, ?_⟩
  funext ⟨l, j⟩
  have hlt_ceil : (idx j).1 < Nat.ceil (H / v 0) := by
    rw [Nat.lt_ceil, lt_div_iff₀ hv0]
    have hsum_nn : 0 ≤ ∑ i : Fin m, v i.succ * ((idx j).2 i : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i.succ) (Nat.cast_nonneg _)
    have hvw := hidx_lt j
    rw [vWeight_consFinsupp] at hvw
    linarith
  change PowerSeries.coeff (idx j).1
      ((polarOriginFormalSeries A B d_H (lam l) p q s.1).coeff
        (Finsupp.equivFunOnFinite.symm (idx j).2)) = z (l, j)
  rw [polarOriginFormalSeries_coeff_eq_withPoly A B d_H (lam l) p q (c l) (hc l) (g l)
    (Nat.ceil (H / v 0)) (hg_trunc l) s.1 hlt_ceil (idx j).2]
  let α : WeightedJetIdx v H := ⟨consFinsupp (idx j).1 (idx j).2, hidx_lt j⟩
  have hval := congrFun (congrFun hs l) α
  have hα_eval : originWeightedJetEv hw₀_pol wR H A B d_H c g v s l α =
      PowerSeries.coeff (idx j).1
        ((originFormalSeriesWithPoly A B d_H (c l) (g l) s.1).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
    simp [originWeightedJetEv, α]
  rw [← hα_eval, hval]
  dsimp only [y, α]
  have hex : ∃ j' : Fin J, consFinsupp (idx j').1 (idx j').2 =
      consFinsupp (idx j).1 (idx j).2 := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  have hch := hex.choose_spec
  have h1 : (idx hex.choose).1 = (idx j).1 := by
    have := congrArg (fun γ : Fin (m + 1) →₀ ℕ => γ 0) hch
    simpa using this
  have h2 : (idx hex.choose).2 = (idx j).2 := by
    funext i
    have := congrArg (fun γ : Fin (m + 1) →₀ ℕ => γ i.succ) hch
    simpa using this
  exact Prod.ext rfl (hidx_inj (Prod.ext h1 h2))

/-- Corollary: surjectivity of `OriginPeriodEval.originEvFormal` from origin-centered weighted jet
surjectivity on `polarSectionSubmodule`. -/
theorem surjective_originEvFormal_of_jet_surjective {m K J d_H : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 < w₀_pol) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (hd_H : ∀ a₀ : ℕ, ∀ b : Fin 2, w₀_pol * ((2 * a₀ + 3 * b.val : ℕ) : ℝ) ≤ H → a₀ + b.val ≤ d_H)
    (A B : ℤ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (c : Fin K → Fin m → ℂ) (hc : ∀ l i, c l i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j < Nat.ceil (H / v 0),
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C PowerSeries.X) = 0)
    (idx : Fin J → JetIdx m) (hidx_inj : Function.Injective idx)
    (hidx_lt : ∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < H)
    (hsurj_jet : Function.Surjective (originWeightedJetEv hw₀_pol.le wR H A B d_H c g v)) :
    Function.Surjective (originEvFormal (d_H := d_H) wR hwR H A B lam p q idx) :=
  surjective_originEvFormal_of_polarOriginEvFormal hw₀_pol hH wR hwR hd_H A B lam p q idx
    (surjective_polarOriginEvFormal_of_jet_surjective hw₀_pol.le wR A B d_H lam p q c hc v hv hv0
      g hg_trunc idx hidx_inj hidx_lt hsurj_jet)

/-- General reparametrized origin-centered transfer: if an arbitrary weighted jet map `ev` is
intertwined with `originWeightedJetEv` via `piReparamWeightedJetOfSeries t` for series `t l` with
`t l (0) = 0` and `coeff 1 (t l) ≠ 0` (e.g., `t l = ellSeriesComplex A B` or `t l = F0_O`),
surjectivity of `ev` transfers directly to `polarOriginEvFormal`. -/
theorem surjective_polarOriginEvFormal_of_reparam_jet_surjective {m K J : ℕ}
    {w₀_pol H : ℝ} (hw₀_pol : 0 ≤ w₀_pol) (wR : Fin m → ℝ)
    (A B : ℤ) (d_H : ℕ) (lam : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (c : Fin K → Fin m → ℂ) (hc : ∀ l i, c l i = lam l * ((p i : ℂ) / (q i : ℂ)))
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a) (hv0 : 0 < v 0)
    (g : Fin K → Fin m → Polynomial ℂ)
    (hg_trunc : ∀ l i, ∀ j < Nat.ceil (H / v 0),
      PowerSeries.coeff j (ellSeriesComplex A B -
        (g l i).eval₂ PowerSeries.C PowerSeries.X) = 0)
    (t : Fin K → PowerSeries ℂ)
    (ht0 : ∀ l, PowerSeries.constantCoeff (t l) = 0)
    (ht1 : ∀ l, PowerSeries.coeff 1 (t l) ≠ 0)
    (ev : polarSectionSubmodule (A : ℂ) (B : ℂ) w₀_pol hw₀_pol wR H →
      (Fin K → WeightedJetIdx v H → ℂ))
    (hintertwine : ∀ s,
      originWeightedJetEv hw₀_pol wR H A B d_H c g v s =
        piReparamWeightedJetOfSeries t v hv0 H (ev s))
    (idx : Fin J → JetIdx m) (hidx_inj : Function.Injective idx)
    (hidx_lt : ∀ j : Fin J, vWeight v (consFinsupp (idx j).1 (idx j).2) < H)
    (hsurj_ev : Function.Surjective ev) :
    Function.Surjective (polarOriginEvFormal hw₀_pol wR H A B d_H lam p q idx) := by
  have hbij := piReparamWeightedJetOfSeries_bijective ht0 ht1 v hv0 H
  have hsurj_orig : Function.Surjective (originWeightedJetEv hw₀_pol wR H A B d_H c g v) := by
    have hfun : originWeightedJetEv hw₀_pol wR H A B d_H c g v =
        (piReparamWeightedJetOfSeries t v hv0 H) ∘ ev := funext hintertwine
    rw [hfun]
    exact hbij.2.comp hsurj_ev
  exact surjective_polarOriginEvFormal_of_jet_surjective hw₀_pol wR A B d_H lam p q c hc v hv hv0
    g hg_trunc idx hidx_inj hidx_lt hsurj_orig

end OriginCenteredParameterChange

end EllipticLog.JetParameterBridge
