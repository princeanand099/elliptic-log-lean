import EllipticLog.BivariateDivisorAndPushforward
import EllipticLog.BivariateCurveNefBridge
import EllipticLog.BivariateNakaiVanishing
import EllipticLog.BivariateBlowupEuler
import EllipticLog.BlowupAmplenessBridge
import EllipticLog.ProjectiveSubvarietyCohomology
import Mathlib.RingTheory.Nullstellensatz

/-!
# Unconditional Bivariate Nakai–Moishezon `H¹` Vanishing Closure

This module resolves all three obstructions identified in `BivariateDivisorAndPushforward.lean`
and `hneg_ray_section` in `BivariateCurveNefBridge.lean`, proving the unconditional bivariate
Nakai–Moishezon `H¹` vanishing theorem `bivariate_nakai_H1_vanishing_unconditional` from ONLY
the horizontal curve inequality `hcurve_horiz` (strictly on top of Mathlib, ZERO `sorry`,
ZERO `axiom`, ZERO `native_decide`).
-/

noncomputable section

open scoped BigOperators
open scoped Classical
open Polynomial
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.ConcreteNakaiSystem
open EllipticLog.CurveBaseBlowup
open EllipticLog.BivariateNakaiVanishing
open EllipticLog.BivariateDivisorAndPushforward
open EllipticLog.BivariateCurveNefBridge

namespace EllipticLog.BivariateAmplenessClosure

/-! ### Section 1: Open Ample Cone & Bihomogeneous Prime Filtration -/

section OpenAmpleCone

/-- An integer bidegree `(α, β) : ℤ × ℤ` lies in the open rational ample cone spanned by
`D₁ = A_geom - (1 + σ) • E_geom k₀_gen` and `D₂ = (k_seg + k₀_gen) • A_geom - E_geom k₀_gen`
(with the convention `bihomSliceModule I hI k_seg α β ↔ (α, -β) ∈ Div2`). -/
def InAmpleCone (k_seg k₀_gen : ℕ) (σ : ℚ) (α β : ℤ) : Prop :=
  ∃ c₁ c₂ : ℚ, 0 < c₁ ∧ 0 < c₂ ∧
    (α : ℚ) = c₁ * (1 - (1 + σ) * (k₀_gen : ℚ)) + c₂ * (k_seg : ℚ) ∧
    (β : ℚ) = c₁ * (1 + σ) + c₂

lemma inAmpleCone_beta_pos {k_seg k₀_gen : ℕ} {σ : ℚ} (hσ : 0 < σ) {α β : ℤ}
    (h : InAmpleCone k_seg k₀_gen σ α β) : 1 ≤ β := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, _, hβ⟩
  have hpos : (0 : ℚ) < (β : ℚ) := by
    rw [hβ]
    have h1 : 0 < c₁ * (1 + σ) := mul_pos hc₁ (by linarith)
    linarith
  have hposZ : (0 : ℤ) < β := by exact_mod_cast hpos
  omega

lemma inAmpleCone_A_sub_E {k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ) :
    InAmpleCone k_seg k₀_gen σ (1 - (k₀_gen : ℤ)) 1 := by
  let K : ℚ := (k_seg : ℚ) + (k₀_gen : ℚ)
  have hK_ge2 : (2 : ℚ) ≤ K := by
    have : 2 ≤ k_seg + k₀_gen := by omega
    dsimp only [K]; exact_mod_cast this
  have hden_pos : 0 < (1 + σ) * K - 1 := by nlinarith
  have hden_ne : (1 + σ) * K - 1 ≠ 0 := hden_pos.ne'
  refine ⟨(K - 1) / ((1 + σ) * K - 1), σ / ((1 + σ) * K - 1),
    div_pos (by linarith) hden_pos, div_pos hσ hden_pos, ?_, ?_⟩
  · push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
    dsimp only [K]; ring
  · push_cast
    rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
    dsimp only [K]; ring

lemma inAmpleCone_mul_pos {k_seg k₀_gen m : ℕ} {σ : ℚ} (hm : 1 ≤ m) {α β : ℤ}
    (h : InAmpleCone k_seg k₀_gen σ α β) :
    InAmpleCone k_seg k₀_gen σ ((m : ℤ) * α) ((m : ℤ) * β) := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, hα, hβ⟩
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℚ) * c₁, (m : ℚ) * c₂, mul_pos hmQ hc₁, mul_pos hmQ hc₂, ?_, ?_⟩
  · push_cast; rw [hα]; ring
  · push_cast; rw [hβ]; ring

lemma inAmpleCone_sub_segre {k_seg k₀_gen : ℕ} {σ : ℚ} {α β : ℤ}
    (h : InAmpleCone k_seg k₀_gen σ α β) :
    ∃ m : ℕ, 1 ≤ m ∧ InAmpleCone k_seg k₀_gen σ ((m : ℤ) * α - (k_seg : ℤ)) ((m : ℤ) * β - 1) := by
  rcases h with ⟨c₁, c₂, hc₁, hc₂, hα, hβ⟩
  rcases exists_nat_gt (1 / c₂) with ⟨m₀, hm₀⟩
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_gt : 1 / c₂ < (m : ℚ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 1 m₀)
  have hmc₂ : 1 < (m : ℚ) * c₂ := by
    have := (div_lt_iff₀ hc₂).mp hm_gt
    linarith
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨m, hm1, (m : ℚ) * c₁, (m : ℚ) * c₂ - 1, mul_pos hmQ hc₁, by linarith, ?_, ?_⟩
  · push_cast; rw [hα]; ring
  · push_cast; rw [hβ]; ring

lemma inAmpleCone_div2_eq {k_seg k₀_gen : ℕ} {σ : ℚ} {α β : ℤ} {c₁ c₂ : ℚ}
    (hα : (α : ℚ) = c₁ * (1 - (1 + σ) * (k₀_gen : ℚ)) + c₂ * (k_seg : ℚ))
    (hβ : (β : ℚ) = c₁ * (1 + σ) + c₂) :
    ((α : ℝ), -(β : ℝ)) =
      (c₁ : ℝ) • (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen) +
        (c₂ : ℝ) • (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen) := by
  ext
  · simp only [A_geom, E_geom, A_div2, Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
      smul_eq_mul, mul_one]
    have hαR : (α : ℝ) = (c₁ : ℝ) * (1 - (1 + (σ : ℝ)) * (k₀_gen : ℝ)) + (c₂ : ℝ) * (k_seg : ℝ) := by
      exact_mod_cast hα
    rw [hαR]; push_cast; ring
  · simp only [A_geom, E_geom, A_div2, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
      smul_eq_mul, mul_zero, zero_sub, mul_one]
    have hβR : (β : ℝ) = (c₁ : ℝ) * (1 + (σ : ℝ)) + (c₂ : ℝ) := by
      exact_mod_cast hβ
    rw [hβR]; ring

/-- For any `(α, β) ∈ InAmpleCone`, `c₁ D₁ + c₂ D₂` has strictly positive `d`-th self-intersection
whenever all mixed intersections of `(D₁, D₂)` are nonnegative and `D₂^d > 0`. -/
lemma inAmpleCone_snapperKleiman_pos {d k_seg k₀_gen : ℕ} {σ : ℚ} {α β : ℤ}
    (hcone : InAmpleCone k_seg k₀_gen σ α β) (Q : MvPolynomial (Fin 2) ℚ)
    (hnef : ∀ r ≤ d,
      0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (mixedArg d r (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
          (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)))
    (hample : 0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
      (constArg d (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) :
    0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d ((α : ℝ), -(β : ℝ))) := by
  rcases hcone with ⟨c₁, c₂, hc₁, hc₂, hα, hβ⟩
  let D₁ : Div2 := A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen
  let D₂ : Div2 := ((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen
  have hcomb : ((α : ℝ), -(β : ℝ)) = (c₁ : ℝ) • D₁ + (c₂ : ℝ) • D₂ :=
    inAmpleCone_div2_eq hα hβ
  have hbin := symm_multilinear_binomial_expansion
    (snapperKleimanForm d (snapperKleimanCoeffs d Q))
    (snapperKleimanForm_isSymm d _) D₁ D₂ (c₁ : ℝ) (c₂ : ℝ)
  rw [hcomb, hbin]
  have hc₁R : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁
  have hc₂R : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast hc₂
  have hterm_nn : ∀ j ∈ Finset.range (d + 1),
      0 ≤ (Nat.choose d j : ℝ) * (c₁ : ℝ) ^ j * (c₂ : ℝ) ^ (d - j) *
        snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d j D₁ D₂) := by
    intro j hj
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc₁R.le _))
      (pow_nonneg hc₂R.le _)) (hnef j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have h0_pos : 0 < (Nat.choose d 0 : ℝ) * (c₁ : ℝ) ^ 0 * (c₂ : ℝ) ^ (d - 0) *
      snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d 0 D₁ D₂) := by
    rw [mixedArg_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    exact mul_pos (pow_pos hc₂R d) hample
  calc 0 < (Nat.choose d 0 : ℝ) * (c₁ : ℝ) ^ 0 * (c₂ : ℝ) ^ (d - 0) *
        snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d 0 D₁ D₂) := h0_pos
    _ ≤ ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℝ) * (c₁ : ℝ) ^ j * (c₂ : ℝ) ^ (d - j) *
          snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d j D₁ D₂) :=
      Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.succ_pos d))

/-- Euler characteristic finite differences along any `(α, β) ∈ InAmpleCone`:
vanishes at order `d + 1` and is strictly positive at order `d`. -/
lemma inAmpleCone_eulerChar_diff {N M_gen k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    {d : ℕ}
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d)
    {α β : ℤ} (hcone : InAmpleCone k_seg k₀_gen σ α β)
    (hnef : ∀ Q : MvPolynomial (Fin 2) ℚ,
      (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
      ∀ r ≤ d,
        0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q)
          (mixedArg d r (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
            (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) :
    (∀ n : ℤ, fwdDiffIter (d + 1) (fun m => bihomEulerChar hk_seg I_bihom hI (m * α) (m * β)) n = 0) ∧
    0 < fwdDiffIter d (fun m => bihomEulerChar hk_seg I_bihom hI (m * α) (m * β)) 0 := by
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
  have hno_irrel : irrelQuotIdeal I_proj ∉
      associatedPrimes (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj) := by
    have hsat_eq : I_proj = satIdeal I_proj := by
      rw [← comap_bihomSatIdeal_eq_satIdeal, hSat]
    rw [hsat_eq]
    exact satIdeal_no_irrel_associatedPrimes _
  rcases bivariate_snapper_kleiman_poly I_proj
    (isGradedSubmodule_comap_weightedSegreEmb I_bihom hI k_seg)
    hProper hno_irrel k_seg
    (fun a b => bihomEulerChar hk_seg I_bihom hI a (-b))
    (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hI i j hij a b)
    (fun m => by
      rw [neg_neg, mul_comm (k_seg : ℤ) m]
      exact bihomEulerChar_segre_eq hk_seg I_bihom hI _ m) with
    ⟨Q, hQ_deg, hQ_eval, hQ_pos⟩
  rw [hdim] at hQ_deg hQ_pos
  have hample : 0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
      (constArg d (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen)) := by
    rw [ample_geom_eq_segre]; exact hQ_pos
  have hpos_sk : 0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d ((α : ℝ), -(β : ℝ))) :=
    inAmpleCone_snapperKleiman_pos hcone Q (hnef Q hQ_eval) hample
  let P : Polynomial ℚ := linePoly (α : ℚ) (-(β : ℚ)) Q
  have hP_deg : P.natDegree ≤ d := linePoly_natDegree_le d (α : ℚ) (-(β : ℚ)) Q hQ_deg
  have hP_eval : ∀ m : ℤ, (bihomEulerChar hk_seg I_bihom hI (m * α) (m * β) : ℚ) = P.eval (m : ℚ) := by
    intro m
    have h1 := hQ_eval (m * α) (-(m * β))
    rw [neg_neg] at h1
    rw [h1]
    dsimp only [P]
    rw [linePoly_eval]
    refine congrArg (fun v => MvPolynomial.eval v Q) ?_
    ext idx; fin_cases idx
    · simp; ring
    · simp; ring
  have hfwd := fwdDiffIter_of_poly d (fun m => bihomEulerChar hk_seg I_bihom hI (m * α) (m * β)) P hP_deg hP_eval
  refine ⟨hfwd.1, ?_⟩
  have htop_eq :
      (((fwdDiffIter d (fun m => bihomEulerChar hk_seg I_bihom hI (m * α) (m * β)) 0 : ℤ) : ℚ) : ℝ) =
        snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d ((α : ℝ), -(β : ℝ))) := by
    rw [hfwd.2]
    have h1 := linePoly_top_coeff_eq_snapperKleiman d (α : ℚ) (-(β : ℚ)) Q
    simpa only [P, Rat.cast_intCast, Rat.cast_neg] using h1
  have hR : (0 : ℝ) <
      (((fwdDiffIter d (fun m => bihomEulerChar hk_seg I_bihom hI (m * α) (m * β)) 0 : ℤ) : ℚ) : ℝ) :=
    htop_eq ▸ hpos_sk
  exact_mod_cast hR

end OpenAmpleCone

/-! ### Section 1B: Bihomogeneous Prime Filtration -/

section BihomPrimeFiltration

variable {N M_gen : ℕ}

private lemma mem_colon_span_singleton {R : Type*} [CommRing R] (I : Ideal R) (F G : R) :
    G ∈ I.colon (Ideal.span {F}) ↔ G * F ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h; simpa [smul_eq_mul, mul_comm] using h F (Ideal.mem_span_singleton_self F)
  · intro h p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨r, rfl⟩
    have : G • (F * r) = r * (G * F) := by simp [smul_eq_mul]; ring
    rw [this]; exact I.mul_mem_left r h

/-- Every bihomogeneous prime ideal `P` is either saturated (`bihomSatIdeal k_seg P = P`) or
saturates to `⊤`. -/
lemma bihomSatIdeal_eq_self_or_top_of_isPrime (k_seg : ℕ)
    (P : Ideal (BihomRing N M_gen)) (hP : P.IsPrime) :
    bihomSatIdeal k_seg P = P ∨ bihomSatIdeal k_seg P = ⊤ := by
  by_cases hall : ∀ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∈ P
  · right
    rw [Ideal.eq_top_iff_one]
    refine ⟨1, fun ν => ?_⟩
    rw [pow_one, mul_one]
    exact hall ν
  · left
    push Not at hall
    rcases hall with ⟨ν, hν⟩
    apply le_antisymm _ (le_bihomSatIdeal k_seg P)
    intro F ⟨r, hr⟩
    have hmul : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ r * F ∈ P := hr ν
    rcases hP.mem_or_mem hmul with hpow | hF
    · exact absurd (hP.mem_of_pow_mem r hpow) hν
    · exact hF

/-- For any two bihomogeneous ideals `I < J` in `BihomRing N M_gen`, there exists a bihomogeneous
element `F ∈ J \ I` of some bidegree `(d₁, d₂)` such that `P = I.colon (Ideal.span {F})` is a
bihomogeneous prime ideal with `I ≤ P`. -/
lemma exists_bihom_colon_prime
    (I J : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J)
    (hIJ : I < J) :
    ∃ (d₁ d₂ : ℕ) (F : BihomRing N M_gen),
      IsBihomogeneous F d₁ d₂ ∧ F ∈ J ∧ F ∉ I ∧
      (I.colon (Ideal.span {F})).IsPrime ∧
      IsBihomogeneousIdeal (I.colon (Ideal.span {F})) := by
  have hex₀ : ∃ (d₁ d₂ : ℕ) (F : BihomRing N M_gen), IsBihomogeneous F d₁ d₂ ∧ F ∈ J ∧ F ∉ I := by
    have hnotle : ¬ J ≤ I := not_le_of_gt hIJ
    rw [IsConcreteLE.not_le_iff_exists] at hnotle
    rcases hnotle with ⟨G, hGJ, hGI⟩
    by_contra hall
    push Not at hall
    apply hGI
    rw [← sum_bihomComponent G]
    refine Submodule.sum_mem I fun i _ => Submodule.sum_mem I fun j _ => ?_
    exact hall i j (bihomComponent i j G) (bihomComponent_isBihomogeneous i j G) (hJ G hGJ i j)
  let S : Set (Ideal (BihomRing N M_gen)) :=
    { K | ∃ (d₁ d₂ : ℕ) (F : BihomRing N M_gen),
      IsBihomogeneous F d₁ d₂ ∧ F ∈ J ∧ F ∉ I ∧ K = I.colon (Ideal.span {F}) }
  have hS_ne : S.Nonempty := by
    rcases hex₀ with ⟨d₁, d₂, F₀, hF₀, hF₀J, hF₀I⟩
    exact ⟨I.colon (Ideal.span {F₀}), d₁, d₂, F₀, hF₀, hF₀J, hF₀I, rfl⟩
  rcases set_has_maximal_iff_noetherian.mpr inferInstance S hS_ne with ⟨P, hPS, hPmax⟩
  rcases hPS with ⟨d₁, d₂, F, hF, hFJ, hFI, rfl⟩
  have hP_bihom : IsBihomogeneousIdeal (I.colon (Ideal.span {F})) := by
    intro G hG i j
    rw [mem_colon_span_singleton] at hG ⊢
    rw [mul_comm] at hG ⊢
    have hcomp := hI (F * G) hG (i + d₁) (j + d₂)
    rw [bihomComponent_mul_of_isBihomogeneous hF G (i + d₁) (j + d₂)] at hcomp
    simp only [Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel] at hcomp
    exact hcomp
  refine ⟨d₁, d₂, F, hF, hFJ, hFI, ?_, hP_bihom⟩
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : BihomRing N M_gen) ∈ I.colon (Ideal.span {F}) := by rw [htop]; trivial
    rw [mem_colon_span_singleton, one_mul] at h1
    exact hFI h1
  · intro A B hAB
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA, hB⟩
    let P_id := I.colon (Ideal.span {F})
    have hex_lex : ∀ (G : BihomRing N M_gen), G ∉ P_id →
        ∃ (a₁ a₂ : ℕ), bihomComponent a₁ a₂ G ∉ P_id ∧
          ∀ i j : ℕ, (a₁ < i ∨ (i = a₁ ∧ a₂ < j)) → bihomComponent i j G ∈ P_id := by
      intro G hG
      let P₁ : ℕ → Prop := fun i => ∃ j ∈ Finset.range (G.totalDegree + 1), bihomComponent i j G ∉ P_id
      let s₁ : Finset ℕ := @Finset.filter ℕ P₁ (Classical.decPred P₁) (Finset.range (G.totalDegree + 1))
      have mem_s₁ : ∀ i, i ∈ s₁ ↔ i ∈ Finset.range (G.totalDegree + 1) ∧ P₁ i := fun i =>
        @Finset.mem_filter ℕ P₁ (Classical.decPred P₁) (Finset.range (G.totalDegree + 1)) i
      have hs₁_ne : s₁.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hG
        rw [← sum_bihomComponent G]
        refine Submodule.sum_mem P_id fun i hi => Submodule.sum_mem P_id fun j hj => ?_
        by_contra hnotP
        have hi_mem : i ∈ s₁ := (mem_s₁ i).mpr ⟨hi, j, hj, hnotP⟩
        rw [hemp] at hi_mem
        exact Finset.notMem_empty i hi_mem
      let a₁ : ℕ := s₁.max' hs₁_ne
      have ha₁_mem : a₁ ∈ s₁ := Finset.max'_mem s₁ hs₁_ne
      let s₂ : Finset ℕ := (Finset.range (G.totalDegree + 1)).filter
        (fun j => bihomComponent a₁ j G ∉ P_id)
      have hs₂_ne : s₂.Nonempty := by
        rcases ((mem_s₁ a₁).mp ha₁_mem).2 with ⟨j, hj, hjP⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjP⟩⟩
      let a₂ : ℕ := s₂.max' hs₂_ne
      have ha₂_mem : a₂ ∈ s₂ := Finset.max'_mem s₂ hs₂_ne
      refine ⟨a₁, a₂, (Finset.mem_filter.mp ha₂_mem).2, fun i j hij => ?_⟩
      by_cases hi_rng : i < G.totalDegree + 1
      · by_cases hj_rng : j < G.totalDegree + 1
        · by_contra hnotP
          rcases hij with hlt | ⟨rfl, hlt⟩
          · have hi_s₁ : i ∈ s₁ := (mem_s₁ i).mpr
              ⟨Finset.mem_range.mpr hi_rng, j, Finset.mem_range.mpr hj_rng, hnotP⟩
            have hle : i ≤ a₁ := Finset.le_max' s₁ i hi_s₁
            omega
          · have hj_s₂ : j ∈ s₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_rng, hnotP⟩
            have hle : j ≤ a₂ := Finset.le_max' s₂ j hj_s₂
            omega
        · rw [bihomComponent_eq_zero_of_gt (Or.inr (by omega))]
          exact P_id.zero_mem
      · rw [bihomComponent_eq_zero_of_gt (Or.inl (by omega))]
        exact P_id.zero_mem
    rcases hex_lex A hA with ⟨a₁, a₂, hAa, hAmax⟩
    rcases hex_lex B hB with ⟨b₁, b₂, hBb, hBmax⟩
    have hcomp_AB : bihomComponent (a₁ + b₁) (a₂ + b₂) (A * B) ∈ P_id :=
      hP_bihom (A * B) hAB (a₁ + b₁) (a₂ + b₂)
    have hA_ge : a₁ < A.totalDegree + 1 ∧ a₂ < A.totalDegree + 1 := by
      constructor
      · by_contra hlt; apply hAa
        rw [bihomComponent_eq_zero_of_gt (Or.inl (by omega))]; exact P_id.zero_mem
      · by_contra hlt; apply hAa
        rw [bihomComponent_eq_zero_of_gt (Or.inr (by omega))]; exact P_id.zero_mem
    have hB_ge : b₁ < B.totalDegree + 1 ∧ b₂ < B.totalDegree + 1 := by
      constructor
      · by_contra hlt; apply hBb
        rw [bihomComponent_eq_zero_of_gt (Or.inl (by omega))]; exact P_id.zero_mem
      · by_contra hlt; apply hBb
        rw [bihomComponent_eq_zero_of_gt (Or.inr (by omega))]; exact P_id.zero_mem
    have hprod_mem : bihomComponent a₁ a₂ A * bihomComponent b₁ b₂ B ∈ P_id := by
      have hexp : bihomComponent (a₁ + b₁) (a₂ + b₂) (A * B) =
          ∑ i₁ ∈ Finset.range (A.totalDegree + 1), ∑ j₁ ∈ Finset.range (A.totalDegree + 1),
          ∑ i₂ ∈ Finset.range (B.totalDegree + 1), ∑ j₂ ∈ Finset.range (B.totalDegree + 1),
            bihomComponent (a₁ + b₁) (a₂ + b₂) (bihomComponent i₁ j₁ A * bihomComponent i₂ j₂ B) := by
        conv_lhs => rw [← sum_bihomComponent A, ← sum_bihomComponent B]
        rw [Finset.sum_mul, bihomComponent_sum]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_mul, bihomComponent_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum, bihomComponent_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum, bihomComponent_sum]
      rw [hexp] at hcomp_AB
      have hterm_other : ∀ i₁ j₁ i₂ j₂ : ℕ,
          (i₁, j₁, i₂, j₂) ≠ (a₁, a₂, b₁, b₂) →
          bihomComponent (a₁ + b₁) (a₂ + b₂) (bihomComponent i₁ j₁ A * bihomComponent i₂ j₂ B) ∈ P_id := by
        intro i₁ j₁ i₂ j₂ hne
        rw [bihomComponent_of_isBihomogeneous
          ((bihomComponent_isBihomogeneous i₁ j₁ A).mul (bihomComponent_isBihomogeneous i₂ j₂ B))]
        split_ifs with heq
        · rcases heq with ⟨hi_eq, hj_eq⟩
          by_cases h1 : a₁ < i₁
          · exact P_id.mul_mem_right _ (hAmax i₁ j₁ (Or.inl h1))
          · by_cases h2 : b₁ < i₂
            · exact P_id.mul_mem_left _ (hBmax i₂ j₂ (Or.inl h2))
            · have hi₁ : i₁ = a₁ := by omega
              have hi₂ : i₂ = b₁ := by omega
              by_cases h3 : a₂ < j₁
              · exact P_id.mul_mem_right _ (hAmax i₁ j₁ (Or.inr ⟨hi₁, h3⟩))
              · have h4 : b₂ < j₂ := by
                  have hj_ne : j₁ ≠ a₂ ∨ j₂ ≠ b₂ := by
                    by_contra h; push Not at h
                    exact hne (by simp [hi₁, hi₂, h.1, h.2])
                  omega
                exact P_id.mul_mem_left _ (hBmax i₂ j₂ (Or.inr ⟨hi₂, h4⟩))
        · exact P_id.zero_mem
      have hrest : (∑ i₁ ∈ Finset.range (A.totalDegree + 1), ∑ j₁ ∈ Finset.range (A.totalDegree + 1),
          ∑ i₂ ∈ Finset.range (B.totalDegree + 1), ∑ j₂ ∈ Finset.range (B.totalDegree + 1),
            bihomComponent (a₁ + b₁) (a₂ + b₂) (bihomComponent i₁ j₁ A * bihomComponent i₂ j₂ B)) -
          bihomComponent a₁ a₂ A * bihomComponent b₁ b₂ B ∈ P_id := by
        have hsing : bihomComponent a₁ a₂ A * bihomComponent b₁ b₂ B =
            ∑ i₁ ∈ Finset.range (A.totalDegree + 1), ∑ j₁ ∈ Finset.range (A.totalDegree + 1),
            ∑ i₂ ∈ Finset.range (B.totalDegree + 1), ∑ j₂ ∈ Finset.range (B.totalDegree + 1),
              if (i₁, j₁, i₂, j₂) = (a₁, a₂, b₁, b₂) then
                bihomComponent (a₁ + b₁) (a₂ + b₂) (bihomComponent i₁ j₁ A * bihomComponent i₂ j₂ B)
              else 0 := by
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single b₁]
              · rw [Finset.sum_eq_single b₂]
                · simp only [↓reduceIte]
                  rw [bihomComponent_of_isBihomogeneous
                    ((bihomComponent_isBihomogeneous a₁ a₂ A).mul (bihomComponent_isBihomogeneous b₁ b₂ B))]
                  simp
                · intro j₂ _ hj₂; simp [hj₂]
                · intro h; exact absurd (Finset.mem_range.mpr hB_ge.2) h
              · intro i₂ _ hi₂; apply Finset.sum_eq_zero; intro j₂ _; simp [hi₂]
              · intro h; exact absurd (Finset.mem_range.mpr hB_ge.1) h
            · intro j₁ _ hj₁; apply Finset.sum_eq_zero; intro i₂ _
              apply Finset.sum_eq_zero; intro j₂ _; simp [hj₁]
            · intro h; exact absurd (Finset.mem_range.mpr hA_ge.2) h
          · intro i₁ _ hi₁; apply Finset.sum_eq_zero; intro j₁ _
            apply Finset.sum_eq_zero; intro i₂ _
            apply Finset.sum_eq_zero; intro j₂ _; simp [hi₁]
          · intro h; exact absurd (Finset.mem_range.mpr hA_ge.1) h
        rw [hsing]
        simp only [← Finset.sum_sub_distrib]
        refine Submodule.sum_mem P_id fun i₁ _ => Submodule.sum_mem P_id fun j₁ _ =>
          Submodule.sum_mem P_id fun i₂ _ => Submodule.sum_mem P_id fun j₂ _ => ?_
        split_ifs with heq
        · rw [sub_self]; exact P_id.zero_mem
        · rw [sub_zero]; exact hterm_other i₁ j₁ i₂ j₂ heq
      have hsub := P_id.sub_mem hcomp_AB hrest
      simpa using hsub
    let F' : BihomRing N M_gen := F * bihomComponent a₁ a₂ A
    have hF'_bihom : IsBihomogeneous F' (d₁ + a₁) (d₂ + a₂) :=
      hF.mul (bihomComponent_isBihomogeneous a₁ a₂ A)
    have hF'_J : F' ∈ J := J.mul_mem_right _ hFJ
    have hF'_notI : F' ∉ I := by
      intro hmem
      apply hAa
      rw [mem_colon_span_singleton, mul_comm]
      exact hmem
    have hP_le : P_id ≤ I.colon (Ideal.span {F'}) := by
      intro H hH
      rw [mem_colon_span_singleton] at hH ⊢
      have : H * F' = bihomComponent a₁ a₂ A * (H * F) := by dsimp only [F']; ring
      rw [this]
      exact I.mul_mem_left _ hH
    have hF'_mem_S : I.colon (Ideal.span {F'}) ∈ S :=
      ⟨d₁ + a₁, d₂ + a₂, F', hF'_bihom, hF'_J, hF'_notI, rfl⟩
    have hP_eq : I.colon (Ideal.span {F'}) = P_id := by
      rcases eq_or_lt_of_le hP_le with heq | hlt
      · exact heq.symm
      · exact absurd hlt (hPmax _ hF'_mem_S)
    have hBb_mem : bihomComponent b₁ b₂ B ∈ I.colon (Ideal.span {F'}) := by
      rw [mem_colon_span_singleton]
      rw [mem_colon_span_singleton] at hprod_mem
      have : bihomComponent b₁ b₂ B * F' = (bihomComponent a₁ a₂ A * bihomComponent b₁ b₂ B) * F := by
        dsimp only [F']; ring
      rw [this]
      exact hprod_mem
    rw [hP_eq] at hBb_mem
    exact hBb hBb_mem

/-- Multiplication by a bihomogeneous `F` of bidegree `(d₁, d₂)` induces an injective `GradedSHom`
from `bihomSliceModule (I.colon ⟨F⟩) _ k_seg (p - d₁) (q - d₂)` to `bihomSliceModule I _ k_seg p q`. -/
def bihomColonMulF (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (k_seg d₁ d₂ : ℕ) (F : BihomRing N M_gen) (hF : IsBihomogeneous F d₁ d₂)
    (hP : IsBihomogeneousIdeal (I.colon (Ideal.span {F}))) (p q : ℤ) :
    GradedSHom
      (bihomSliceModule (I.colon (Ideal.span {F})) hP k_seg (p - (d₁ : ℤ)) (q - (d₂ : ℤ)))
      (bihomSliceModule I hI k_seg p q) where
  toLinearMap := {
    toFun := fun x =>
      let G := Classical.choose (Ideal.Quotient.mk_surjective x.1)
      ⟨Ideal.Quotient.mk I (F * G), fun i j hne => by
        have hG : Ideal.Quotient.mk (I.colon (Ideal.span {F})) G = x.1 :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective x.1)
        by_cases hlt : i < d₁ ∨ j < d₂
        · rw [bihomQuotProj_mk, bihomComponent_mul_of_isBihomogeneous hF G i j] at hne
          have hnot : ¬ (d₁ ≤ i ∧ d₂ ≤ j) := by omega
          simp only [hnot, ↓reduceIte, map_zero] at hne
          exact absurd rfl hne
        · push Not at hlt
          rw [bihomQuotProj_mk, bihomComponent_mul_of_isBihomogeneous hF G i j] at hne
          simp only [hlt.1, hlt.2, and_self, ↓reduceIte] at hne
          have hneP : bihomQuotProj (I.colon (Ideal.span {F})) hP (i - d₁) (j - d₂) x.1 ≠ 0 := by
            intro h0
            rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem, mem_colon_span_singleton] at h0
            rw [mul_comm] at h0
            exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr h0)
          rcases x.2 (i - d₁) (j - d₂) hneP with ⟨n, hn1, hn2⟩
          refine ⟨n, ?_, ?_⟩
          · have : ((i - d₁ : ℕ) : ℤ) = (i : ℤ) - (d₁ : ℤ) := Int.ofNat_sub hlt.1
            omega
          · have : ((j - d₂ : ℕ) : ℤ) = (j : ℤ) - (d₂ : ℤ) := Int.ofNat_sub hlt.2
            omega⟩
    map_add' := fun x y => by
      apply Subtype.ext
      change Ideal.Quotient.mk I (F * _) = Ideal.Quotient.mk I (F * _) + Ideal.Quotient.mk I (F * _)
      rw [← map_add, ← mul_add, Ideal.Quotient.eq]
      have h1 := Classical.choose_spec (Ideal.Quotient.mk_surjective (x + y).1)
      have h2 := Classical.choose_spec (Ideal.Quotient.mk_surjective x.1)
      have h3 := Classical.choose_spec (Ideal.Quotient.mk_surjective y.1)
      have hdiff : Classical.choose (Ideal.Quotient.mk_surjective (x + y).1) -
          (Classical.choose (Ideal.Quotient.mk_surjective x.1) +
           Classical.choose (Ideal.Quotient.mk_surjective y.1)) ∈ I.colon (Ideal.span {F}) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, h1, h2, h3]
        exact sub_self _
      rw [mem_colon_span_singleton] at hdiff
      have heq : F * Classical.choose (Ideal.Quotient.mk_surjective (x + y).1) -
          F * (Classical.choose (Ideal.Quotient.mk_surjective x.1) +
               Classical.choose (Ideal.Quotient.mk_surjective y.1)) =
          (Classical.choose (Ideal.Quotient.mk_surjective (x + y).1) -
            (Classical.choose (Ideal.Quotient.mk_surjective x.1) +
             Classical.choose (Ideal.Quotient.mk_surjective y.1))) * F := by ring
      rw [heq]; exact hdiff
    map_smul' := fun S_el x => by
      apply Subtype.ext
      change Ideal.Quotient.mk I (F * _) =
        Ideal.Quotient.mk I (weightedSegreEmb N M_gen k_seg S_el) * Ideal.Quotient.mk I (F * _)
      rw [← map_mul, Ideal.Quotient.eq]
      have h1 := Classical.choose_spec (Ideal.Quotient.mk_surjective (S_el • x).1)
      have h2 := Classical.choose_spec (Ideal.Quotient.mk_surjective x.1)
      have hdiff : Classical.choose (Ideal.Quotient.mk_surjective (S_el • x).1) -
          weightedSegreEmb N M_gen k_seg S_el *
            Classical.choose (Ideal.Quotient.mk_surjective x.1) ∈ I.colon (Ideal.span {F}) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h1, h2]
        exact sub_self _
      rw [mem_colon_span_singleton] at hdiff
      have heq : F * Classical.choose (Ideal.Quotient.mk_surjective (S_el • x).1) -
          weightedSegreEmb N M_gen k_seg S_el *
            (F * Classical.choose (Ideal.Quotient.mk_surjective x.1)) =
          (Classical.choose (Ideal.Quotient.mk_surjective (S_el • x).1) -
            weightedSegreEmb N M_gen k_seg S_el *
              Classical.choose (Ideal.Quotient.mk_surjective x.1)) * F := by ring
      rw [heq]; exact hdiff }
  map_piece := fun n {x} hx => by
    change Ideal.Quotient.mk I (F * Classical.choose (Ideal.Quotient.mk_surjective x.1)) ∈
      bihomQuotPiece I hI (p + n * (k_seg : ℤ)) (q + n)
    let G := Classical.choose (Ideal.Quotient.mk_surjective x.1)
    have hG : Ideal.Quotient.mk (I.colon (Ideal.span {F})) G = x.1 :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective x.1)
    change Ideal.Quotient.mk I (F * G) ∈ bihomQuotPiece I hI (p + n * (k_seg : ℤ)) (q + n)
    by_cases hnn : 0 ≤ (p - (d₁ : ℤ)) + n * (k_seg : ℤ) ∧ 0 ≤ (q - (d₂ : ℤ)) + n
    · have hG_eq : Ideal.Quotient.mk (I.colon (Ideal.span {F})) G =
          Ideal.Quotient.mk (I.colon (Ideal.span {F}))
            (bihomComponent ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat
              ((q - (d₂ : ℤ)) + n).toNat G) := by
        rw [hG, ← hx.1 hnn, ← hG, bihomQuotProj_mk]
      have hdiff : G - bihomComponent ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat
            ((q - (d₂ : ℤ)) + n).toNat G ∈ I.colon (Ideal.span {F}) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hG_eq, sub_self]
      rw [mem_colon_span_singleton] at hdiff
      have hmk_eq : Ideal.Quotient.mk I (F * G) =
          Ideal.Quotient.mk I (F * bihomComponent ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat
            ((q - (d₂ : ℤ)) + n).toNat G) := by
        rw [Ideal.Quotient.eq]
        have : F * G - F * bihomComponent ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat
              ((q - (d₂ : ℤ)) + n).toNat G =
            (G - bihomComponent ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat
                ((q - (d₂ : ℤ)) + n).toNat G) * F := by ring
        rw [this]; exact hdiff
      rw [hmk_eq]
      have hprod := hF.mul (bihomComponent_isBihomogeneous
        ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat ((q - (d₂ : ℤ)) + n).toNat G)
      have h1 : ((d₁ + ((p - (d₁ : ℤ)) + n * (k_seg : ℤ)).toNat : ℕ) : ℤ) = p + n * (k_seg : ℤ) := by
        omega
      have h2 : ((d₂ + ((q - (d₂ : ℤ)) + n).toNat : ℕ) : ℤ) = q + n := by omega
      rw [← h1, ← h2]
      exact mk_mem_bihomQuotPiece hprod
    · have h0 : x.1 = 0 := hx.2 hnn
      rw [← hG, Ideal.Quotient.eq_zero_iff_mem, mem_colon_span_singleton] at h0
      rw [mul_comm] at h0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr h0]
      exact (bihomQuotPiece I hI _ _).zero_mem

lemma bihomColonMulF_injective (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (k_seg d₁ d₂ : ℕ) (F : BihomRing N M_gen) (hF : IsBihomogeneous F d₁ d₂)
    (hP : IsBihomogeneousIdeal (I.colon (Ideal.span {F}))) (p q : ℤ) :
    Function.Injective (bihomColonMulF I hI k_seg d₁ d₂ F hF hP p q) := by
  intro x y hxy
  apply Subtype.ext
  have hval := congrArg Subtype.val hxy
  change Ideal.Quotient.mk I (F * _) = Ideal.Quotient.mk I (F * _) at hval
  rw [Ideal.Quotient.eq] at hval
  have hgx := Classical.choose_spec (Ideal.Quotient.mk_surjective x.1)
  have hgy := Classical.choose_spec (Ideal.Quotient.mk_surjective y.1)
  rw [← hgx, ← hgy, Ideal.Quotient.eq, mem_colon_span_singleton]
  have heq : (Classical.choose (Ideal.Quotient.mk_surjective x.1) -
      Classical.choose (Ideal.Quotient.mk_surjective y.1)) * F =
      F * Classical.choose (Ideal.Quotient.mk_surjective x.1) -
      F * Classical.choose (Ideal.Quotient.mk_surjective y.1) := by ring
  rw [heq]; exact hval

lemma bihomColonMulF_exact (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (k_seg d₁ d₂ : ℕ) (F : BihomRing N M_gen) (hF : IsBihomogeneous F d₁ d₂)
    (hP : IsBihomogeneousIdeal (I.colon (Ideal.span {F}))) (p q : ℤ)
    (x : (bihomSliceModule I hI k_seg p q).carrier) :
    bihomQuotMap I hI k_seg d₁ d₂ F hF p q x = 0 ↔
      ∃ y, bihomColonMulF I hI k_seg d₁ d₂ F hF hP p q y = x := by
  rw [bihom_section_graded_exact I hI k_seg d₁ d₂ F hF p q x]
  constructor
  · rintro ⟨z, hz⟩
    rcases Ideal.Quotient.mk_surjective z.1 with ⟨G, hG⟩
    have hP_le : I ≤ I.colon (Ideal.span {F}) := fun H hH => by
      rw [mem_colon_span_singleton]; exact I.mul_mem_right F hH
    let y : (bihomSliceModule (I.colon (Ideal.span {F})) hP k_seg (p - (d₁ : ℤ)) (q - (d₂ : ℤ))).carrier :=
      ⟨Ideal.Quotient.mk (I.colon (Ideal.span {F})) G, fun i j hne => by
        have hneI : bihomQuotProj I hI i j z.1 ≠ 0 := by
          intro h0
          rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
          exact hne (by rw [bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hP_le h0)
        exact z.2 i j hneI⟩
    refine ⟨y, Subtype.ext ?_⟩
    rw [← hz]
    change Ideal.Quotient.mk I (F * _) = Ideal.Quotient.mk I F * z.1
    rw [← hG, ← map_mul, Ideal.Quotient.eq]
    have hgy := Classical.choose_spec (Ideal.Quotient.mk_surjective y.1)
    have hdiff : Classical.choose (Ideal.Quotient.mk_surjective y.1) - G ∈ I.colon (Ideal.span {F}) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hgy]; exact sub_self _
    rw [mem_colon_span_singleton] at hdiff
    have heq : F * Classical.choose (Ideal.Quotient.mk_surjective y.1) - F * G =
        (Classical.choose (Ideal.Quotient.mk_surjective y.1) - G) * F := by ring
    rw [heq]; exact hdiff
  · rintro ⟨y, hy⟩
    let G := Classical.choose (Ideal.Quotient.mk_surjective y.1)
    have hG : Ideal.Quotient.mk (I.colon (Ideal.span {F})) G = y.1 :=
      Classical.choose_spec (Ideal.Quotient.mk_surjective y.1)
    let G_slice : BihomRing N M_gen :=
      ∑ i ∈ Finset.range (G.totalDegree + 1), ∑ j ∈ Finset.range (G.totalDegree + 1),
        if ∃ n : ℤ, (i : ℤ) = (p - (d₁ : ℤ)) + n * (k_seg : ℤ) ∧ (j : ℤ) = (q - (d₂ : ℤ)) + n
        then bihomComponent i j G else 0
    have hG_slice_mem : ∀ i j : ℕ, bihomQuotProj I hI i j (Ideal.Quotient.mk I G_slice) ≠ 0 →
        ∃ n : ℤ, (i : ℤ) = (p - (d₁ : ℤ)) + n * (k_seg : ℤ) ∧ (j : ℤ) = (q - (d₂ : ℤ)) + n := by
      intro i j hne
      rw [bihomQuotProj_mk] at hne
      dsimp only [G_slice] at hne
      rw [bihomComponent_sum] at hne
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        intro h0; exact hne (by rw [h0, map_zero]))
      rw [bihomComponent_sum] at ha
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      split_ifs at hb with hcond
      · rw [bihomComponent_bihomComponent] at hb
        split_ifs at hb with heq
        · rcases heq with ⟨rfl, rfl⟩; exact hcond
        · exact absurd rfl hb
      · rw [bihomComponent_zero] at hb; exact absurd rfl hb
    have hG_diff : G - G_slice ∈ I.colon (Ideal.span {F}) := by
      have hdecomp : G - G_slice =
          ∑ i ∈ Finset.range (G.totalDegree + 1), ∑ j ∈ Finset.range (G.totalDegree + 1),
            (bihomComponent i j G -
              if ∃ n : ℤ, (i : ℤ) = (p - (d₁ : ℤ)) + n * (k_seg : ℤ) ∧ (j : ℤ) = (q - (d₂ : ℤ)) + n
              then bihomComponent i j G else 0) := by
        conv_lhs => rw [← sum_bihomComponent G]
        dsimp only [G_slice]
        simp only [← Finset.sum_sub_distrib]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hcond
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [sub_zero]
        by_contra hnot
        have hne : bihomQuotProj (I.colon (Ideal.span {F})) hP i j y.1 ≠ 0 := by
          rw [← hG, bihomQuotProj_mk, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hnot
        exact hcond (y.2 i j hne)
    rw [mem_colon_span_singleton] at hG_diff
    refine ⟨⟨Ideal.Quotient.mk I G_slice, hG_slice_mem⟩, Subtype.ext ?_⟩
    rw [← hy]
    change Ideal.Quotient.mk I F * Ideal.Quotient.mk I G_slice = Ideal.Quotient.mk I (F * G)
    rw [← map_mul, Ideal.Quotient.eq]
    have heq : F * G_slice - F * G = -((G - G_slice) * F) := by ring
    rw [heq]
    exact I.neg_mem hG_diff

/-- From a short exact sequence `0 → M' → M → M'' → 0` of graded `S`-modules, if `CechH q M'` and
`CechH q M''` are subsingleton, then `CechH q M` is subsingleton. -/
lemma cechH_mid_subsingleton_of_ses {K : Type*} [Field K] {N' : ℕ}
    {M' M M'' : GradedSModule K N'}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) (hM' : Subsingleton (CechH q M')) (hM'' : Subsingleton (CechH q M'')) :
    Subsingleton (CechH q M) := by
  refine ⟨fun x y => ?_⟩
  have hxy : x - y ∈ LinearMap.ker (cechHMap g q) := Subsingleton.elim _ 0
  rw [← cechH_exact_at_mid f g hf hg hexact q] at hxy
  rcases hxy with ⟨z, hz⟩
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- **Bihomogeneous Prime Filtration Reduction for Shift-Arbitrary Vanishing:**
If for every prime `P ≥ I` with `bihomSatIdeal k_seg P = P` and every shift `(p', q')`,
`CechH r (bihomSliceModule P _ k_seg (p' + n * α) (q' + n * β))` vanishes for `n ≫ 0` and `r ≥ 1`,
then the same holds for `I` itself! -/
theorem cechH_vanishing_of_prime_vanishing {k_seg : ℕ} (_hk_seg : 1 ≤ k_seg)
    (α β : ℤ)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (hprime : ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
      I ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
      ∀ (p' q' : ℤ), ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
        Subsingleton (CechH r (bihomSliceModule P hP k_seg (p' + n * α) (q' + n * β)))) :
    ∀ (p q : ℤ), ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      Subsingleton (CechH r (bihomSliceModule I hI k_seg (p + n * α) (q + n * β))) := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro p q
    by_cases htop : I = ⊤
    · refine ⟨0, fun n _ r _ => ?_⟩
      have hsat_top : bihomSatIdeal k_seg I = ⊤ := by
        rw [htop, eq_top_iff]; exact le_bihomSatIdeal k_seg ⊤
      exact cechH_bihomSliceModule_subsingleton_of_sat_top k_seg I hI hsat_top _ _ r
    · have hI_lt : I < ⊤ := lt_top_iff_ne_top.mpr htop
      rcases exists_bihom_colon_prime I ⊤ hI (fun _ _ _ _ => trivial) hI_lt with
        ⟨d₁, d₂, F, hF, _, hFI, hP_prime, hP_bihom⟩
      let P := I.colon (Ideal.span {F})
      let I₁ := I ⊔ Ideal.span {F}
      have hI₁_bihom : IsBihomogeneousIdeal I₁ := isBihomogeneousIdeal_sup_span_singleton I hI hF
      have hI_lt_I₁ : I < I₁ := lt_of_le_of_ne le_sup_left (fun heq => hFI (by
        rw [heq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))
      have hP_ge_I : I ≤ P := fun H hH => by
        rw [mem_colon_span_singleton]; exact I.mul_mem_right F hH
      have hvan_I₁ : ∃ n₁ : ℤ, ∀ n ≥ n₁, ∀ r : ℕ, 1 ≤ r →
          Subsingleton (CechH r (bihomSliceModule I₁ hI₁_bihom k_seg (p + n * α) (q + n * β))) :=
        ih I₁ hI_lt_I₁ hI₁_bihom
          (fun Q hQ hI₁Q hQp hQsat => hprime Q hQ (le_trans le_sup_left hI₁Q) hQp hQsat) p q
      have hvan_P : ∃ n₂ : ℤ, ∀ n ≥ n₂, ∀ r : ℕ, 1 ≤ r →
          Subsingleton (CechH r (bihomSliceModule P hP_bihom k_seg
            ((p - (d₁ : ℤ)) + n * α) ((q - (d₂ : ℤ)) + n * β))) := by
        rcases bihomSatIdeal_eq_self_or_top_of_isPrime k_seg P hP_prime with hsat | hsat_top
        · exact hprime P hP_bihom hP_ge_I hP_prime hsat (p - (d₁ : ℤ)) (q - (d₂ : ℤ))
        · exact ⟨0, fun n _ r _ =>
            cechH_bihomSliceModule_subsingleton_of_sat_top k_seg P hP_bihom hsat_top _ _ r⟩
      rcases hvan_I₁ with ⟨n₁, hn₁⟩
      rcases hvan_P with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, fun n hn r hr => ?_⟩
      have h1 : Subsingleton (CechH r (bihomSliceModule I₁ hI₁_bihom k_seg (p + n * α) (q + n * β))) :=
        hn₁ n (le_trans (le_max_left _ _) hn) r hr
      have h2 : Subsingleton (CechH r (bihomSliceModule P hP_bihom k_seg
          ((p + n * α) - (d₁ : ℤ)) ((q + n * β) - (d₂ : ℤ)))) := by
        have hp_eq : (p + n * α) - (d₁ : ℤ) = (p - (d₁ : ℤ)) + n * α := by ring
        have hq_eq : (q + n * β) - (d₂ : ℤ) = (q - (d₂ : ℤ)) + n * β := by ring
        rw [hp_eq, hq_eq]
        exact hn₂ n (le_trans (le_max_right _ _) hn) r hr
      exact cechH_mid_subsingleton_of_ses
        (bihomColonMulF I hI k_seg d₁ d₂ F hF hP_bihom (p + n * α) (q + n * β))
        (bihomQuotMap I hI k_seg d₁ d₂ F hF (p + n * α) (q + n * β))
        (bihomColonMulF_injective I hI k_seg d₁ d₂ F hF hP_bihom (p + n * α) (q + n * β))
        (bihomQuotMap_surjective I hI k_seg d₁ d₂ F hF (p + n * α) (q + n * β))
        (bihomColonMulF_exact I hI k_seg d₁ d₂ F hF hP_bihom (p + n * α) (q + n * β))
        r h2 h1

/-- Helper: additivity of `eulerChar (projSubschemeComplex ·)` on any `BoundedComplexSES` of
Čech complexes of finite graded modules. -/
lemma eulerChar_projSubschemeComplex_add_of_ses {N' : ℕ}
    (M' M M'' : GradedSModule ℂ N')
    [Module.Finite (PolyRing ℂ N') M'.carrier]
    [Module.Finite (PolyRing ℂ N') M.carrier]
    [Module.Finite (PolyRing ℂ N') M''.carrier]
    (ses : BoundedComplexSES (cechBoundedComplex M') (cechBoundedComplex M) (cechBoundedComplex M'')) :
    eulerChar (projSubschemeComplex M) =
      eulerChar (projSubschemeComplex M') + eulerChar (projSubschemeComplex M'') := by
  have : ∀ i : Fin (N' + 1), Module.Finite ℂ (bcCohom (cechBoundedComplex M') i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M' i).symm
  have : ∀ i : Fin (N' + 1), Module.Finite ℂ (bcCohom (cechBoundedComplex M) i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M i).symm
  have : ∀ i : Fin (N' + 1), Module.Finite ℂ (bcCohom (cechBoundedComplex M'') i) := fun i =>
    Module.Finite.equiv (cechBoundedComplex_cohom_equiv M'' i).symm
  rcases exists_fd_quasiIso_subcomplex_ses ses with
    ⟨UB, hUB_fin, hUB_closed, hUA_fin, hUC_fin, hUA_closed, hUC_closed, ⟨ses_fd⟩, hA_bij, hB_bij, hC_bij⟩
  have hadd := eulerChar_ses_add ses_fd
  let A := subcomplexToFD (cechBoundedComplex M') (fun t => Submodule.comap (ses.f t) (UB t)) hUA_closed
  let B := subcomplexToFD (cechBoundedComplex M) UB hUB_closed
  let C := subcomplexToFD (cechBoundedComplex M'') (fun t => Submodule.map (ses.g t) (UB t)) hUC_closed
  have hA : eulerChar A = eulerChar (projSubschemeComplex M') := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (LinearEquiv.ofBijective _ (hA_bij i)).trans (cechBoundedComplex_cohom_equiv M' i)
    rw [e.finrank_eq, (projSubschemeComplex_cohom_equiv M' i).finrank_eq]
  have hB : eulerChar B = eulerChar (projSubschemeComplex M) := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (LinearEquiv.ofBijective _ (hB_bij i)).trans (cechBoundedComplex_cohom_equiv M i)
    rw [e.finrank_eq, (projSubschemeComplex_cohom_equiv M i).finrank_eq]
  have hC : eulerChar C = eulerChar (projSubschemeComplex M'') := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (LinearEquiv.ofBijective _ (hC_bij i)).trans (cechBoundedComplex_cohom_equiv M'' i)
    rw [e.finrank_eq, (projSubschemeComplex_cohom_equiv M'' i).finrank_eq]
  rw [← hA, ← hB, ← hC]
  exact hadd

/-- A prime filtration factor above `I`: a saturated bihomogeneous prime ideal `P ≥ I` with
bidegree shift `(d₁, d₂)`. -/
structure BihomPrimeFactor (k_seg : ℕ) (I : Ideal (BihomRing N M_gen)) where
  P : Ideal (BihomRing N M_gen)
  hP : IsBihomogeneousIdeal P
  hPrime : P.IsPrime
  hLe : I ≤ P
  hSat : bihomSatIdeal k_seg P = P
  d₁ : ℕ
  d₂ : ℕ

/-- **Bihomogeneous Prime Filtration Euler Characteristic Decomposition:**
Every bihomogeneous ideal `I` has a finite list `L` of `BihomPrimeFactor k_seg I` such that:
1. `bihomEulerChar hk_seg I hI a b = ∑_t bihomEulerChar hk_seg t.P t.hP (a - t.d₁) (b - t.d₂)`
   for ALL `a, b : ℤ`, and
2. every point `x : BihomPoint I` vanishes on some `t.P` in the list! -/
theorem bihom_prime_filtration_euler_and_points {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I) :
    ∃ L : List (BihomPrimeFactor k_seg I),
      (∀ a b : ℤ, bihomEulerChar hk_seg I hI a b =
        (L.map fun t => bihomEulerChar hk_seg t.P t.hP (a - (t.d₁ : ℤ)) (b - (t.d₂ : ℤ))).sum) ∧
      (∀ x : BihomPoint I, ∃ t ∈ L, ∀ G ∈ t.P, MvPolynomial.eval (Sum.elim x.1.1 x.1.2) G = 0) := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases htop : I = ⊤
    · refine ⟨[], fun a b => ?_, fun x => ?_⟩
      · simp [bihomEulerChar_eq_zero_of_eq_top hk_seg I hI htop a b]
      · exfalso
        have h1 : (1 : BihomRing N M_gen) ∈ I := by rw [htop]; trivial
        have h0 := x.2.2.2 1 h1
        simp at h0
    · have hI_lt : I < ⊤ := lt_top_iff_ne_top.mpr htop
      rcases exists_bihom_colon_prime I ⊤ hI (fun _ _ _ _ => trivial) hI_lt with
        ⟨d₁, d₂, F, hF, _, hFI, hP_prime, hP_bihom⟩
      let P := I.colon (Ideal.span {F})
      let I₁ := I ⊔ Ideal.span {F}
      have hI₁_bihom : IsBihomogeneousIdeal I₁ := isBihomogeneousIdeal_sup_span_singleton I hI hF
      have hI_lt_I₁ : I < I₁ := lt_of_le_of_ne le_sup_left (fun heq => hFI (by
        rw [heq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))
      have hP_ge_I : I ≤ P := fun H hH => by
        rw [mem_colon_span_singleton]; exact I.mul_mem_right F hH
      rcases ih I₁ hI_lt_I₁ hI₁_bihom with ⟨L₁, hL₁_euler, hL₁_pts⟩
      let liftFactor : BihomPrimeFactor k_seg I₁ → BihomPrimeFactor k_seg I := fun t =>
        ⟨t.P, t.hP, t.hPrime, le_trans le_sup_left t.hLe, t.hSat, t.d₁, t.d₂⟩
      let L₁' : List (BihomPrimeFactor k_seg I) := L₁.map liftFactor
      have hsum_L₁' : ∀ a b : ℤ,
          (L₁'.map fun t => bihomEulerChar hk_seg t.P t.hP (a - (t.d₁ : ℤ)) (b - (t.d₂ : ℤ))).sum =
          bihomEulerChar hk_seg I₁ hI₁_bihom a b := by
        intro a b
        rw [hL₁_euler a b]
        dsimp only [L₁']
        rw [List.map_map]
        rfl
      have heuler_step : ∀ a b : ℤ,
          bihomEulerChar hk_seg I hI a b =
            bihomEulerChar hk_seg P hP_bihom (a - (d₁ : ℤ)) (b - (d₂ : ℤ)) +
            bihomEulerChar hk_seg I₁ hI₁_bihom a b := by
        intro a b
        let M_P := bihomSliceModule P hP_bihom k_seg (a - (d₁ : ℤ)) (b - (d₂ : ℤ))
        let M_I := bihomSliceModule I hI k_seg a b
        let M_I₁ := bihomSliceModule I₁ hI₁_bihom k_seg a b
        have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_P.carrier :=
          bihomSliceModule_finite hk_seg P hP_bihom _ _
        have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_I.carrier :=
          bihomSliceModule_finite hk_seg I hI _ _
        have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_I₁.carrier :=
          bihomSliceModule_finite hk_seg I₁ hI₁_bihom _ _
        let ses := cechBoundedComplexSES
          (bihomColonMulF I hI k_seg d₁ d₂ F hF hP_bihom a b)
          (bihomQuotMap I hI k_seg d₁ d₂ F hF a b)
          (bihomColonMulF_injective I hI k_seg d₁ d₂ F hF hP_bihom a b)
          (bihomQuotMap_surjective I hI k_seg d₁ d₂ F hF a b)
          (bihomColonMulF_exact I hI k_seg d₁ d₂ F hF hP_bihom a b)
        exact eulerChar_projSubschemeComplex_add_of_ses M_P M_I M_I₁ ses
      rcases bihomSatIdeal_eq_self_or_top_of_isPrime k_seg P hP_prime with hPsat | hPsat_top
      · refine ⟨⟨P, hP_bihom, hP_prime, hP_ge_I, hPsat, d₁, d₂⟩ :: L₁', fun a b => ?_, fun x => ?_⟩
        · simp only [List.map_cons, List.sum_cons, hsum_L₁' a b, heuler_step a b]
        · by_cases hFx : MvPolynomial.eval (Sum.elim x.1.1 x.1.2) F = 0
          · let x₁ : BihomPoint I₁ := ⟨x.1, x.2.1, x.2.2.1, fun G hG => by
              rcases Submodule.mem_sup.mp hG with ⟨G₁, hG₁, G₂, hG₂, rfl⟩
              rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
              rw [map_add, map_mul, x.2.2.2 G₁ hG₁, hFx, zero_mul, add_zero]⟩
            rcases hL₁_pts x₁ with ⟨t, ht, htx⟩
            exact ⟨liftFactor t, List.mem_cons_of_mem _ (List.mem_map_of_mem ht), htx⟩
          · refine ⟨⟨P, hP_bihom, hP_prime, hP_ge_I, hPsat, d₁, d₂⟩, List.mem_cons_self, fun G hG => ?_⟩
            rw [mem_colon_span_singleton] at hG
            have h0 := x.2.2.2 (G * F) hG
            rw [map_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_right hFx
      · refine ⟨L₁', fun a b => ?_, fun x => ?_⟩
        · rw [hsum_L₁' a b, heuler_step a b]
          have hP0 : bihomEulerChar hk_seg P hP_bihom (a - (d₁ : ℤ)) (b - (d₂ : ℤ)) = 0 := by
            rw [← bihomEulerChar_bihomSatIdeal_eq hk_seg P hP_bihom,
              bihomEulerChar_eq_zero_of_eq_top hk_seg _ _ hPsat_top]
          omega
        · have hFx : MvPolynomial.eval (Sum.elim x.1.1 x.1.2) F = 0 := by
            by_contra hFne
            have hP_van : ∀ G ∈ P, MvPolynomial.eval (Sum.elim x.1.1 x.1.2) G = 0 := fun G hG => by
              rw [mem_colon_span_singleton] at hG
              have h0 := x.2.2.2 (G * F) hG
              rw [map_mul] at h0
              exact (mul_eq_zero.mp h0).resolve_right hFne
            have h1 : (1 : BihomRing N M_gen) ∈ bihomSatIdeal k_seg P := by rw [hPsat_top]; trivial
            rcases h1 with ⟨r, hr⟩
            rcases bihomPoint_exists_segre_ne_zero k_seg x with ⟨ν, hν⟩
            have hmem := hr ν
            rw [mul_one] at hmem
            have h0 := hP_van _ hmem
            rw [map_pow] at h0
            exact pow_ne_zero r hν h0
          let x₁ : BihomPoint I₁ := ⟨x.1, x.2.1, x.2.2.1, fun G hG => by
            rcases Submodule.mem_sup.mp hG with ⟨G₁, hG₁, G₂, hG₂, rfl⟩
            rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
            rw [map_add, map_mul, x.2.2.2 G₁ hG₁, hFx, zero_mul, add_zero]⟩
          rcases hL₁_pts x₁ with ⟨t, ht, htx⟩
          exact ⟨liftFactor t, List.mem_map_of_mem ht, htx⟩

/-- Helper: `projDim (comap J) ≤ projDim (comap I)` whenever `I ≤ J` and `comap J ≠ ⊤`. -/
lemma projDim_comap_le_of_le {k_seg : ℕ}
    {I J : Ideal (BihomRing N M_gen)}
    (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J)
    (hIJ : I ≤ J)
    (hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J ≠ ⊤) :
    projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) ≤
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I) := by
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I
  let J_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J
  have hIJ_proj : I_proj ≤ J_proj := Ideal.comap_mono hIJ
  have hI_proper : I_proj ≠ ⊤ := fun htop => hJ_proper (eq_top_iff.mpr (htop ▸ hIJ_proj))
  have hI_le : I_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I hI k_seg) hI_proper
  have hJ_le : J_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb J hJ k_seg) hJ_proper
  have hht_le : (irrelQuotIdeal J_proj).height ≤ (irrelQuotIdeal I_proj).height :=
    height_irrelQuotIdeal_le_of_prime_le hI_le hJ_le (fun _ _ hQ => le_trans hIJ_proj hQ)
  have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) =
      ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have : (irrelQuotIdeal I_proj).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
  have hI_fin : (irrelQuotIdeal I_proj).height ≠ ⊤ := by
    have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj) ≤
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
    have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I_proj)).trans hR_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
  have hJ_fin : (irrelQuotIdeal J_proj).height ≠ ⊤ := ne_top_of_le_ne_top hI_fin hht_le
  have htoNat : (irrelQuotIdeal J_proj).height.toNat ≤ (irrelQuotIdeal I_proj).height.toNat := by
    rw [← ENat.natCast_toNat hJ_fin, ← ENat.natCast_toNat hI_fin] at hht_le
    exact_mod_cast hht_le
  change (irrelQuotIdeal J_proj).height.toNat - 1 ≤ (irrelQuotIdeal I_proj).height.toNat - 1
  omega

/-- **Snapper–Kleiman Nonnegativity Reduces to Prime Ideals (`snapperKleimanForm_nonneg_of_primes`):**
If `I` is a bihomogeneous ideal with `projDim (comap I) = d`, and every prime `P ≥ I` with
`bihomSatIdeal k_seg P = P` and `projDim (comap P) = d` satisfies `0 ≤ I_P(v)` for a tuple
`v : Fin d → Div2`, then `0 ≤ I_I(v)`. -/
theorem snapperKleimanForm_nonneg_of_primes {k_seg d : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I) = d)
    (Q_I : MvPolynomial (Fin 2) ℚ)
    (hQI : ∀ a b : ℤ, (bihomEulerChar hk_seg I hI a (-b) : ℚ) =
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I)
    (v : Fin d → Div2)
    (hprimes : ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
      I ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) = d →
      ∀ Q_P : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg P hP a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_P) →
        0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q_P) v) :
    0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q_I) v := by
  rcases bihom_prime_filtration_euler_and_points hk_seg I hI with ⟨L, hL_euler, _⟩
  have hex_Qt : ∀ t : BihomPrimeFactor k_seg I,
      ∃ Q_t : MvPolynomial (Fin 2) ℚ,
        Q_t.totalDegree ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P) ∧
        ∀ a b : ℤ, (bihomEulerChar hk_seg t.P t.hP a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_t := fun t =>
    exists_bivariate_poly_of_diff_vanish
      (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P))
      (fun a b => bihomEulerChar hk_seg t.P t.hP a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg t.P t.hP i j hij a b)
  choose Qt hQt_deg hQt_eval using hex_Qt
  let shiftQ (Q : MvPolynomial (Fin 2) ℚ) (d₁ d₂ : ℕ) : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (d₁ : ℚ),
      MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d₂ : ℚ)] Q
  have hshiftQ_eval : ∀ Q d₁ d₂ (a b : ℤ),
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (shiftQ Q d₁ d₂) =
        MvPolynomial.eval ![(a : ℚ) - (d₁ : ℚ), (b : ℚ) + (d₂ : ℚ)] Q := by
    intro Q d₁ d₂ a b
    have hcomp : (MvPolynomial.eval ![(a : ℚ), (b : ℚ)]).comp
        (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (d₁ : ℚ),
          MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d₂ : ℚ)]).toRingHom =
        MvPolynomial.eval ![(a : ℚ) - (d₁ : ℚ), (b : ℚ) + (d₂ : ℚ)] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun hcomp Q
  have hQI_eq : Q_I = (L.map fun t => shiftQ (Qt t) t.d₁ t.d₂).sum := by
    apply sub_eq_zero.mp
    apply mvPoly2_eq_zero_of_eval_int
    intro a b
    rw [map_sub, ← hQI a b, hL_euler a (-b)]
    have hmap : ∀ (xs : List (BihomPrimeFactor k_seg I)),
        ((xs.map fun t => bihomEulerChar hk_seg t.P t.hP (a - (t.d₁ : ℤ)) (-b - (t.d₂ : ℤ))).sum : ℚ) =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)]
          ((xs.map fun t => shiftQ (Qt t) t.d₁ t.d₂).sum) := by
      intro xs
      induction xs with
      | nil => simp
      | cons t ts ihts =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, map_add, ihts]
        congr 1
        rw [hshiftQ_eval]
        have h1 := hQt_eval t (a - (t.d₁ : ℤ)) (b + (t.d₂ : ℤ))
        have hneg : -(b + (t.d₂ : ℤ)) = -b - (t.d₂ : ℤ) := by ring
        rw [hneg] at h1
        rw [h1]
        refine congrArg (fun v => MvPolynomial.eval v (Qt t)) ?_
        ext idx; fin_cases idx <;> simp
    rw [hmap L, sub_self]
  have hshiftQ_coeffs : ∀ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d → ∀ d₁ d₂ : ℕ,
      snapperKleimanCoeffs d (shiftQ Q d₁ d₂) = snapperKleimanCoeffs d Q := by
    intro Q hQdeg d₁ d₂
    funext j
    simp only [snapperKleimanCoeffs]
    congr 1; congr 1
    have hcoeff_shift : ∀ (e : Fin 2 →₀ ℕ), (e.sum fun _ k => k) = d →
        (shiftQ Q d₁ d₂).coeff e = Q.coeff e := by
      intro e he
      dsimp only [shiftQ]
      conv_lhs => rw [Q.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ m ∈ Q.support,
          (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (d₁ : ℚ),
            MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (d₂ : ℚ)]
            (MvPolynomial.monomial m (Q.coeff m))).coeff e =
          if m = e then Q.coeff m else 0 := by
        intro m hm
        have hm_deg : (m.sum fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree hm).trans hQdeg
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have halg : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (Q.coeff m) = MvPolynomial.C (Q.coeff m) := rfl
        rw [halg, MvPolynomial.coeff_C_mul]
        rw [sub_eq_add_neg, add_pow, add_pow, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hsum_eq : ∑ x ∈ Finset.range (m 0 + 1),
            ((MvPolynomial.X (0 : Fin 2) ^ x * (-MvPolynomial.C (d₁ : ℚ)) ^ (m 0 - x) *
              (Nat.choose (m 0) x : MvPolynomial (Fin 2) ℚ)) *
              ∑ y ∈ Finset.range (m 1 + 1),
                MvPolynomial.X (1 : Fin 2) ^ y * MvPolynomial.C (d₂ : ℚ) ^ (m 1 - y) *
                (Nat.choose (m 1) y : MvPolynomial (Fin 2) ℚ)).coeff e =
            if m = e then 1 else 0 := by
          have hinner : ∀ x ∈ Finset.range (m 0 + 1),
              ((MvPolynomial.X (0 : Fin 2) ^ x * (-MvPolynomial.C (d₁ : ℚ)) ^ (m 0 - x) *
                (Nat.choose (m 0) x : MvPolynomial (Fin 2) ℚ)) *
                ∑ y ∈ Finset.range (m 1 + 1),
                  MvPolynomial.X (1 : Fin 2) ^ y * MvPolynomial.C (d₂ : ℚ) ^ (m 1 - y) *
                  (Nat.choose (m 1) y : MvPolynomial (Fin 2) ℚ)).coeff e =
              if x = m 0 ∧ m = e then 1 else 0 := by
            intro x hx
            rw [Finset.mul_sum, MvPolynomial.coeff_sum]
            have hterm2 : ∀ y ∈ Finset.range (m 1 + 1),
                ((MvPolynomial.X (0 : Fin 2) ^ x * (-MvPolynomial.C (d₁ : ℚ)) ^ (m 0 - x) *
                  (Nat.choose (m 0) x : MvPolynomial (Fin 2) ℚ)) *
                  (MvPolynomial.X (1 : Fin 2) ^ y * MvPolynomial.C (d₂ : ℚ) ^ (m 1 - y) *
                  (Nat.choose (m 1) y : MvPolynomial (Fin 2) ℚ))).coeff e =
                if x = m 0 ∧ y = m 1 ∧ m = e then 1 else 0 := by
              intro y hy
              have hxle : x ≤ m 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
              have hyle : y ≤ m 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
              have hmon :
                  (MvPolynomial.X (0 : Fin 2) ^ x * (-MvPolynomial.C (d₁ : ℚ)) ^ (m 0 - x) *
                    (Nat.choose (m 0) x : MvPolynomial (Fin 2) ℚ)) *
                  (MvPolynomial.X (1 : Fin 2) ^ y * MvPolynomial.C (d₂ : ℚ) ^ (m 1 - y) *
                    (Nat.choose (m 1) y : MvPolynomial (Fin 2) ℚ)) =
                  MvPolynomial.monomial (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y)
                    (((-(d₁ : ℚ)) ^ (m 0 - x) * (Nat.choose (m 0) x : ℚ)) *
                     ((d₂ : ℚ) ^ (m 1 - y) * (Nat.choose (m 1) y : ℚ))) := by
                rw [MvPolynomial.monomial_add_single, MvPolynomial.monomial_eq]
                simp [Finsupp.prod_single_index, map_mul, map_pow, map_neg, map_natCast]
                ring
              rw [hmon, MvPolynomial.coeff_monomial]
              have hdeg_e : e 0 + e 1 = d := by
                rw [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at he
                exact he
              have hdeg_m : m 0 + m 1 ≤ d := by
                rw [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hm_deg
                exact hm_deg
              by_cases h1 : Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y = e
              · have h0 : x = e 0 := by
                  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simp at this; exact this
                have h1' : y = e 1 := by
                  have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simp at this; exact this
                have hxm : x = m 0 := by omega
                have hym : y = m 1 := by omega
                have hme : m = e := by
                  ext idx; fin_cases idx <;> simp [← hxm, ← hym, h0, h1']
                simp only [hxm, hym, hme, ↓reduceIte, and_self, Nat.sub_self, pow_zero,
                  Nat.choose_self, Nat.cast_one, mul_one]
                have he_eq : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) = e := by
                  ext idx; fin_cases idx <;> simp
                simp [he_eq]
              · have hnot2 : ¬ (x = m 0 ∧ y = m 1 ∧ m = e) := by
                  rintro ⟨rfl, rfl, rfl⟩
                  apply h1
                  ext idx; fin_cases idx <;> simp
                simp [h1, hnot2]
            rw [Finset.sum_congr rfl hterm2]
            by_cases hcond : x = m 0 ∧ m = e
            · rcases hcond with ⟨rfl, rfl⟩
              rw [Finset.sum_eq_single (m 1)]
              · simp
              · intro y _ hy; simp [hy]
              · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
            · rw [Finset.sum_eq_zero]
              · simp [hcond]
              · intro y _; simp [show ¬ (x = m 0 ∧ y = m 1 ∧ m = e) by tauto]
          rw [Finset.sum_congr rfl hinner]
          by_cases hme : m = e
          · subst hme
            rw [Finset.sum_eq_single (m 0)]
            · simp
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
          · rw [Finset.sum_eq_zero]
            · simp [hme]
            · intro x _; simp [hme]
        rw [hsum_eq]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases he_mem : e ∈ Q.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd he_mem h
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp he_mem).symm
        · intro m hm; simp [show m ≠ e from fun h => he_mem (h ▸ hm)]
    exact hcoeff_shift _ (by
      rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have := Nat.le_of_lt_succ j.isLt; omega)
  have hlin : ∀ (xs : List (MvPolynomial (Fin 2) ℚ)),
      snapperKleimanForm d (snapperKleimanCoeffs d xs.sum) v =
        (xs.map fun Q => snapperKleimanForm d (snapperKleimanCoeffs d Q) v).sum := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.sum_nil, List.map_nil]
      have h0 : snapperKleimanCoeffs d (0 : MvPolynomial (Fin 2) ℚ) = 0 := by
        funext j; simp [snapperKleimanCoeffs]
      rw [h0]; simp [snapperKleimanForm]
    | cons Q Qs ih =>
      simp only [List.sum_cons, List.map_cons, ← ih]
      have hadd : snapperKleimanCoeffs d (Q + Qs.sum) =
          snapperKleimanCoeffs d Q + snapperKleimanCoeffs d Qs.sum := by
        funext j; simp [snapperKleimanCoeffs, mul_add]
      rw [hadd]
      change ∑ S : Finset (Fin d),
          (snapperKleimanCoeffs d Q ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ +
           snapperKleimanCoeffs d Qs.sum ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩) *
            (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2) = _
      simp only [add_mul, Finset.sum_add_distrib]
      rfl
  rw [hQI_eq, hlin, List.map_map]
  apply List.sum_nonneg
  intro r hr
  rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
  dsimp only [Function.comp_apply]
  by_cases htop_t : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P = ⊤
  · have hP_top : t.P = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
          Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P := by rw [htop_t]; trivial
      simpa using h1
    have hQt0 : Qt t = 0 := by
      apply mvPoly2_eq_zero_of_eval_int
      intro a b
      rw [← hQt_eval t a b, bihomEulerChar_eq_zero_of_eq_top hk_seg t.P t.hP hP_top a (-b)]
      simp
    rw [hshiftQ_coeffs (Qt t) (by rw [hQt0]; simp) _ _, hQt0]
    have h0 : snapperKleimanCoeffs d (0 : MvPolynomial (Fin 2) ℚ) = 0 := by
      funext j; simp [snapperKleimanCoeffs]
    rw [h0]; simp [snapperKleimanForm]
  · have hdim_le : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P) ≤ d :=
      hdim ▸ projDim_comap_le_of_le hI t.hP t.hLe htop_t
    rw [hshiftQ_coeffs (Qt t) ((hQt_deg t).trans hdim_le) _ _]
    by_cases hdim_eq : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom t.P) = d
    · exact hprimes t.P t.hP t.hLe t.hPrime t.hSat hdim_eq (Qt t) (hQt_eval t)
    · have hlt : (Qt t).totalDegree < d := lt_of_le_of_lt (hQt_deg t) (lt_of_le_of_ne hdim_le hdim_eq)
      have h0 : snapperKleimanCoeffs d (Qt t) = 0 := by
        funext j
        simp only [snapperKleimanCoeffs, Pi.zero_apply]
        have hc0 : (Qt t).coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) = 0 := by
          by_contra hne
          have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hle
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hle
          have := Nat.le_of_lt_succ j.isLt
          omega
        rw [hc0]; simp
      rw [h0]; simp [snapperKleimanForm]

/-- Helper: canonical quotient map `bihomSliceModule I → bihomSliceModule J` for `I ≤ J`. -/
def bihomInclQuotMap {I J : Ideal (BihomRing N M_gen)}
    (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J) (hIJ : I ≤ J)
    (k_seg : ℕ) (p q : ℤ) :
    GradedSHom (bihomSliceModule I hI k_seg p q) (bihomSliceModule J hJ k_seg p q) where
  toLinearMap := {
    toFun := fun x => ⟨Ideal.Quotient.factor hIJ x.1, fun i j hne => by
      have hneI : bihomQuotProj I hI i j x.1 ≠ 0 := by
        intro h0
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
        apply hne
        rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hIJ h0
      exact x.2 i j hneI⟩
    map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.factor hIJ) x.1 y.1)
    map_smul' := fun S_el x => Subtype.ext (by
      change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (weightedSegreEmb N M_gen k_seg S_el) * x.1) =
        Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg S_el) * Ideal.Quotient.factor hIJ x.1
      rw [map_mul, Ideal.Quotient.factor_mk]) }
  map_piece := fun n {x} hx => by
    change Ideal.Quotient.factor hIJ x.1 ∈ bihomQuotPiece J hJ (p + n * (k_seg : ℤ)) (q + n)
    rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
    by_cases hnn : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
    · have h1 := hx.1 hnn
      rw [← hG, bihomQuotProj_mk] at h1
      have hfac := congrArg (Ideal.Quotient.factor hIJ) h1
      rw [Ideal.Quotient.factor_mk, hG] at hfac
      rw [← hfac]
      have hcomp := mk_mem_bihomQuotPiece (I := J) (hI := hJ)
        (bihomComponent_isBihomogeneous (p + n * (k_seg : ℤ)).toNat (q + n).toNat G)
      rwa [Int.toNat_of_nonneg hnn.1, Int.toNat_of_nonneg hnn.2] at hcomp
    · rw [hx.2 hnn, map_zero]
      exact (bihomQuotPiece J hJ _ _).zero_mem

lemma bihomCechH0Eval_bihomInclQuotMap {I J : Ideal (BihomRing N M_gen)}
    (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J) (hIJ : I ≤ J)
    (k_seg : ℕ) (p q : ℤ)
    (c : CechH 0 (bihomSliceModule I hI k_seg p q))
    (y : BihomPoint J) :
    bihomCechH0Eval I hI k_seg p q c ⟨y.1, y.2.1, y.2.2.1, fun G hG => y.2.2.2 G (hIJ hG)⟩ =
      bihomCechH0Eval J hJ k_seg p q (cechHMap (bihomInclQuotMap hI hJ hIJ k_seg p q) 0 c) y := by
  let x : BihomPoint I := ⟨y.1, y.2.1, y.2.2.1, fun G hG => y.2.2.2 G (hIJ hG)⟩
  let h := bihomPoint_exists_segre_ne_zero k_seg x
  let ν := h.choose
  have hν : bihomSegreEval k_seg x (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  rcases (c.1 (vertexSimplex ν)).prop with ⟨a, m, _, hx⟩
  rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
  have hL : bihomCechH0Eval I hI k_seg p q c x =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hI k_seg p q x ν hν _ a m G hG hx
  have hmap_val : ((cechHMap (bihomInclQuotMap hI hJ hIJ k_seg p q) 0 c).1 (vertexSimplex ν)).val =
      LocalizedModule.mk (bihomInclQuotMap hI hJ hIJ k_seg p q m) (simplexPow ℂ (vertexSimplex ν) a) := by
    change LocDegZero.mapLoc (bihomInclQuotMap hI hJ hIJ k_seg p q) (vertexSimplex ν)
      (c.1 (vertexSimplex ν)).val = _
    rw [hx]
    exact LocDegZero.mapLoc_mk _ (vertexSimplex ν) m (simplexPow ℂ (vertexSimplex ν) a)
  have hR : bihomCechH0Eval J hJ k_seg p q (cechHMap (bihomInclQuotMap hI hJ hIJ k_seg p q) 0 c) y =
      MvPolynomial.eval (Sum.elim y.1.1 y.1.2) G /
        (bihomSegreEval k_seg y (MvPolynomial.X ν)) ^ a :=
    bihomLocEvalAt_mk hJ k_seg p q y ν hν _ a (bihomInclQuotMap hI hJ hIJ k_seg p q m) G
      (by
        change Ideal.Quotient.mk J G = Ideal.Quotient.factor hIJ m.1
        rw [← hG, Ideal.Quotient.factor_mk])
      hmap_val
  rw [hL, hR]

/-- **Global Section Surjectivity `H⁰(I, n L) ↠ H⁰(J, n L)` for `I ≤ J` from Prime `H¹` Vanishing:**
By Noetherian induction on `I` (with `I ≤ J`), if every saturated prime `P ≥ I` has shift-arbitrary
`H¹` vanishing along `(α, β)`, then `CechH 0 (I, n α, n β) → CechH 0 (J, n α, n β)` is surjective
for all `n ≫ 0`! -/
theorem cechH0_surj_of_prime_vanishing {k_seg : ℕ} (_hk_seg : 1 ≤ k_seg)
    (α β : ℤ)
    (I J : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J)
    (hIJ : I ≤ J)
    (hprime : ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
      I ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
      ∀ (p' q' : ℤ), ∃ n₀ : ℤ, ∀ n ≥ n₀,
        Subsingleton (CechH 1 (bihomSliceModule P hP k_seg (p' + n * α) (q' + n * β)))) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀,
      Function.Surjective (cechHMap (bihomInclQuotMap hI hJ hIJ k_seg (n * α) (n * β)) 0) := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases hEq : I = J
    · subst hEq
      refine ⟨0, fun n _ y => ⟨y, ?_⟩⟩
      apply Subtype.ext; funext σ; apply LocDegZero.ext
      rcases (y.1 σ).prop with ⟨a, m, _, hx⟩
      change LocDegZero.mapLoc (bihomInclQuotMap hI hJ le_rfl k_seg (n * α) (n * β)) σ (y.1 σ).val = (y.1 σ).val
      rw [hx, LocDegZero.mapLoc_mk]
      congr 1; apply Subtype.ext
      change Ideal.Quotient.factor le_rfl m.1 = m.1
      rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
      rw [← hG, Ideal.Quotient.factor_mk]
    · have hI_lt : I < J := lt_of_le_of_ne hIJ hEq
      rcases exists_bihom_colon_prime I J hI hJ hI_lt with
        ⟨d₁, d₂, F, hF, hFJ, hFI, hP_prime, hP_bihom⟩
      let P := I.colon (Ideal.span {F})
      let I₁ := I ⊔ Ideal.span {F}
      have hI₁_bihom : IsBihomogeneousIdeal I₁ := isBihomogeneousIdeal_sup_span_singleton I hI hF
      have hI_lt_I₁ : I < I₁ := lt_of_le_of_ne le_sup_left (fun heq => hFI (by
        rw [heq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))
      have hI₁_le_J : I₁ ≤ J := sup_le hIJ ((Ideal.span_singleton_le_iff_mem J).mpr hFJ)
      have hP_ge_I : I ≤ P := fun H hH => by
        rw [mem_colon_span_singleton]; exact I.mul_mem_right F hH
      rcases ih I₁ hI_lt_I₁ hI₁_bihom hI₁_le_J
        (fun Q hQ hI₁Q hQp hQsat => hprime Q hQ (le_trans le_sup_left hI₁Q) hQp hQsat) with ⟨n₁, hn₁⟩
      have hvan_P : ∃ n₂ : ℤ, ∀ n ≥ n₂,
          Subsingleton (CechH 1 (bihomSliceModule P hP_bihom k_seg
            (-(d₁ : ℤ) + n * α) (-(d₂ : ℤ) + n * β))) := by
        rcases bihomSatIdeal_eq_self_or_top_of_isPrime k_seg P hP_prime with hsat | hsat_top
        · exact hprime P hP_bihom hP_ge_I hP_prime hsat (-(d₁ : ℤ)) (-(d₂ : ℤ))
        · exact ⟨0, fun n _ =>
            cechH_bihomSliceModule_subsingleton_of_sat_top k_seg P hP_bihom hsat_top _ _ 1⟩
      rcases hvan_P with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, fun n hn y => ?_⟩
      rcases hn₁ n (le_trans (le_max_left _ _) hn) y with ⟨z, hz⟩
      have hH1_sub : Subsingleton (CechH 1 (bihomSliceModule P hP_bihom k_seg
          (n * α - (d₁ : ℤ)) (n * β - (d₂ : ℤ)))) := by
        have h1 : n * α - (d₁ : ℤ) = -(d₁ : ℤ) + n * α := by ring
        have h2 : n * β - (d₂ : ℤ) = -(d₂ : ℤ) + n * β := by ring
        rw [h1, h2]
        exact hn₂ n (le_trans (le_max_right _ _) hn)
      have hz_ker : z ∈ LinearMap.ker (cechConnecting
          (bihomColonMulF I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β))
          (bihomQuotMap I hI k_seg d₁ d₂ F hF (n * α) (n * β))
          (bihomColonMulF_injective I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β))
          (bihomQuotMap_surjective I hI k_seg d₁ d₂ F hF (n * α) (n * β))
          (bihomColonMulF_exact I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β)) 0) :=
        Subsingleton.elim _ 0
      rw [← cechH_exact_at_quot
        (bihomColonMulF I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β))
        (bihomQuotMap I hI k_seg d₁ d₂ F hF (n * α) (n * β))
        (bihomColonMulF_injective I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β))
        (bihomQuotMap_surjective I hI k_seg d₁ d₂ F hF (n * α) (n * β))
        (bihomColonMulF_exact I hI k_seg d₁ d₂ F hF hP_bihom (n * α) (n * β)) 0] at hz_ker
      rcases hz_ker with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [← hz, ← hw]
      apply Subtype.ext; funext σ; apply LocDegZero.ext
      rcases (w.1 σ).prop with ⟨a, m, _, hx⟩
      change LocDegZero.mapLoc (bihomInclQuotMap hI hJ hIJ k_seg (n * α) (n * β)) σ (w.1 σ).val =
        LocDegZero.mapLoc (bihomInclQuotMap hI₁_bihom hJ hI₁_le_J k_seg (n * α) (n * β)) σ
          (LocDegZero.mapLoc (bihomQuotMap I hI k_seg d₁ d₂ F hF (n * α) (n * β)) σ (w.1 σ).val)
      rw [hx, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
      congr 1; apply Subtype.ext
      rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
      change Ideal.Quotient.factor hIJ m.1 =
        Ideal.Quotient.factor hI₁_le_J (Ideal.Quotient.factor le_sup_left m.1)
      rw [← hG, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- Tensor power preservation of basepoint-freeness for arbitrary `(α, β)`. -/
lemma bihom_bpf_mul_pos {k_seg : ℕ}
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (α β : ℤ) {k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l)
    (hbpf : ∀ x : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
        bihomCechH0Eval I hI k_seg ((k : ℤ) * α) ((k : ℤ) * β) c x ≠ 0) :
    ∀ x : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg (((l * k : ℕ) : ℤ) * α) (((l * k : ℕ) : ℤ) * β)),
        bihomCechH0Eval I hI k_seg (((l * k : ℕ) : ℤ) * α) (((l * k : ℕ) : ℤ) * β) c x ≠ 0 := by
  intro x
  rcases hbpf x with ⟨c, hc⟩
  induction l, hl using Nat.le_induction with
  | base =>
    have h1 : (((1 * k : ℕ) : ℤ)) = (k : ℤ) := by simp
    rw [h1]; exact ⟨c, hc⟩
  | succ m hm ihm =>
    rcases ihm with ⟨cm, hcm⟩
    have hp : ((m * k : ℕ) : ℤ) * α + (k : ℤ) * α = (((m + 1) * k : ℕ) : ℤ) * α := by
      push_cast; ring
    have hq : ((m * k : ℕ) : ℤ) * β + (k : ℤ) * β = (((m + 1) * k : ℕ) : ℤ) * β := by
      push_cast; ring
    have hgoal : ∀ (p' q' : ℤ) (hp' : ((m * k : ℕ) : ℤ) * α + (k : ℤ) * α = p')
        (hq' : ((m * k : ℕ) : ℤ) * β + (k : ℤ) * β = q'),
        ∃ c' : CechH 0 (bihomSliceModule I hI k_seg p' q'),
          bihomCechH0Eval I hI k_seg p' q' c' x ≠ 0 := by
      rintro _ _ rfl rfl
      refine ⟨bihomCechH0Mul hI k_seg (((m * k : ℕ) : ℤ) * α) (((m * k : ℕ) : ℤ) * β)
        ((k : ℤ) * α) ((k : ℤ) * β) cm c, ?_⟩
      rw [bihomCechH0Eval_mul]
      exact mul_ne_zero hcm hc
    exact hgoal _ _ hp hq

/-- **Basepoint-Freeness Reduction to Prime Ideals (`bihom_bpf_of_prime_bpf_and_vanishing`):**
If every saturated prime `P ≥ I` has shift-arbitrary `H¹` vanishing and basepoint-freeness along
`(α, β)`, then `I` has basepoint-freeness along `(α, β)`! -/
theorem bihom_bpf_of_prime_bpf_and_vanishing {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (α β : ℤ)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (hvan : ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
      I ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
      ∀ (p' q' : ℤ), ∃ n₀ : ℤ, ∀ n ≥ n₀,
        Subsingleton (CechH 1 (bihomSliceModule P hP k_seg (p' + n * α) (q' + n * β))))
    (hbpf : ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
      I ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
      ∃ k : ℕ, 1 ≤ k ∧ ∀ y : BihomPoint P,
        ∃ c : CechH 0 (bihomSliceModule P hP k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
          bihomCechH0Eval P hP k_seg ((k : ℤ) * α) ((k : ℤ) * β) c y ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ x : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
        bihomCechH0Eval I hI k_seg ((k : ℤ) * α) ((k : ℤ) * β) c x ≠ 0 := by
  rcases bihom_prime_filtration_euler_and_points hk_seg I hI with ⟨L, _, hL_pts⟩
  have hper : ∀ t ∈ L, ∃ (kt : ℕ) (nt : ℤ), 1 ≤ kt ∧
      (∀ n ≥ nt, Function.Surjective (cechHMap (bihomInclQuotMap hI t.hP t.hLe k_seg (n * α) (n * β)) 0)) ∧
      (∀ y : BihomPoint t.P,
        ∃ c : CechH 0 (bihomSliceModule t.P t.hP k_seg ((kt : ℤ) * α) ((kt : ℤ) * β)),
          bihomCechH0Eval t.P t.hP k_seg ((kt : ℤ) * α) ((kt : ℤ) * β) c y ≠ 0) := by
    intro t _
    rcases cechH0_surj_of_prime_vanishing hk_seg α β I t.P hI t.hP t.hLe hvan with ⟨nt, hnt⟩
    rcases hbpf t.P t.hP t.hLe t.hPrime t.hSat with ⟨kt, hkt, hkt_bpf⟩
    exact ⟨kt, nt, hkt, hnt, hkt_bpf⟩
  have hK_ex : ∃ K : ℕ, 1 ≤ K ∧ ∀ t ∈ L,
      Function.Surjective (cechHMap (bihomInclQuotMap hI t.hP t.hLe k_seg ((K : ℤ) * α) ((K : ℤ) * β)) 0) ∧
      (∀ y : BihomPoint t.P,
        ∃ c : CechH 0 (bihomSliceModule t.P t.hP k_seg ((K : ℤ) * α) ((K : ℤ) * β)),
          bihomCechH0Eval t.P t.hP k_seg ((K : ℤ) * α) ((K : ℤ) * β) c y ≠ 0) := by
    let P_prod : ℕ := (L.attach.map fun ⟨t, ht⟩ => (hper t ht).choose).prod
    have hP_pos : 1 ≤ P_prod := by
      have hprod_pos : ∀ (xs : List ℕ), (∀ a ∈ xs, 1 ≤ a) → 1 ≤ xs.prod := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons a as ih =>
          rw [List.prod_cons]
          exact Nat.mul_pos (hxs a List.mem_cons_self)
            (ih fun b hb => hxs b (List.mem_cons_of_mem _ hb))
      apply hprod_pos
      intro a ha
      rcases List.mem_map.mp ha with ⟨⟨t, ht⟩, _, rfl⟩
      exact (hper t ht).choose_spec.choose_spec.1
    let M_max : ℕ := (L.attach.map fun ⟨t, ht⟩ => ((hper t ht).choose_spec.choose).toNat).foldr max 1
    have hM_pos : 1 ≤ M_max := by
      have : ∀ (xs : List ℕ), 1 ≤ xs.foldr max 1 := by
        intro xs; induction xs with
        | nil => exact le_rfl
        | cons a as ih => exact le_trans ih (le_max_right a _)
      exact this _
    let K : ℕ := M_max * P_prod
    have hK_pos : 1 ≤ K := Nat.mul_pos hM_pos hP_pos
    refine ⟨K, hK_pos, fun t ht => ?_⟩
    let kt := (hper t ht).choose
    let nt := (hper t ht).choose_spec.choose
    have hspec := (hper t ht).choose_spec.choose_spec
    have hnt_le : nt ≤ (K : ℤ) := by
      have hmem_m : nt.toNat ∈ L.attach.map fun ⟨s, hs⟩ => ((hper s hs).choose_spec.choose).toNat :=
        List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩
      have hle_M : nt.toNat ≤ M_max := by
        have : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → a ≤ xs.foldr max 1 := by
          intro xs a ha; induction xs with
          | nil => cases ha
          | cons b bs ih =>
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact le_max_left _ _
            · exact le_trans (ih hmem) (le_max_right _ _)
        exact this _ _ hmem_m
      have hM_le_K : M_max ≤ K := Nat.le_mul_of_pos_right M_max hP_pos
      omega
    have hkt_dvd : kt ∣ P_prod :=
      List.dvd_prod (List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩)
    rcases hkt_dvd with ⟨q, hq⟩
    have hK_mul : K = (M_max * q) * kt := by dsimp only [K]; rw [hq]; ring
    have hMq_pos : 1 ≤ M_max * q := by
      by_contra h0
      have : M_max * q = 0 := by omega
      rw [this, zero_mul] at hK_mul
      omega
    refine ⟨hspec.2.1 (K : ℤ) hnt_le, ?_⟩
    rw [hK_mul]
    exact bihom_bpf_mul_pos t.P t.hP α β hspec.1 hMq_pos hspec.2.2
  rcases hK_ex with ⟨K, hK_pos, hK⟩
  refine ⟨K, hK_pos, fun x => ?_⟩
  rcases hL_pts x with ⟨t, ht, htx⟩
  let y : BihomPoint t.P := ⟨x.1, x.2.1, x.2.2.1, htx⟩
  rcases (hK t ht).2 y with ⟨cP, hcP⟩
  rcases (hK t ht).1 cP with ⟨cI, hcI⟩
  refine ⟨cI, ?_⟩
  have hev := bihomCechH0Eval_bihomInclQuotMap hI t.hP t.hLe k_seg ((K : ℤ) * α) ((K : ℤ) * β) cI y
  rw [hcI] at hev
  have hx_eq : (⟨y.1, y.2.1, y.2.2.1, fun G hG => y.2.2.2 G (t.hLe hG)⟩ : BihomPoint I) = x :=
    Subtype.ext rfl
  rw [hx_eq] at hev
  rw [hev]
  exact hcP

end BihomPrimeFiltration


/-! ### Section 2: Cartier Divisor Ideal & Čech Complex SES for Prime Ideals (Obstruction 1 Fix) -/

section CartierDivisorSES

variable {N M_gen : ℕ}

/-- Helper: transport `bihomSliceModule` along equalities of bidegrees as a `GradedSHom` isomorphism. -/
def bihomSliceCast {I : Ideal (BihomRing N M_gen)} {hI : IsBihomogeneousIdeal I} {k_seg : ℕ}
    {p₁ q₁ p₂ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    GradedSHom (bihomSliceModule I hI k_seg p₁ q₁) (bihomSliceModule I hI k_seg p₂ q₂) where
  toLinearMap := {
    toFun := fun x => ⟨x.1, fun i j hne => by
      rcases x.2 i j hne with ⟨n, h1, h2⟩
      exact ⟨n, hp ▸ h1, hq ▸ h2⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_piece := fun n {x} hx => by subst hp; subst hq; exact hx

lemma bihomSliceCast_val {I : Ideal (BihomRing N M_gen)} {hI : IsBihomogeneousIdeal I} {k_seg : ℕ}
    {p₁ q₁ p₂ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (x : (bihomSliceModule I hI k_seg p₁ q₁).carrier) :
    (bihomSliceCast hp hq x).1 = x.1 := rfl

/-- Helper: restrict a local section on vertex `ν = σ j` to a simplex `σ : Simplex N' q`. -/
def restrictVertexToSimplex {M : GradedSModule ℂ N} {q : ℕ}
    (σ : Simplex N q) (j : Fin (q + 1)) (x : LocDegZero M (vertexSimplex (σ j))) :
    LocDegZero M σ :=
  let a := x.prop.choose
  let m := x.prop.choose_spec.choose
  let hm := x.prop.choose_spec.choose_spec.1
  let prod_other : PolyRing ℂ N :=
    ∏ i ∈ Finset.univ.erase j, (MvPolynomial.X (σ i) : PolyRing ℂ N)
  ⟨LocalizedModule.mk ((prod_other ^ a) • m) (simplexPow ℂ σ a),
    ⟨a, (prod_other ^ a) • m, by
      have hprod_hom : prod_other.IsHomogeneous q := by
        have h1 : prod_other.IsHomogeneous (∑ _i ∈ Finset.univ.erase j, (1 : ℕ)) :=
          MvPolynomial.IsHomogeneous.prod (Finset.univ.erase j) (fun i => (MvPolynomial.X (σ i) : PolyRing ℂ N))
            (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℂ (σ i))
        have hcard : (∑ _i ∈ Finset.univ.erase j, (1 : ℕ)) = q := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          omega
        rwa [hcard] at h1
      have hpow_hom : (prod_other ^ a).IsHomogeneous (a * q) := by
        simpa [Nat.mul_comm] using hprod_hom.pow a
      have hsm := M.smul_homogeneous hpow_hom ((a : ℤ) * ((0 : ℕ) + 1)) hm
      have hdeg : ((a : ℤ) * ((0 : ℕ) + 1) + ((a * q : ℕ) : ℤ)) = (a : ℤ) * ((q : ℕ) + 1) := by
        push_cast; ring
      rwa [hdeg] at hsm, rfl⟩⟩

lemma restrictVertexToSimplex_val {M : GradedSModule ℂ N} {q : ℕ}
    (σ : Simplex N q) (j : Fin (q + 1)) (x : LocDegZero M (vertexSimplex (σ j)))
    (a : ℕ) (m : M.carrier)
    (hx : x.val = LocalizedModule.mk m (simplexPow ℂ (vertexSimplex (σ j)) a)) :
    (restrictVertexToSimplex σ j x).val =
      LocalizedModule.mk
        (((∏ i ∈ Finset.univ.erase j, (MvPolynomial.X (σ i) : PolyRing ℂ N)) ^ a) • m)
        (simplexPow ℂ σ a) := by
  let a' := x.prop.choose
  let m' := x.prop.choose_spec.choose
  have hx' : x.val = LocalizedModule.mk m' (simplexPow ℂ (vertexSimplex (σ j)) a') :=
    x.prop.choose_spec.choose_spec.2
  have heq := LocalizedModule.mk_eq.mp (hx'.symm.trans hx)
  rcases heq with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
  let prod_other : PolyRing ℂ N :=
    ∏ i ∈ Finset.univ.erase j, (MvPolynomial.X (σ i) : PolyRing ℂ N)
  have hprod_eq : simplexProd ℂ σ = (MvPolynomial.X (σ j) : PolyRing ℂ N) * prod_other := by
    dsimp only [simplexProd, prod_other]
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (q + 1) => (MvPolynomial.X (σ i) : PolyRing ℂ N))
      (Finset.mem_univ j)]
  change LocalizedModule.mk ((prod_other ^ a') • m') (simplexPow ℂ σ a') =
    LocalizedModule.mk ((prod_other ^ a) • m) (simplexPow ℂ σ a)
  rw [LocalizedModule.mk_eq]
  refine ⟨simplexPow ℂ σ t, ?_⟩
  change (simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a) • ((prod_other ^ a') • m')) =
    (simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a') • ((prod_other ^ a) • m))
  have ht' : ((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t) •
      (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a) • m') =
      ((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t) •
      (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a') • m) := by
    simpa [simplexPow, simplexProd_vertexSimplex] using ht
  rw [hprod_eq, mul_pow, mul_pow, mul_pow]
  have hL : ((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t * prod_other ^ t) •
      (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a * prod_other ^ a) • ((prod_other ^ a') • m')) =
      (prod_other ^ (t + a + a')) •
        (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t) •
          (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a) • m')) := by
    simp only [smul_smul, pow_add]; congr 1; ring
  have hR : ((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t * prod_other ^ t) •
      (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a' * prod_other ^ a') • ((prod_other ^ a) • m)) =
      (prod_other ^ (t + a + a')) •
        (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ t) •
          (((MvPolynomial.X (σ j) : PolyRing ℂ N) ^ a') • m)) := by
    simp only [smul_smul, pow_add]; congr 1; ring
  rw [hL, hR, ht']

/-- For a global 0-cocycle `c : CechH 0 M`, restricting `c.1 (vertexSimplex (σ j))` to `σ` is
independent of the vertex `j : Fin (q + 1)`! -/
lemma restrictVertexToSimplex_eq_of_cocycle {M : GradedSModule ℂ N}
    (c : CechH 0 M) {q : ℕ} (σ : Simplex N q) (j₁ j₂ : Fin (q + 1)) :
    restrictVertexToSimplex σ j₁ (c.1 (vertexSimplex (σ j₁))) =
      restrictVertexToSimplex σ j₂ (c.1 (vertexSimplex (σ j₂))) := by
  by_cases hjj : j₁ = j₂
  · subst hjj; rfl
  · -- Compare via the 1-simplex `τ` formed by `{σ j₁, σ j₂}` (in order).
    have hcoc : ∀ (i₁ i₂ : Fin (q + 1)), i₁ < i₂ →
        restrictVertexToSimplex σ i₁ (c.1 (vertexSimplex (σ i₁))) =
          restrictVertexToSimplex σ i₂ (c.1 (vertexSimplex (σ i₂))) := by
      intro i₁ i₂ hlt
      let τ : Simplex N 1 :=
        OrderEmbedding.ofStrictMono (fun k : Fin 2 => if k.val = 0 then σ i₁ else σ i₂) (fun a b hab => by
          fin_cases a <;> fin_cases b
          · exact absurd hab (lt_irrefl _)
          · exact σ.strictMono hlt
          · exact absurd hab (by decide)
          · exact absurd hab (lt_irrefl _))
      have hface0 : face τ 0 = vertexSimplex (σ i₂) := by
        ext k; fin_cases k; rfl
      have hface1 : face τ 1 = vertexSimplex (σ i₁) := by
        ext k; fin_cases k; rfl
      have hc0 := congrFun c.2 τ
      change (∑ k : Fin 2, ((-1 : ℂ) ^ (k : ℕ)) • LocDegZero.resMap M τ k (c.1 (face τ k))) = 0 at hc0
      rw [Fin.sum_univ_two] at hc0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul] at hc0
      have hres_eq : LocDegZero.resMap M τ 0 (c.1 (face τ 0)) =
          LocDegZero.resMap M τ 1 (c.1 (face τ 1)) :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hc0)
      rcases (c.1 (vertexSimplex (σ i₁))).prop with ⟨a₁, m₁, _, hx₁⟩
      rcases (c.1 (vertexSimplex (σ i₂))).prop with ⟨a₂, m₂, _, hx₂⟩
      have hf1_val : (c.1 (face τ 1)).val = LocalizedModule.mk m₁ (simplexPow ℂ (face τ 1) a₁) := by
        have : ∀ (σ₁ σ₂ : Simplex N 0) (h : σ₁ = σ₂),
            (c.1 σ₂).val = LocalizedModule.mk m₁ (simplexPow ℂ σ₂ a₁) →
            (c.1 σ₁).val = LocalizedModule.mk m₁ (simplexPow ℂ σ₁ a₁) := by
          rintro _ _ rfl h; exact h
        exact this _ _ hface1 hx₁
      have hf0_val : (c.1 (face τ 0)).val = LocalizedModule.mk m₂ (simplexPow ℂ (face τ 0) a₂) := by
        have : ∀ (σ₁ σ₂ : Simplex N 0) (h : σ₁ = σ₂),
            (c.1 σ₂).val = LocalizedModule.mk m₂ (simplexPow ℂ σ₂ a₂) →
            (c.1 σ₁).val = LocalizedModule.mk m₂ (simplexPow ℂ σ₁ a₂) := by
          rintro _ _ rfl h; exact h
        exact this _ _ hface0 hx₂
      have hval_eq := congrArg LocDegZero.val hres_eq
      change LocDegZero.resLoc M τ 0 (c.1 (face τ 0)).val = LocDegZero.resLoc M τ 1 (c.1 (face τ 1)).val at hval_eq
      rw [hf0_val, hf1_val, LocDegZero.resLoc_mk, LocDegZero.resLoc_mk] at hval_eq
      have hmk := LocalizedModule.mk_eq.mp hval_eq
      rcases hmk with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
      have hτ_prod : simplexProd ℂ τ = (MvPolynomial.X (σ i₁) : PolyRing ℂ N) * MvPolynomial.X (σ i₂) := by
        simp [simplexProd, Fin.prod_univ_two, τ]
      have hτ0 : τ 0 = σ i₁ := rfl
      have hτ1 : τ 1 = σ i₂ := rfl
      rw [hτ0, hτ1] at ht
      apply LocDegZero.ext
      rw [restrictVertexToSimplex_val σ i₁ _ a₁ m₁ hx₁,
        restrictVertexToSimplex_val σ i₂ _ a₂ m₂ hx₂, LocalizedModule.mk_eq]
      refine ⟨simplexPow ℂ σ t, ?_⟩
      let rest : PolyRing ℂ N :=
        ∏ k ∈ (Finset.univ.erase i₁).erase i₂, (MvPolynomial.X (σ k) : PolyRing ℂ N)
      have hprod1 : (∏ k ∈ Finset.univ.erase i₁, (MvPolynomial.X (σ k) : PolyRing ℂ N)) =
          MvPolynomial.X (σ i₂) * rest := by
        dsimp only [rest]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₁)
          (fun k : Fin (q + 1) => (MvPolynomial.X (σ k) : PolyRing ℂ N))
          (Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_univ i₂⟩)]
      have hprod2 : (∏ k ∈ Finset.univ.erase i₂, (MvPolynomial.X (σ k) : PolyRing ℂ N)) =
          MvPolynomial.X (σ i₁) * rest := by
        have herase : (Finset.univ.erase i₂).erase i₁ = (Finset.univ.erase i₁).erase i₂ := by
          ext k; simp [and_comm]
        dsimp only [rest]
        rw [← herase, ← Finset.mul_prod_erase (Finset.univ.erase i₂)
          (fun k : Fin (q + 1) => (MvPolynomial.X (σ k) : PolyRing ℂ N))
          (Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ i₁⟩)]
      have hσ_prod : simplexProd ℂ σ =
          ((MvPolynomial.X (σ i₁) : PolyRing ℂ N) * (MvPolynomial.X (σ i₂) : PolyRing ℂ N)) * rest := by
        change (∏ k : Fin (q + 1), (MvPolynomial.X (σ k) : PolyRing ℂ N)) = _
        rw [← Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin (q + 1))))
          (f := fun k : Fin (q + 1) => (MvPolynomial.X (σ k) : PolyRing ℂ N)) (Finset.mem_univ i₁),
          hprod1, mul_assoc]
      let X₁ : PolyRing ℂ N := MvPolynomial.X (σ i₁)
      let X₂ : PolyRing ℂ N := MvPolynomial.X (σ i₂)
      have ht' : ((X₁ * X₂) ^ t) • (((X₁ * X₂) ^ a₁) • ((X₁ ^ a₂) • m₂)) =
          ((X₁ * X₂) ^ t) • (((X₁ * X₂) ^ a₂) • ((X₂ ^ a₁) • m₁)) := by
        simpa [simplexPow, hτ_prod] using ht
      change (simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a₂) •
          (((∏ k ∈ Finset.univ.erase i₁, (MvPolynomial.X (σ k) : PolyRing ℂ N)) ^ a₁) • m₁)) =
        (simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a₁) •
          (((∏ k ∈ Finset.univ.erase i₂, (MvPolynomial.X (σ k) : PolyRing ℂ N)) ^ a₂) • m₂))
      rw [hσ_prod, hprod1, hprod2]
      have hsmul_alg : ∀ (p q_el r_el : PolyRing ℂ N) (k₁ k₂ k₃ : ℕ) (v : M.carrier),
          ((p * r_el) ^ k₁) • (((p * r_el) ^ k₂) • (((q_el * r_el) ^ k₃) • v)) =
            (r_el ^ (k₁ + k₃ + k₂)) • ((p ^ k₁) • ((p ^ k₂) • ((q_el ^ k₃) • v))) := by
        intro p q_el r_el k₁ k₂ k₃ v
        rw [mul_pow, mul_pow, mul_pow, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        exact congrArg (· • v) (by rw [pow_add, pow_add]; ring)
      have hL := hsmul_alg (X₁ * X₂) X₂ rest t a₂ a₁ m₁
      have hR := hsmul_alg (X₁ * X₂) X₁ rest t a₁ a₂ m₂
      have hcomm : t + a₂ + a₁ = t + a₁ + a₂ := by omega
      rw [hcomm] at hR
      rw [hL, hR, ← ht']
    rcases lt_or_gt_of_ne hjj with hlt | hgt
    · exact hcoc j₁ j₂ hlt
    · exact (hcoc j₂ j₁ hgt).symm

/-- `restrictVertexToSimplex` commutes with `LocDegZero.resMap` for any 0-cocycle `c`. -/
lemma resMap_restrictVertexToSimplex {M : GradedSModule ℂ N}
    (c : CechH 0 M) {q : ℕ} (σ : Simplex N (q + 1)) (j : Fin (q + 2)) :
    LocDegZero.resMap M σ j
        (restrictVertexToSimplex (face σ j) 0 (c.1 (vertexSimplex (face σ j 0)))) =
      restrictVertexToSimplex σ 0 (c.1 (vertexSimplex (σ 0))) := by
  let i₀ : Fin (q + 2) := j.succAbove 0
  have hface_eq : face σ j 0 = σ i₀ := rfl
  rw [restrictVertexToSimplex_eq_of_cocycle c σ 0 i₀]
  rcases (c.1 (vertexSimplex (σ i₀))).prop with ⟨a, m, _, hx⟩
  apply LocDegZero.ext
  have hval_face : (restrictVertexToSimplex (face σ j) 0 (c.1 (vertexSimplex (face σ j 0)))).val =
      LocalizedModule.mk
        (((∏ i ∈ Finset.univ.erase (0 : Fin (q + 1)), (MvPolynomial.X (face σ j i) : PolyRing ℂ N)) ^ a) • m)
        (simplexPow ℂ (face σ j) a) :=
    restrictVertexToSimplex_val (face σ j) 0 (c.1 (vertexSimplex (σ i₀))) a m hx
  change LocDegZero.resLoc M σ j _ = _
  rw [hval_face, LocDegZero.resLoc_mk, restrictVertexToSimplex_val σ i₀ _ a m hx]
  congr 1
  rw [smul_smul, ← mul_pow]
  congr 1; congr 1
  -- `X (σ j) * ∏_{i ≠ 0} X (σ (j.succAbove i)) = ∏_{k ≠ j.succAbove 0} X (σ k)`
  have hset : (Finset.univ.erase i₀ : Finset (Fin (q + 2))) =
      insert j ((Finset.univ.erase (0 : Fin (q + 1))).image j.succAbove) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hk
      by_cases hkj : k = j
      · left; exact hkj
      · right
        rcases Fin.exists_succAbove_eq hkj with ⟨i, rfl⟩
        exact ⟨i, fun hi0 => hk (by rw [hi0]), rfl⟩
    · rintro (hkj | ⟨i, hi0, hki⟩)
      · rw [hkj]; exact (Fin.succAbove_ne j 0).symm
      · rw [← hki]; intro heq; exact hi0 (Fin.succAbove_right_injective heq)
  have hj_notmem : j ∉ (Finset.univ.erase (0 : Fin (q + 1))).image j.succAbove := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact Fin.succAbove_ne j i hi
  rw [hset, Finset.prod_insert hj_notmem, Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
  rfl

/-- Local polynomial representative of `c ∈ CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)` on vertex `ν`. -/
def cartierRepExp {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) : ℕ :=
  (c.1 (vertexSimplex ν)).prop.choose

def cartierRepMod {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    (bihomSliceModule P hP k_seg p₀ q₀).carrier :=
  (c.1 (vertexSimplex ν)).prop.choose_spec.choose

def cartierRepPoly {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) : BihomRing N M_gen :=
  let a := cartierRepExp c ν
  let m := cartierRepMod c ν
  let G := Classical.choose (Ideal.Quotient.mk_surjective m.1)
  if 0 ≤ p₀ + (a : ℤ) * (k_seg : ℤ) ∧ 0 ≤ q₀ + (a : ℤ) then
    bihomComponent (p₀ + (a : ℤ) * (k_seg : ℤ)).toNat (q₀ + (a : ℤ)).toNat G
  else 0

lemma cartierRepPoly_mk {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    Ideal.Quotient.mk P (cartierRepPoly c ν) = (cartierRepMod c ν).1 := by
  dsimp only [cartierRepPoly]
  have hm_piece := (c.1 (vertexSimplex ν)).prop.choose_spec.choose_spec.1
  change (cartierRepMod c ν).1 ∈
    bihomQuotPiece P hP (p₀ + ((cartierRepExp c ν : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ))
      (q₀ + (cartierRepExp c ν : ℤ) * ((0 : ℕ) + 1)) at hm_piece
  simp only [Nat.cast_zero, zero_add, mul_one] at hm_piece
  split_ifs with hnn
  · have hG := Classical.choose_spec (Ideal.Quotient.mk_surjective (cartierRepMod c ν).1)
    rw [← bihomQuotProj_mk, hG]
    exact hm_piece.1 hnn
  · rw [map_zero, hm_piece.2 hnn]

lemma cartierRepPoly_isBihomogeneous {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)}
    {hP : IsBihomogeneousIdeal P} {p₀ q₀ : ℤ}
    (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    ∃ d₁ d₂ : ℕ, IsBihomogeneous (cartierRepPoly c ν) d₁ d₂ := by
  dsimp only [cartierRepPoly]
  split_ifs with hnn
  · exact ⟨_, _, bihomComponent_isBihomogeneous _ _ _⟩
  · exact ⟨0, 0, fun e he => by simp at he⟩

/-- Cocycle relation between local polynomial representatives `cartierRepPoly c ν` and `cartierRepPoly c μ`. -/
lemma cartierRepPoly_cocycle {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)}
    {hP : IsBihomogeneousIdeal P} {p₀ q₀ : ℤ}
    (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν μ : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    ∃ t : ℕ,
      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
        weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ t *
      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ^ cartierRepExp c μ * cartierRepPoly c ν -
       weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ cartierRepExp c ν * cartierRepPoly c μ) ∈ P := by
  by_cases hEq : ν = μ
  · subst hEq; refine ⟨0, ?_⟩; simp
  · have hpair : ∀ (i₁ i₂ : Fin (weightedSegreDim N M_gen k_seg + 1)), i₁ < i₂ →
        ∃ t : ℕ,
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₁) *
            weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₂)) ^ t *
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₂) ^ cartierRepExp c i₂ * cartierRepPoly c i₁ -
           weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₁) ^ cartierRepExp c i₁ * cartierRepPoly c i₂) ∈ P := by
      intro i₁ i₂ hlt
      let τ : Simplex (weightedSegreDim N M_gen k_seg) 1 :=
        OrderEmbedding.ofStrictMono (fun k : Fin 2 => if k.val = 0 then i₁ else i₂) (fun a b hab => by
          fin_cases a <;> fin_cases b
          · exact absurd hab (lt_irrefl _)
          · exact hlt
          · exact absurd hab (by decide)
          · exact absurd hab (lt_irrefl _))
      have heq := restrictVertexToSimplex_eq_of_cocycle c τ 0 1
      have hval := congrArg LocDegZero.val heq
      have h0 : τ 0 = i₁ := rfl
      have h1 : τ 1 = i₂ := rfl
      rw [restrictVertexToSimplex_val τ 0 _ (cartierRepExp c (τ 0)) (cartierRepMod c (τ 0))
          (c.1 (vertexSimplex (τ 0))).prop.choose_spec.choose_spec.2,
        restrictVertexToSimplex_val τ 1 _ (cartierRepExp c (τ 1)) (cartierRepMod c (τ 1))
          (c.1 (vertexSimplex (τ 1))).prop.choose_spec.choose_spec.2,
        LocalizedModule.mk_eq] at hval
      rw [h0, h1] at hval
      rcases hval with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
      have hht := congrArg Subtype.val ht
      have hτ_prod : simplexProd ℂ τ = (MvPolynomial.X i₁ : PolyRing ℂ _) * MvPolynomial.X i₂ := by
        simp [simplexProd, Fin.prod_univ_two, τ]
      have her0 : (∏ i ∈ Finset.univ.erase (0 : Fin 2), (MvPolynomial.X (τ i) : PolyRing ℂ _)) =
          MvPolynomial.X i₂ := by
        have : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
        rw [this, Finset.prod_singleton]; rfl
      have her1 : (∏ i ∈ Finset.univ.erase (1 : Fin 2), (MvPolynomial.X (τ i) : PolyRing ℂ _)) =
          MvPolynomial.X i₁ := by
        have : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
        rw [this, Finset.prod_singleton]; rfl
      rw [her0, her1] at hht
      refine ⟨t + cartierRepExp c i₁ + cartierRepExp c i₂, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ τ ^ t)) *
          (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ τ ^ cartierRepExp c i₂)) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₂ ^ cartierRepExp c i₁)) *
              (cartierRepMod c i₁).1)) =
        Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ τ ^ t)) *
          (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ τ ^ cartierRepExp c i₁)) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₁ ^ cartierRepExp c i₂)) *
              (cartierRepMod c i₂).1)) at hht
      rw [hτ_prod, ← cartierRepPoly_mk c i₁, ← cartierRepPoly_mk c i₂] at hht
      simp only [map_mul, map_pow, map_sub] at hht ⊢
      rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
      linear_combination
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₁)) ^ cartierRepExp c i₁ *
         Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X i₂)) ^ cartierRepExp c i₂) * hht
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · exact hpair ν μ hlt
    · rcases hpair μ ν hgt with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have heq : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
            weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ t *
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ^ cartierRepExp c μ * cartierRepPoly c ν -
           weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ cartierRepExp c ν * cartierRepPoly c μ) =
          -((weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) *
            weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ t *
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ cartierRepExp c ν * cartierRepPoly c μ -
           weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ^ cartierRepExp c μ * cartierRepPoly c ν)) := by ring
      rw [heq]; exact P.neg_mem ht

/-- For a prime ideal `P` and nonzero `c ∈ CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)`,
`cartierRepPoly c ν ∉ P` on every chart `ν` where `u_ν ∉ P`! -/
lemma cartierRepPoly_not_mem_of_u_not_mem {k_seg : ℕ}
    {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P} (hPrime : P.IsPrime)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) (hc_ne : c ≠ 0)
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P) :
    cartierRepPoly c ν ∉ P := by
  intro hPν
  apply hc_ne
  apply Subtype.ext; funext σ
  have hσ_eq : σ = vertexSimplex (σ 0) := by ext i; fin_cases i; rfl
  rw [hσ_eq]
  let μ := σ 0
  apply LocDegZero.ext
  have hzero_val : ((0 : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)).1 (vertexSimplex μ)).val =
      LocalizedModule.mk 0 1 := by
    change (0 : LocalizedModule (Submonoid.powers (simplexProd ℂ (vertexSimplex μ))) _) = LocalizedModule.mk 0 1
    exact (LocalizedModule.zero_mk 1).symm
  rw [hzero_val, (c.1 (vertexSimplex μ)).prop.choose_spec.choose_spec.2, LocalizedModule.mk_eq]
  by_cases huμ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ∈ P
  · refine ⟨simplexPow ℂ (vertexSimplex μ) 1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex μ) ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * (cartierRepMod c μ).1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex μ) ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex μ) ^ cartierRepExp c μ)) * 0)
    rw [simplexProd_vertexSimplex, pow_one, (Ideal.Quotient.eq_zero_iff_mem).mpr huμ, zero_mul, mul_zero, zero_mul]
  · rcases cartierRepPoly_cocycle c ν μ with ⟨t, ht⟩
    have hmul : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
        weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ t *
        (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ cartierRepExp c ν * cartierRepPoly c μ) ∈ P := by
      have hterm : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
          weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ t *
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ^ cartierRepExp c μ * cartierRepPoly c ν) ∈ P :=
        P.mul_mem_left _ (P.mul_mem_left _ hPν)
      have hdiff := P.sub_mem hterm ht
      simpa [mul_sub] using hdiff
    have hPμ : cartierRepPoly c μ ∈ P := by
      rcases hPrime.mem_or_mem hmul with h1 | h2
      · rcases hPrime.mem_or_mem (hPrime.mem_of_pow_mem t h1) with h1a | h1b
        · exact absurd h1a hu
        · exact absurd h1b huμ
      · rcases hPrime.mem_or_mem h2 with h2a | h2b
        · exact absurd (hPrime.mem_of_pow_mem _ h2a) hu
        · exact h2b
    refine ⟨1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * (cartierRepMod c μ).1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex μ) ^ cartierRepExp c μ)) * 0)
    rw [← cartierRepPoly_mk c μ, (Ideal.Quotient.eq_zero_iff_mem).mpr hPμ]
    simp

/-- **Cartier Divisor Ideal (`cartierDivIdeal`):**
For a prime saturated bihomogeneous ideal `P` and a global section `c ∈ CechH 0 (P, p₀, q₀)`,
`cartierDivIdeal` is the saturated bihomogeneous ideal cutting out the effective Cartier divisor `V(c)`. -/
def cartierDivIdeal {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) :
    Ideal (BihomRing N M_gen) where
  carrier := { F | ∀ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
    ∃ e : ℕ, (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e * F ∈
      P ⊔ Ideal.span {cartierRepPoly c ν} }
  zero_mem' := fun ν => ⟨0, by simp⟩
  add_mem' := fun {F₁ F₂} h₁ h₂ ν => by
    rcases h₁ ν with ⟨e₁, he₁⟩
    rcases h₂ ν with ⟨e₂, he₂⟩
    refine ⟨e₁ + e₂, ?_⟩
    rw [mul_add, pow_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm (_ ^ e₁), mul_assoc]; exact Ideal.mul_mem_left _ _ he₁
    · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ he₂
  smul_mem' := fun H {F} hF ν => by
    rcases hF ν with ⟨e, he⟩
    refine ⟨e, ?_⟩
    change (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e * (H * F) ∈ _
    have : (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e * (H * F) =
        H * ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e * F) := by ring
    rw [this]; exact Ideal.mul_mem_left _ H he

lemma le_cartierDivIdeal {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) :
    P ≤ cartierDivIdeal c := fun F hF ν => ⟨0, by simpa using Ideal.mem_sup_left hF⟩

lemma cartierDivIdeal_sat {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) :
    bihomSatIdeal k_seg (cartierDivIdeal c) = cartierDivIdeal c := by
  apply le_antisymm _ (le_bihomSatIdeal k_seg _)
  intro F ⟨r, hr⟩ ν
  rcases hr ν ν with ⟨e, he⟩
  refine ⟨e + r, ?_⟩
  rwa [pow_add, mul_assoc]

lemma cartierDivIdeal_isBihomogeneous {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)}
    {hP : IsBihomogeneousIdeal P} {p₀ q₀ : ℤ}
    (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) :
    IsBihomogeneousIdeal (cartierDivIdeal c) := by
  intro F hF i j ν
  rcases hF ν with ⟨e, he⟩
  rcases cartierRepPoly_isBihomogeneous c ν with ⟨d₁, d₂, hPν⟩
  have hJν : IsBihomogeneousIdeal (P ⊔ Ideal.span {cartierRepPoly c ν}) :=
    isBihomogeneousIdeal_sup_span_singleton P hP hPν
  have hu_bihom : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e) (e * k_seg) e := by
    have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
      (MvPolynomial.isHomogeneous_X ℂ ν)
    simpa [one_mul] using h1.pow e
  have hcomp := hJν _ he (i + e * k_seg) (j + e)
  rw [bihomComponent_mul_of_isBihomogeneous hu_bihom F (i + e * k_seg) (j + e)] at hcomp
  simp only [Nat.le_add_left, and_self, ↓reduceIte, Nat.add_sub_cancel] at hcomp
  exact ⟨e, hcomp⟩

/-- Local-to-global membership criterion for `cartierDivIdeal c`: if `F` lies in `P ⊔ ⟨P_ν⟩` on a
single chart `ν` (up to a power of `u_ν`), then a power of `u_ν` times `F` lies in `cartierDivIdeal c`! -/
lemma cartierDivIdeal_mem_of_local {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)}
    {hP : IsBihomogeneousIdeal P} {p₀ q₀ : ℤ}
    (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) (F : BihomRing N M_gen)
    (hloc : ∃ e : ℕ, (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e * F ∈
      P ⊔ Ideal.span {cartierRepPoly c ν}) :
    ∃ E : ℕ, (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ E * F ∈ cartierDivIdeal c := by
  rcases hloc with ⟨e, he⟩
  have hcoc : ∀ μ, ∃ t : ℕ,
      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
        weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ t *
      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ^ cartierRepExp c μ * cartierRepPoly c ν -
       weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ cartierRepExp c ν * cartierRepPoly c μ) ∈ P :=
    fun μ => cartierRepPoly_cocycle c ν μ
  choose t_fn ht_fn using hcoc
  let t_max : ℕ := Finset.univ.sup t_fn
  refine ⟨e + t_max, fun μ => ?_⟩
  let uν := weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)
  let uμ := weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)
  have ht_le : t_fn μ ≤ t_max := Finset.le_sup (Finset.mem_univ μ)
  rcases Submodule.mem_sup.mp he with ⟨A, hA, B, hB, hsum⟩
  rcases Ideal.mem_span_singleton.mp hB with ⟨Q, rfl⟩
  refine ⟨t_max + cartierRepExp c μ, ?_⟩
  have hmul : uμ ^ (t_max + cartierRepExp c μ) * (uν ^ (e + t_max) * F) =
      uμ ^ (t_max + cartierRepExp c μ) * uν ^ t_max * A +
      Q * (uμ ^ (t_max - t_fn μ) * uν ^ (t_max - t_fn μ) *
        ((uν * uμ) ^ t_fn μ * (uμ ^ cartierRepExp c μ * cartierRepPoly c ν -
          uν ^ cartierRepExp c ν * cartierRepPoly c μ))) +
      (Q * uμ ^ t_max * uν ^ (t_max + cartierRepExp c ν)) * cartierRepPoly c μ := by
    have hF_eq : uν ^ e * F = A + cartierRepPoly c ν * Q := hsum.symm
    have hpow1 : uν ^ (e + t_max) * F = uν ^ t_max * (uν ^ e * F) := by rw [pow_add]; ring
    rw [hpow1, hF_eq]
    have hpow_μ : uμ ^ (t_max - t_fn μ) * uμ ^ t_fn μ = uμ ^ t_max := by
      rw [← pow_add, Nat.sub_add_cancel ht_le]
    have hpow_ν : uν ^ (t_max - t_fn μ) * uν ^ t_fn μ = uν ^ t_max := by
      rw [← pow_add, Nat.sub_add_cancel ht_le]
    have hterm_eq : uμ ^ (t_max - t_fn μ) * uν ^ (t_max - t_fn μ) * (uν * uμ) ^ t_fn μ =
        uμ ^ t_max * uν ^ t_max := by
      rw [mul_pow]
      calc uμ ^ (t_max - t_fn μ) * uν ^ (t_max - t_fn μ) * (uν ^ t_fn μ * uμ ^ t_fn μ)
          = (uμ ^ (t_max - t_fn μ) * uμ ^ t_fn μ) * (uν ^ (t_max - t_fn μ) * uν ^ t_fn μ) := by ring
        _ = uμ ^ t_max * uν ^ t_max := by rw [hpow_μ, hpow_ν]
    rw [show uμ ^ (t_max - t_fn μ) * uν ^ (t_max - t_fn μ) *
        ((uν * uμ) ^ t_fn μ * (uμ ^ cartierRepExp c μ * cartierRepPoly c ν -
          uν ^ cartierRepExp c ν * cartierRepPoly c μ)) =
        (uμ ^ (t_max - t_fn μ) * uν ^ (t_max - t_fn μ) * (uν * uμ) ^ t_fn μ) *
          (uμ ^ cartierRepExp c μ * cartierRepPoly c ν - uν ^ cartierRepExp c ν * cartierRepPoly c μ) by ring,
      hterm_eq, pow_add, pow_add]
    ring
  change uμ ^ (t_max + cartierRepExp c μ) * (uν ^ (e + t_max) * F) ∈ P ⊔ Ideal.span {cartierRepPoly c μ}
  rw [hmul]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Ideal.mem_sup_left (P.mul_mem_left _ hA)
  · exact Ideal.mem_sup_left (P.mul_mem_left _ (P.mul_mem_left _ (ht_fn μ)))
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨Q * uμ ^ t_max * uν ^ (t_max + cartierRepExp c ν), by ring⟩)

/-- **Dimension Drop of `cartierDivIdeal`:**
If `P` is a prime saturated bihomogeneous ideal with `projDim (comap P) = d + 1` and `c ≠ 0`
gives a proper `comap (cartierDivIdeal c) ≠ ⊤`, then `projDim (comap (cartierDivIdeal c)) ≤ d`! -/
theorem cartierDivIdeal_projDim_le {k_seg d : ℕ} (hk_seg : 1 ≤ k_seg)
    {P : Ideal (BihomRing N M_gen)} {hP : IsBihomogeneousIdeal P}
    (hPrime : P.IsPrime) (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) = d + 1)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) (hc_ne : c ≠ 0)
    (hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom (cartierDivIdeal c) ≠ ⊤) :
    projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom (cartierDivIdeal c)) ≤ d := by
  -- Pick `ν` with `u_ν ∉ P` (exists since `P` is saturated and `comap P ≠ ⊤`).
  have hex_u : ∃ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P := by
    by_contra hall; push Not at hall
    apply hProper
    rw [Ideal.eq_top_iff_one]
    change weightedSegreEmb N M_gen k_seg (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈ P
    rw [map_one, ← hSat]
    exact ⟨1, fun ν => by simpa using hall ν⟩
  rcases hex_u with ⟨ν, huν⟩
  have hPν_notP : cartierRepPoly c ν ∉ P := cartierRepPoly_not_mem_of_u_not_mem hPrime c hc_ne ν huν
  rcases cartierDivIdeal_mem_of_local c ν (cartierRepPoly c ν)
    ⟨0, by simpa using Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩ with ⟨E, hE⟩
  -- Extract `X_i ∉ P` and `Y_j ∉ P` from `u_ν = X^α * Y_j ∉ P`.
  let αj := weightedSegreEquiv N M_gen k_seg ν
  have huν_eq : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
      (∏ i : Fin (N + 1), (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)) *
        MvPolynomial.X (Sum.inr αj.2) := by
    simp only [weightedSegreEmb, weightedSegreHom, xMonomial, αj, AlgHom.comp_apply,
      MvPolynomial.rename_X, MvPolynomial.aeval_X]
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hYj_notP : (MvPolynomial.X (Sum.inr αj.2) : BihomRing N M_gen) ∉ P := by
    intro hmem; apply huν; rw [huν_eq]; exact P.mul_mem_left _ hmem
  have hex_Xi : ∃ i₀ : Fin (N + 1), (MvPolynomial.X (Sum.inl i₀) : BihomRing N M_gen) ∉ P := by
    have hprod_notP : (∏ i : Fin (N + 1), (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)) ∉ P := by
      intro hmem; apply huν; rw [huν_eq]; exact P.mul_mem_right _ hmem
    by_contra hall; push Not at hall
    have hex_pos : ∃ i₀ : Fin (N + 1), 1 ≤ αj.1.1 i₀ := by
      by_contra h0; push Not at h0
      have hsum : ∑ i : Fin (N + 1), αj.1.1 i = 0 :=
        Finset.sum_eq_zero fun i _ => by have := h0 i; omega
      have hdeg := αj.1.2
      rw [Finsupp.degree_eq_sum] at hdeg
      omega
    rcases hex_pos with ⟨i₀, hi₀⟩
    apply hprod_notP
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact P.mul_mem_right _ (P.pow_mem_of_mem (hall i₀) (αj.1.1 i₀) (by omega))
  rcases hex_Xi with ⟨i₀, hXi_notP⟩
  rcases cartierRepPoly_isBihomogeneous c ν with ⟨d₁, d₂, hPν_bihom⟩
  -- Multiply `u_ν^E * P_ν` by `X_{i₀}^a * Y_j^b` to land in bidegree `(r * k_seg, r)` for `r ≥ 1`.
  let d₁' : ℕ := E * k_seg + d₁
  let d₂' : ℕ := E + d₂
  let r : ℕ := max 1 (max d₂' (d₁' + 1))
  have hr_pos : 1 ≤ r := le_max_left _ _
  have hd₂'_le : d₂' ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd₁'_le : d₁' ≤ r * k_seg := by
    have h1 : d₁' ≤ r := le_trans (Nat.le_succ d₁') (le_trans (le_max_right _ _) (le_max_right _ _))
    calc d₁' ≤ r := h1
      _ = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * k_seg := Nat.mul_le_mul_left r hk_seg
  let F_seg : BihomRing N M_gen :=
    (MvPolynomial.X (Sum.inl i₀) : BihomRing N M_gen) ^ (r * k_seg - d₁') *
    (MvPolynomial.X (Sum.inr αj.2) : BihomRing N M_gen) ^ (r - d₂') *
    ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ E * cartierRepPoly c ν)
  have hF_seg_bihom : IsBihomogeneous F_seg (r * k_seg) r := by
    have hX : IsBihomogeneous ((MvPolynomial.X (Sum.inl i₀) : BihomRing N M_gen) ^ (r * k_seg - d₁'))
        (r * k_seg - d₁') 0 := by
      have h1 : IsBihomogeneous (MvPolynomial.X (Sum.inl i₀) : BihomRing N M_gen) 1 0 := by
        intro e he
        rw [MvPolynomial.coeff_X] at he
        split_ifs at he with heq
        · subst heq
          refine ⟨?_, ?_⟩
          · simp [xDeg, Finsupp.single_apply]
          · simp [yDeg]
        · exact absurd rfl he
      simpa [Nat.mul_one, Nat.mul_zero] using h1.pow (r * k_seg - d₁')
    have hY : IsBihomogeneous ((MvPolynomial.X (Sum.inr αj.2) : BihomRing N M_gen) ^ (r - d₂'))
        0 (r - d₂') := by
      have h1 : IsBihomogeneous (MvPolynomial.X (Sum.inr αj.2) : BihomRing N M_gen) 0 1 := by
        intro e he
        rw [MvPolynomial.coeff_X] at he
        split_ifs at he with heq
        · subst heq
          refine ⟨?_, ?_⟩
          · simp [xDeg]
          · simp [yDeg, Finsupp.single_apply]
        · exact absurd rfl he
      simpa [Nat.mul_one, Nat.mul_zero] using h1.pow (r - d₂')
    have huE : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ E) (E * k_seg) E := by
      have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
        (MvPolynomial.isHomogeneous_X ℂ ν)
      simpa [one_mul] using h1.pow E
    have hprod := (hX.mul hY).mul (huE.mul hPν_bihom)
    have hdeg1 : r * k_seg - d₁' + 0 + (E * k_seg + d₁) = r * k_seg := by dsimp only [d₁']; omega
    have hdeg2 : 0 + (r - d₂') + (E + d₂) = r := by dsimp only [d₂']; omega
    rwa [hdeg1, hdeg2] at hprod
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hF_seg_bihom with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let H : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    MvPolynomial.rename (weightedSegreEquiv N M_gen k_seg).symm Q₀
  have hH_hom : H.IsHomogeneous r := by
    dsimp only [H]
    rw [Q₀.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro γ hγ
    rw [MvPolynomial.rename_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    have hγr : (γ.sum fun _ k => k) = r := by
      have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ)
      simpa [Finsupp.weight_apply] using h1
    change ((Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg).symm γ).sum fun _ k => k) = r
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact hγr
  have hφH : weightedSegreEmb N M_gen k_seg H = F_seg := by
    dsimp only [weightedSegreEmb, H]
    rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
    have hid : (weightedSegreEquiv N M_gen k_seg) ∘ (weightedSegreEquiv N M_gen k_seg).symm = id := by
      funext z; simp
    rw [hid, MvPolynomial.rename_id]
    exact hQ₀_eq
  let P_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P
  let J_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom (cartierDivIdeal c)
  have hH_mem_J : H ∈ J_proj := by
    change weightedSegreEmb N M_gen k_seg H ∈ cartierDivIdeal c
    rw [hφH]
    exact (cartierDivIdeal c).mul_mem_left _ hE
  have hH_not_P : H ∉ P_proj := by
    change weightedSegreEmb N M_gen k_seg H ∉ P
    rw [hφH]
    intro hmem
    rcases hPrime.mem_or_mem hmem with h1 | h2
    · rcases hPrime.mem_or_mem h1 with h1a | h1b
      · exact hXi_notP (hPrime.mem_of_pow_mem _ h1a)
      · exact hYj_notP (hPrime.mem_of_pow_mem _ h1b)
    · rcases hPrime.mem_or_mem h2 with h2a | h2b
      · exact huν (hPrime.mem_of_pow_mem _ h2a)
      · exact hPν_notP h2b
  have hP_proj_prime : P_proj.IsPrime := hPrime.comap _
  have hH_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ P_proj, H • x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
    change Ideal.Quotient.mk P_proj (H * A) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    exact (hP_proj_prime.mem_or_mem hx).resolve_left hH_not_P
  have hdrop : (irrelQuotIdeal (P_proj ⊔ Ideal.span {H})).height.toNat + 1 =
      (irrelQuotIdeal P_proj).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb P hP k_seg) hProper hr_pos hH_hom hH_nzd
  have hH_le_J : P_proj ⊔ Ideal.span {H} ≤ J_proj :=
    sup_le (Ideal.comap_mono (le_cartierDivIdeal c)) ((Ideal.span_singleton_le_iff_mem J_proj).mpr hH_mem_J)
  have hH_le_irrel : P_proj ⊔ Ideal.span {H} ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb P hP k_seg) hProper)
      ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal hr_pos hH_hom))
  have hJ_le_irrel : J_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    homogeneous_le_irrelIdeal
      (isGradedSubmodule_comap_weightedSegreEmb (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) k_seg)
      hJ_proper
  have hht_le : (irrelQuotIdeal J_proj).height ≤ (irrelQuotIdeal (P_proj ⊔ Ideal.span {H})).height :=
    height_irrelQuotIdeal_le_of_prime_le hH_le_irrel hJ_le_irrel (fun _ _ hQ => le_trans hH_le_J hQ)
  have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) =
      ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have : (irrelQuotIdeal (P_proj ⊔ Ideal.span {H})).IsPrime := (irrelQuotIdeal_isMaximal hH_le_irrel).isPrime
  have hH_fin : (irrelQuotIdeal (P_proj ⊔ Ideal.span {H})).height ≠ ⊤ := by
    have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ (P_proj ⊔ Ideal.span {H})) ≤
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
    have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal (P_proj ⊔ Ideal.span {H}))).trans hR_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
  have hJ_fin : (irrelQuotIdeal J_proj).height ≠ ⊤ := ne_top_of_le_ne_top hH_fin hht_le
  have htoNat : (irrelQuotIdeal J_proj).height.toNat ≤ (irrelQuotIdeal (P_proj ⊔ Ideal.span {H})).height.toNat := by
    rw [← ENat.natCast_toNat hJ_fin, ← ENat.natCast_toNat hH_fin] at hht_le
    exact_mod_cast hht_le
  change (irrelQuotIdeal J_proj).height.toNat - 1 ≤ d
  have hdimP : (irrelQuotIdeal P_proj).height.toNat - 1 = d + 1 := hdim
  omega

/-- Pointwise multiplication by `c ∈ CechH 0 (P, p₀, q₀)` on `LocDegZero (P, a - p₀, b - q₀) σ`. -/
def cartierMulLoc {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r) :
    LocDegZero (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ →ₗ[ℂ]
      LocDegZero (bihomSliceModule P hP k_seg a b) σ where
  toFun x :=
    LocDegZero.map (bihomSliceCast (show p₀ + (a - p₀) = a by ring) (show q₀ + (b - q₀) = b by ring)) σ
      (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ
        (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex (σ 0)))) x)
  map_add' x y := by
    apply LocDegZero.ext
    rcases (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex (σ 0)))).prop with ⟨ac, mc, _, hxc⟩
    rcases x.prop with ⟨ax, mx, _, hxx⟩
    rcases y.prop with ⟨ay, my, _, hxy⟩
    have hxy_val : (x + y).val =
        LocalizedModule.mk
          ((simplexProd ℂ σ ^ ay) • mx + (simplexProd ℂ σ ^ ax) • my)
          (simplexPow ℂ σ (ax + ay)) := by
      change x.val + y.val = _
      rw [hxx, hxy, LocalizedModule.mk_add_mk]
      congr 1; apply Subtype.ext; simp [simplexPow, pow_add]
    change LocDegZero.mapLoc _ σ (bihomLocMul _ _ _ _ _ _ σ _ (x + y)).val =
      LocDegZero.mapLoc _ σ (bihomLocMul _ _ _ _ _ _ σ _ x).val +
      LocDegZero.mapLoc _ σ (bihomLocMul _ _ _ _ _ _ σ _ y).val
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ (x + y) ac (ax + ay) mc _ hxc hxy_val,
      bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x ac ax mc mx hxc hxx,
      bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ y ac ay mc my hxc hxy,
      LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk,
      LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
    refine ⟨1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax) * simplexProd ℂ σ ^ (ac + ay))) *
          (mc.1 * (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) * mx.1 +
            Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ax)) * my.1))) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + (ax + ay)))) *
          (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ay))) * (mc.1 * mx.1) +
           Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax))) * (mc.1 * my.1)))
    simp only [map_one, one_mul, map_mul, pow_add]
    ring
  map_smul' k x := by
    apply LocDegZero.ext
    rcases (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex (σ 0)))).prop with ⟨ac, mc, _, hxc⟩
    rcases x.prop with ⟨ax, mx, _, hxx⟩
    let ck : PolyRing ℂ (weightedSegreDim N M_gen k_seg) := MvPolynomial.C k
    have hkx_val : (k • x).val = LocalizedModule.mk (ck • mx) (simplexPow ℂ σ ax) := by
      change ck • x.val = _
      rw [hxx, LocalizedModule.smul'_mk]
    change LocDegZero.mapLoc _ σ (bihomLocMul _ _ _ _ _ _ σ _ (k • x)).val =
      ck • LocDegZero.mapLoc _ σ (bihomLocMul _ _ _ _ _ _ σ _ x).val
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ (k • x) ac ax mc
        (ck • mx) hxc hkx_val,
      bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x ac ax mc mx hxc hxx,
      LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk, LocalizedModule.smul'_mk]
    congr 1; apply Subtype.ext
    change mc.1 * (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.C k)) * mx.1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.C k)) * (mc.1 * mx.1)
    ring

lemma cartierMulLoc_resMap {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) (r + 1)) (j : Fin (r + 2))
    (x : LocDegZero (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) (face σ j)) :
    LocDegZero.resMap (bihomSliceModule P hP k_seg a b) σ j (cartierMulLoc hP c a b (face σ j) x) =
      cartierMulLoc hP c a b σ (LocDegZero.resMap (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ j x) := by
  have hres_c := resMap_restrictVertexToSimplex c σ j
  rcases (restrictVertexToSimplex (face σ j) 0 (c.1 (vertexSimplex (face σ j 0)))).prop with ⟨ac, mc, _, hxc⟩
  rcases x.prop with ⟨ax, mx, _, hxx⟩
  apply LocDegZero.ext
  have hL : (LocDegZero.resMap (bihomSliceModule P hP k_seg a b) σ j
      (cartierMulLoc hP c a b (face σ j) x)).val =
      LocalizedModule.mk
        ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ (ac + ax) •
          bihomSliceCast (show p₀ + (a - p₀) = a by ring) (show q₀ + (b - q₀) = b by ring)
            (bihomSliceMul mc mx))
        (simplexPow ℂ σ (ac + ax)) := by
    change LocDegZero.resLoc _ σ j (LocDegZero.mapLoc _ (face σ j)
      (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) (face σ j) _ x).val) = _
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) (face σ j) _ x ac ax mc mx hxc hxx,
      LocDegZero.mapLoc_mk, LocDegZero.resLoc_mk]
  have hR_c : (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex (σ 0)))).val =
      LocalizedModule.mk ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ ac • mc) (simplexPow ℂ σ ac) := by
    rw [← hres_c]
    change LocDegZero.resLoc _ σ j _ = _
    rw [hxc, LocDegZero.resLoc_mk]
  have hR_x : (LocDegZero.resMap (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ j x).val =
      LocalizedModule.mk ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ ax • mx) (simplexPow ℂ σ ax) := by
    change LocDegZero.resLoc _ σ j x.val = _
    rw [hxx, LocDegZero.resLoc_mk]
  have hR : (cartierMulLoc hP c a b σ
      (LocDegZero.resMap (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ j x)).val =
      LocalizedModule.mk
        (bihomSliceCast (show p₀ + (a - p₀) = a by ring) (show q₀ + (b - q₀) = b by ring)
          (bihomSliceMul ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ ac • mc)
            ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ ax • mx)))
        (simplexPow ℂ σ (ac + ax)) := by
    change LocDegZero.mapLoc _ σ (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ _).val = _
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ _ ac ax _ _ hR_c hR_x,
      LocDegZero.mapLoc_mk]
  rw [hL, hR]
  congr 1; apply Subtype.ext
  change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ j) ^ (ac + ax))) * (mc.1 * mx.1) =
    (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ j) ^ ac)) * mc.1) *
    (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ j) ^ ax)) * mx.1)
  rw [pow_add, map_mul, map_mul]; ring

/-- Injectivity of `cartierMulLoc` on every simplex `σ` for a prime ideal `P` and `c ≠ 0`! -/
lemma cartierMulLoc_injective {k_seg : ℕ} {P : Ideal (BihomRing N M_gen)}
    (hP : IsBihomogeneousIdeal P) (hPrime : P.IsPrime)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) (hc_ne : c ≠ 0)
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r) :
    Function.Injective (cartierMulLoc hP c a b σ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply LocDegZero.ext
  rcases x.prop with ⟨ax, mx, _, hxx⟩
  have hzero_val : (0 : LocDegZero (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ).val =
      LocalizedModule.mk 0 1 := (LocalizedModule.zero_mk 1).symm
  rw [hzero_val, hxx, LocalizedModule.mk_eq]
  by_cases huσ : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ P
  · refine ⟨simplexPow ℂ σ 1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * mx.1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ax)) * 0)
    rw [pow_one, (Ideal.Quotient.eq_zero_iff_mem).mpr huσ, zero_mul, mul_zero, zero_mul]
  · let ν := σ 0
    let ac := cartierRepExp c ν
    let prod_other : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
      ∏ i ∈ Finset.univ.erase (0 : Fin (r + 1)), (MvPolynomial.X (σ i) : PolyRing ℂ _)
    have hprod_eq : simplexProd ℂ σ = (MvPolynomial.X ν : PolyRing ℂ _) * prod_other := by
      dsimp only [simplexProd, prod_other, ν]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin (r + 1) => (MvPolynomial.X (σ i) : PolyRing ℂ _)) (Finset.mem_univ 0)]
    have huν : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P := by
      intro hmem; apply huσ; rw [hprod_eq, map_mul]; exact P.mul_mem_right _ hmem
    have hother_notP : weightedSegreEmb N M_gen k_seg prod_other ∉ P := by
      intro hmem; apply huσ; rw [hprod_eq, map_mul]; exact P.mul_mem_left _ hmem
    have hPν_notP : cartierRepPoly c ν ∉ P := cartierRepPoly_not_mem_of_u_not_mem hPrime c hc_ne ν huν
    have hxc : (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex ν))).val =
        LocalizedModule.mk ((prod_other ^ ac) • cartierRepMod c ν) (simplexPow ℂ σ ac) :=
      restrictVertexToSimplex_val σ 0 _ ac (cartierRepMod c ν)
        (c.1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2
    have hx0 := congrArg LocDegZero.val hx
    rw [show (0 : LocDegZero (bihomSliceModule P hP k_seg a b) σ).val = LocalizedModule.mk 0 1 from
      (LocalizedModule.zero_mk 1).symm] at hx0
    change LocDegZero.mapLoc _ σ (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x).val =
      LocalizedModule.mk 0 1 at hx0
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x ac ax _ mx hxc hxx,
      LocDegZero.mapLoc_mk, LocalizedModule.mk_eq] at hx0
    rcases hx0 with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    have hval := congrArg Subtype.val ht
    rcases Ideal.Quotient.mk_surjective mx.1 with ⟨Gx, hGx⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
          ((Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (prod_other ^ ac)) * (cartierRepMod c ν).1) * mx.1)) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax))) * 0) at hval
    rw [← cartierRepPoly_mk c ν, ← hGx] at hval
    simp only [map_one, one_mul, mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hval
    have hGx_mem : Gx ∈ P := by
      rcases hPrime.mem_or_mem hval with h1 | h2
      · exact absurd (hPrime.mem_of_pow_mem t (by simpa [map_pow] using h1)) huσ
      · rcases hPrime.mem_or_mem h2 with h2a | h2b
        · rcases hPrime.mem_or_mem h2a with h2a1 | h2a2
          · exact absurd (hPrime.mem_of_pow_mem ac (by simpa [map_pow] using h2a1)) hother_notP
          · exact absurd h2a2 hPν_notP
        · exact h2b
    refine ⟨1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * mx.1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ax)) * 0)
    rw [← hGx, (Ideal.Quotient.eq_zero_iff_mem).mpr hGx_mem]; simp

set_option maxHeartbeats 400000 in
/-- Exactness at the middle term on every simplex `σ` for `cartierMulLoc` and `bihomInclQuotMap`! -/
lemma cartierMulLoc_exact {k_seg : ℕ} (hk_seg : 1 ≤ k_seg) {P : Ideal (BihomRing N M_gen)}
    (hP : IsBihomogeneousIdeal P)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r)
    (y : LocDegZero (bihomSliceModule P hP k_seg a b) σ) :
    LocDegZero.map (bihomInclQuotMap hP (cartierDivIdeal_isBihomogeneous c) (le_cartierDivIdeal c) k_seg a b) σ y = 0 ↔
      ∃ x, cartierMulLoc hP c a b σ x = y := by
  let J := cartierDivIdeal c
  let hJ := cartierDivIdeal_isBihomogeneous c
  let ν := σ 0
  let ac := cartierRepExp c ν
  let prod_other : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    ∏ i ∈ Finset.univ.erase (0 : Fin (r + 1)), (MvPolynomial.X (σ i) : PolyRing ℂ _)
  have hprod_eq : simplexProd ℂ σ = (MvPolynomial.X ν : PolyRing ℂ _) * prod_other := by
    dsimp only [simplexProd, prod_other, ν]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin (r + 1) => (MvPolynomial.X (σ i) : PolyRing ℂ _)) (Finset.mem_univ 0)]
  have hxc : (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex ν))).val =
      LocalizedModule.mk ((prod_other ^ ac) • cartierRepMod c ν) (simplexPow ℂ σ ac) :=
    restrictVertexToSimplex_val σ 0 _ ac (cartierRepMod c ν)
      (c.1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2
  constructor
  · intro hy0
    rcases y.prop with ⟨ay, my, hmy_piece, hyy⟩
    have hy0_val := congrArg LocDegZero.val hy0
    rw [show (0 : LocDegZero (bihomSliceModule J hJ k_seg a b) σ).val = LocalizedModule.mk 0 1 from
      (LocalizedModule.zero_mk 1).symm] at hy0_val
    change LocDegZero.mapLoc (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) σ y.val =
      LocalizedModule.mk 0 1 at hy0_val
    rw [hyy, LocDegZero.mapLoc_mk, LocalizedModule.mk_eq] at hy0_val
    rcases hy0_val with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    have hval := congrArg Subtype.val ht
    rcases Ideal.Quotient.mk_surjective my.1 with ⟨Gy, hGy⟩
    change Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg 1) * Ideal.Quotient.factor (le_cartierDivIdeal c) my.1) =
      Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) * 0) at hval
    rw [← hGy, Ideal.Quotient.factor_mk] at hval
    change Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg 1) * Ideal.Quotient.mk J Gy) =
      Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) * 0) at hval
    simp only [map_one, one_mul, mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hval
    -- `u_σ^t * Gy ∈ J`, so by definition of `J` at `ν`, `∃ e, u_ν^e * (u_σ^t * Gy) ∈ P ⊔ ⟨P_ν⟩`!
    rcases hval ν with ⟨e, he⟩
    rcases Submodule.mem_sup.mp he with ⟨A, hA, B, hB, hsum⟩
    rcases Ideal.mem_span_singleton.mp hB with ⟨Q, rfl⟩
    -- Multiply by `prod_other^e` so `u_σ^(e + t) * Gy ≡ prod_other^e * P_ν * Q (mod P)`.
    -- Wait: to cancel `prod_other^ac` in `cartierMulLoc`, multiply by `u_σ^ac` too!
    -- Specifically, check if `my.1 = 0` (when target bidegree is negative) vs nonneg!
    by_cases hmy_nn : 0 ≤ a + ((ay : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ) ∧ 0 ≤ b + (ay : ℤ) * ((r : ℕ) + 1)
    · -- Replace `Gy` by its exact bihomogeneous component `Gy_hom`!
      let d₁y : ℕ := (a + ((ay : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ)).toNat
      let d₂y : ℕ := (b + (ay : ℤ) * ((r : ℕ) + 1)).toNat
      let Gy_hom := bihomComponent d₁y d₂y Gy
      have hGy_eq : Ideal.Quotient.mk P Gy_hom = my.1 := by
        rw [← bihomQuotProj_mk, hGy]; exact hmy_piece.1 hmy_nn
      -- Check if `p₀ + ac * k_seg ≥ 0 ∧ q₀ + ac ≥ 0`; if not, `cartierRepPoly c ν = 0`, so `u_ν^e * u_σ^t * Gy ∈ P`!
      by_cases hc_nn : 0 ≤ p₀ + (ac : ℤ) * (k_seg : ℤ) ∧ 0 ≤ q₀ + (ac : ℤ)
      · let d₁c : ℕ := (p₀ + (ac : ℤ) * (k_seg : ℤ)).toNat
        let d₂c : ℕ := (q₀ + (ac : ℤ)).toNat
        have hPν_bihom : IsBihomogeneous (cartierRepPoly c ν) d₁c d₂c := by
          dsimp only [cartierRepPoly]
          split_ifs with h
          · exact bihomComponent_isBihomogeneous _ _ _
          · exact absurd hc_nn h
        let k_pad : ℕ := ac + d₁c + d₂c
        let ax_new : ℕ := e + t + k_pad + ay
        have hnn_x : 0 ≤ (a - p₀) + ((ax_new : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ) ∧
            0 ≤ (b - q₀) + (ax_new : ℤ) * ((r : ℕ) + 1) := by
          have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
          have hd1c_eq : (d₁c : ℤ) = p₀ + (ac : ℤ) * (k_seg : ℤ) := Int.toNat_of_nonneg hc_nn.1
          have hd2c_eq : (d₂c : ℤ) = q₀ + (ac : ℤ) := Int.toNat_of_nonneg hc_nn.2
          have hax : (ax_new : ℤ) = (e : ℤ) + (t : ℤ) + (ac : ℤ) + (d₁c : ℤ) + (d₂c : ℤ) + (ay : ℤ) := by
            dsimp only [ax_new, k_pad]; push_cast; ring
          have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
          have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := Nat.cast_nonneg t
          have hac0 : (0 : ℤ) ≤ (ac : ℤ) := Nat.cast_nonneg ac
          have hd1c0 : (0 : ℤ) ≤ (d₁c : ℤ) := Nat.cast_nonneg d₁c
          have hd2c0 : (0 : ℤ) ≤ (d₂c : ℤ) := Nat.cast_nonneg d₂c
          have hrk : (1 : ℤ) ≤ ((r : ℤ) + 1) * (k_seg : ℤ) := by nlinarith
          have hbig1 : (d₁c : ℤ) ≤ ((e : ℤ) + (t : ℤ) + (ac : ℤ) + (d₁c : ℤ) + (d₂c : ℤ)) * (((r : ℤ) + 1) * (k_seg : ℤ)) := by
            nlinarith
          have hbig2 : (d₂c : ℤ) ≤ ((e : ℤ) + (t : ℤ) + (ac : ℤ) + (d₁c : ℤ) + (d₂c : ℤ)) * ((r : ℤ) + 1) := by
            nlinarith
          constructor
          · rw [hax]; nlinarith [hmy_nn.1, hc_nn.1, hd1c_eq, hbig1]
          · rw [hax]; nlinarith [hmy_nn.2, hc_nn.2, hd2c_eq, hbig2]
        let d₁x : ℕ := ((a - p₀) + ((ax_new : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ)).toNat
        let d₂x : ℕ := ((b - q₀) + (ax_new : ℤ) * ((r : ℕ) + 1)).toNat
        -- Multiply `u_ν^e * u_σ^t * Gy = A + P_ν * Q` by `prod_other^e * u_σ^k_pad * u_σ^ac`?
        -- Actually we want: `u_σ^(e + t + k_pad + ac) * Gy ≡ (prod_other^ac * P_ν) * Qx (mod P)`!
        -- Notice `u_σ^ac = u_ν^ac * prod_other^ac`, so multiplying by `prod_other^e * u_σ^k_pad * u_ν^ac` gives:
        -- `u_σ^(e + t + k_pad) * u_ν^ac * Gy ≡ (u_ν^ac * prod_other^e * u_σ^k_pad * Q) * P_ν`!
        -- Multiply by `prod_other^ac` too:
        -- `u_σ^(e + t + k_pad + ac) * Gy ≡ (prod_other^ac * P_ν) * (u_ν^ac * prod_other^e * u_σ^k_pad * Q)`!
        let Q_full : BihomRing N M_gen :=
          weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν ^ ac * prod_other ^ e * simplexProd ℂ σ ^ k_pad) * Q
        let Qx : BihomRing N M_gen := bihomComponent d₁x d₂x Q_full
        have hQx_bihom : IsBihomogeneous Qx d₁x d₂x := bihomComponent_isBihomogeneous d₁x d₂x Q_full
        -- Check bidegree of `u_σ^(e + t + k_pad + ac) * Gy_hom` equals `(d₁c + ac * r * k_seg + d₁x, d₂c + ac * r + d₂x)`:
        have hσ_hom : (simplexProd ℂ σ).IsHomogeneous (r + 1) := simplexProd_isHomogeneous ℂ σ
        have hother_hom : prod_other.IsHomogeneous r := by
          have h1 : prod_other.IsHomogeneous (∑ _i ∈ Finset.univ.erase (0 : Fin (r + 1)), (1 : ℕ)) :=
            MvPolynomial.IsHomogeneous.prod (Finset.univ.erase (0 : Fin (r + 1)))
              (fun i => (MvPolynomial.X (σ i) : PolyRing ℂ _))
              (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X ℂ (σ i))
          have hcard : (∑ _i ∈ Finset.univ.erase (0 : Fin (r + 1)), (1 : ℕ)) = r := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (r + 1))), Finset.card_fin]
            omega
          rwa [hcard] at h1
        have hother_ac_bihom : IsBihomogeneous (weightedSegreEmb N M_gen k_seg (prod_other ^ ac))
            (ac * r * k_seg) (ac * r) := by
          have h1 : (prod_other ^ ac).IsHomogeneous (ac * r) := by
            simpa [Nat.mul_comm] using hother_hom.pow ac
          exact weightedSegreEmb_isBihomogeneous h1
        have hprod_c_bihom : IsBihomogeneous
            (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν)
            (ac * r * k_seg + d₁c) (ac * r + d₂c) :=
          hother_ac_bihom.mul hPν_bihom
        have hdeg_match1 : (e + t + k_pad + ac) * (r + 1) * k_seg + d₁y = ac * r * k_seg + d₁c + d₁x := by
          have hd1c : (d₁c : ℤ) = p₀ + (ac : ℤ) * (k_seg : ℤ) := Int.toNat_of_nonneg hc_nn.1
          have hd1y : (d₁y : ℤ) = a + ((ay : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ) := Int.toNat_of_nonneg hmy_nn.1
          have hd1x : (d₁x : ℤ) = (a - p₀) + ((ax_new : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ) := Int.toNat_of_nonneg hnn_x.1
          have hZ : (((e + t + k_pad + ac) * (r + 1) * k_seg + d₁y : ℕ) : ℤ) =
              (((ac * r * k_seg + d₁c + d₁x : ℕ) : ℤ)) := by
            push_cast; rw [hd1c, hd1y, hd1x]; dsimp only [ax_new]; push_cast; ring
          exact_mod_cast hZ
        have hdeg_match2 : (e + t + k_pad + ac) * (r + 1) + d₂y = ac * r + d₂c + d₂x := by
          have hd2c : (d₂c : ℤ) = q₀ + (ac : ℤ) := Int.toNat_of_nonneg hc_nn.2
          have hd2y : (d₂y : ℤ) = b + (ay : ℤ) * ((r : ℕ) + 1) := Int.toNat_of_nonneg hmy_nn.2
          have hd2x : (d₂x : ℤ) = (b - q₀) + (ax_new : ℤ) * ((r : ℕ) + 1) := Int.toNat_of_nonneg hnn_x.2
          have hZ : (((e + t + k_pad + ac) * (r + 1) + d₂y : ℕ) : ℤ) =
              (((ac * r + d₂c + d₂x : ℕ) : ℤ)) := by
            push_cast; rw [hd2c, hd2y, hd2x]; dsimp only [ax_new]; push_cast; ring
          exact_mod_cast hZ
        have hcong_P : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom -
            (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Qx ∈ P := by
          have hGy_diff : Gy - Gy_hom ∈ P := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hGy, hGy_eq, sub_self]
          have hfull_mem : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom -
              (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full ∈ P := by
            have h1 : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy -
                (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full ∈ P := by
              have hA_eq : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ e *
                  (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t) * Gy) =
                  A + cartierRepPoly c ν * Q := hsum.symm
              have halg : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy -
                  (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full =
                  weightedSegreEmb N M_gen k_seg (prod_other ^ e * simplexProd ℂ σ ^ k_pad * simplexProd ℂ σ ^ ac) * A := by
                dsimp only [Q_full]
                have hpow_σ : simplexProd ℂ σ ^ (e + t + k_pad + ac) =
                    (MvPolynomial.X ν ^ e * simplexProd ℂ σ ^ t) *
                    (prod_other ^ e * simplexProd ℂ σ ^ k_pad * simplexProd ℂ σ ^ ac) := by
                  have : simplexProd ℂ σ ^ e = MvPolynomial.X ν ^ e * prod_other ^ e := by
                    rw [hprod_eq, mul_pow]
                  simp only [pow_add, this]; ring
                have hpow_ac : simplexProd ℂ σ ^ ac = MvPolynomial.X ν ^ ac * prod_other ^ ac := by
                  rw [hprod_eq, mul_pow]
                rw [hpow_σ, map_mul, map_mul, map_pow]
                have hmulA : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ e *
                    weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t) *
                    weightedSegreEmb N M_gen k_seg (prod_other ^ e * simplexProd ℂ σ ^ k_pad * simplexProd ℂ σ ^ ac) * Gy =
                    weightedSegreEmb N M_gen k_seg (prod_other ^ e * simplexProd ℂ σ ^ k_pad * simplexProd ℂ σ ^ ac) *
                      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ e *
                        (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ t) * Gy)) := by ring
                rw [hmulA, hA_eq, hpow_ac]
                simp only [map_mul]; ring
              rw [halg]
              exact P.mul_mem_left _ hA
            have h2 := P.sub_mem h1 (P.mul_mem_left
              (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac))) hGy_diff)
            have h3 : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy -
                (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full -
                weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * (Gy - Gy_hom) =
                weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom -
                (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full := by ring
            rwa [h3] at h2
          have hcomp := hP _ hfull_mem (ac * r * k_seg + d₁c + d₁x) (ac * r + d₂c + d₂x)
          have hsub_comp : bihomComponent (ac * r * k_seg + d₁c + d₁x) (ac * r + d₂c + d₂x)
              (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom -
               (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full) =
              bihomComponent (ac * r * k_seg + d₁c + d₁x) (ac * r + d₂c + d₂x)
                (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom) -
              bihomComponent (ac * r * k_seg + d₁c + d₁x) (ac * r + d₂c + d₂x)
                ((weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν) * Q_full) :=
            map_sub (bihomComponentLM N M_gen _ _) _ _
          rw [hsub_comp] at hcomp
          have hL_bihom : IsBihomogeneous
              (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac)) * Gy_hom)
              (ac * r * k_seg + d₁c + d₁x) (ac * r + d₂c + d₂x) := by
            rw [← hdeg_match1, ← hdeg_match2]
            have h1 : (simplexProd ℂ σ ^ (e + t + k_pad + ac)).IsHomogeneous ((e + t + k_pad + ac) * (r + 1)) := by
              simpa [Nat.mul_comm] using hσ_hom.pow (e + t + k_pad + ac)
            exact (weightedSegreEmb_isBihomogeneous h1).mul (bihomComponent_isBihomogeneous d₁y d₂y Gy)
          rw [bihomComponent_of_isBihomogeneous hL_bihom,
            bihomComponent_mul_of_isBihomogeneous hprod_c_bihom Q_full] at hcomp
          simp only [and_self, ↓reduceIte] at hcomp
          simp only [Nat.le_add_right, and_self, ↓reduceIte, Nat.add_sub_cancel_left] at hcomp
          exact hcomp
        -- Build `x ∈ LocDegZero (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ` from `Qx / u_σ^ax_new`!
        let mx : (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)).carrier :=
          ⟨Ideal.Quotient.mk P Qx, fun i j hne => by
            rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hQx_bihom] at hne
            split_ifs at hne with heq
            · refine ⟨(ax_new : ℤ) * ((r : ℕ) + 1), ?_, ?_⟩
              · rw [heq.1]; exact Int.toNat_of_nonneg hnn_x.1
              · rw [heq.2]; exact Int.toNat_of_nonneg hnn_x.2
            · exact absurd (map_zero _) hne⟩
        have hmx_piece : mx ∈ (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)).piece ((ax_new : ℤ) * ((r : ℕ) + 1)) := by
          change Ideal.Quotient.mk P Qx ∈
            bihomQuotPiece P hP ((a - p₀) + ((ax_new : ℤ) * ((r : ℕ) + 1)) * (k_seg : ℤ))
              ((b - q₀) + (ax_new : ℤ) * ((r : ℕ) + 1))
          have h1 := mk_mem_bihomQuotPiece (I := P) (hI := hP) hQx_bihom
          rwa [Int.toNat_of_nonneg hnn_x.1, Int.toNat_of_nonneg hnn_x.2] at h1
        let x : LocDegZero (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)) σ :=
          ⟨LocalizedModule.mk mx (simplexPow ℂ σ ax_new), ⟨ax_new, mx, hmx_piece, rfl⟩⟩
        refine ⟨x, ?_⟩
        apply LocDegZero.ext
        change LocDegZero.mapLoc _ σ (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x).val = y.val
        rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ _ x ac ax_new _ mx hxc rfl,
          LocDegZero.mapLoc_mk, hyy, LocalizedModule.mk_eq]
        refine ⟨1, Subtype.ext ?_⟩
        change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) *
              ((Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (prod_other ^ ac)) * (cartierRepMod c ν).1) *
                Ideal.Quotient.mk P Qx)) =
          Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax_new))) * my.1)
        rw [← cartierRepPoly_mk c ν, ← hGy_eq, map_one, map_one, one_mul, one_mul]
        have hpow_eq : ac + ax_new = ay + (e + t + k_pad + ac) := by dsimp only [ax_new]; omega
        have hR : Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax_new))) *
            Ideal.Quotient.mk P Gy_hom =
            Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) *
              (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac))) *
                Ideal.Quotient.mk P Gy_hom) := by
          rw [hpow_eq, pow_add, map_mul, map_mul, mul_assoc]
        rw [hR]
        have hEq2 : Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (prod_other ^ ac)) *
            Ideal.Quotient.mk P (cartierRepPoly c ν) * Ideal.Quotient.mk P Qx =
            Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t + k_pad + ac))) *
              Ideal.Quotient.mk P Gy_hom := by
          rw [← map_mul, ← map_mul, ← map_mul, eq_comm, Ideal.Quotient.eq]
          exact hcong_P
        rw [hEq2]
      · -- `cartierRepPoly c ν = 0`, so `u_ν^e * u_σ^t * Gy ∈ P`, hence `y = 0`!
        have hPν0 : cartierRepPoly c ν = 0 := by
          dsimp only [cartierRepPoly]; split_ifs with h
          · exact absurd h hc_nn
          · rfl
        rw [hPν0, zero_mul, add_zero] at hsum
        refine ⟨0, ?_⟩
        rw [map_zero]
        apply LocDegZero.ext
        rw [show (0 : LocDegZero (bihomSliceModule P hP k_seg a b) σ).val = LocalizedModule.mk 0 1 from
          (LocalizedModule.zero_mk 1).symm, hyy, LocalizedModule.mk_eq]
        refine ⟨simplexPow ℂ σ (e + t), Subtype.ext ?_⟩
        change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t))) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) * 0) =
          Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (e + t))) *
            (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * my.1)
        rw [mul_zero, mul_zero, map_one, map_one, one_mul, ← hGy, ← map_mul, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        have hpow : simplexProd ℂ σ ^ (e + t) = prod_other ^ e * (MvPolynomial.X ν ^ e * simplexProd ℂ σ ^ t) := by
          rw [pow_add, hprod_eq, mul_pow]; ring
        rw [hpow, map_mul, map_mul, map_pow, map_pow, mul_assoc, mul_assoc, ← hsum]
        exact P.mul_mem_left _ hA
    · -- `my.1 = 0`, so `y = 0`!
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply LocDegZero.ext
      rw [show (0 : LocDegZero (bihomSliceModule P hP k_seg a b) σ).val = LocalizedModule.mk 0 1 from
        (LocalizedModule.zero_mk 1).symm, hyy, LocalizedModule.mk_eq]
      refine ⟨1, Subtype.ext ?_⟩
      change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
          (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ay)) * 0) =
        Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
          (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * my.1)
      rw [hmy_piece.2 hmy_nn]; simp
  · rintro ⟨x, rfl⟩
    rcases x.prop with ⟨ax, mx, _, hxx⟩
    rcases cartierDivIdeal_mem_of_local c ν (cartierRepPoly c ν)
      ⟨0, by simpa using Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩ with ⟨E, hE⟩
    apply LocDegZero.ext
    rw [show (0 : LocDegZero (bihomSliceModule J hJ k_seg a b) σ).val = LocalizedModule.mk 0 1 from
      (LocalizedModule.zero_mk 1).symm]
    let fcast := bihomSliceCast (I := P) (hI := hP) (k_seg := k_seg)
      (show p₀ + (a - p₀) = a by ring) (show q₀ + (b - q₀) = b by ring)
    change LocDegZero.mapLoc (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) σ
      (LocDegZero.mapLoc fcast σ (bihomLocMul hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ
        (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex ν))) x).val) =
      LocalizedModule.mk 0 1
    rw [bihomLocMul_mk hP k_seg p₀ q₀ (a - p₀) (b - q₀) σ
        (restrictVertexToSimplex σ 0 (c.1 (vertexSimplex ν))) x ac ax
        ((prod_other ^ ac) • cartierRepMod c ν) mx hxc hxx,
      LocDegZero.mapLoc_mk fcast σ,
      LocDegZero.mapLoc_mk (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) σ,
      LocalizedModule.mk_eq]
    refine ⟨simplexPow ℂ σ E, Subtype.ext ?_⟩
    rcases Ideal.Quotient.mk_surjective mx.1 with ⟨Gx, hGx⟩
    change Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ E)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg 1) *
          Ideal.Quotient.factor (le_cartierDivIdeal c)
            ((Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (prod_other ^ ac)) * (cartierRepMod c ν).1) * mx.1)) =
      Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ E)) *
        (Ideal.Quotient.mk J (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ (ac + ax))) * 0)
    rw [← cartierRepPoly_mk c ν, ← hGx]
    simp only [map_one, one_mul, mul_zero, ← map_mul, Ideal.Quotient.factor_mk]
    change Ideal.Quotient.mk J _ * Ideal.Quotient.mk J _ = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hpow : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ E) =
        weightedSegreEmb N M_gen k_seg (prod_other ^ E) *
          (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ E := by
      rw [hprod_eq, mul_pow, map_mul, map_pow]; ring
    rw [hpow]
    have hrearr : weightedSegreEmb N M_gen k_seg (prod_other ^ E) *
        weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ E *
        (weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * cartierRepPoly c ν * Gx) =
        (weightedSegreEmb N M_gen k_seg (prod_other ^ E) *
          weightedSegreEmb N M_gen k_seg (prod_other ^ ac) * Gx) *
        (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ^ E * cartierRepPoly c ν) := by ring
    rw [hrearr]
    exact J.mul_mem_left _ hE

/-- Surjectivity of `bihomInclQuotMap` on `LocDegZero` for any `I ≤ J`. -/
lemma locDegZero_bihomInclQuotMap_surjective {k_seg : ℕ}
    {I J : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J)
    (hIJ : I ≤ J) (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r) :
    Function.Surjective (LocDegZero.map (bihomInclQuotMap hI hJ hIJ k_seg a b) σ) := by
  apply locDegZero_map_surjective
  intro y
  rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
  let G_slice : BihomRing N M_gen :=
    ∑ i ∈ Finset.range (G.totalDegree + 1), ∑ j ∈ Finset.range (G.totalDegree + 1),
      if ∃ n : ℤ, (i : ℤ) = a + n * (k_seg : ℤ) ∧ (j : ℤ) = b + n
      then bihomComponent i j G else 0
  have hG_slice_mem : ∀ i j : ℕ, bihomQuotProj I hI i j (Ideal.Quotient.mk I G_slice) ≠ 0 →
      ∃ n : ℤ, (i : ℤ) = a + n * (k_seg : ℤ) ∧ (j : ℤ) = b + n := by
    intro i j hne
    rw [bihomQuotProj_mk] at hne
    dsimp only [G_slice] at hne
    rw [bihomComponent_sum] at hne
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by intro h0; exact hne (by rw [h0, map_zero]))
    rw [bihomComponent_sum] at hu
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    split_ifs at hv with hcond
    · rw [bihomComponent_bihomComponent] at hv
      split_ifs at hv with heq
      · rcases heq with ⟨rfl, rfl⟩; exact hcond
      · exact absurd rfl hv
    · rw [bihomComponent_zero] at hv; exact absurd rfl hv
  refine ⟨⟨Ideal.Quotient.mk I G_slice, hG_slice_mem⟩, Subtype.ext ?_⟩
  change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I G_slice) = y.1
  rw [Ideal.Quotient.factor_mk, ← hG, Ideal.Quotient.eq]
  have hdecomp : G_slice - G =
      ∑ i ∈ Finset.range (G.totalDegree + 1), ∑ j ∈ Finset.range (G.totalDegree + 1),
        ((if ∃ n : ℤ, (i : ℤ) = a + n * (k_seg : ℤ) ∧ (j : ℤ) = b + n
          then bihomComponent i j G else 0) - bihomComponent i j G) := by
    conv_lhs => rhs; rw [← sum_bihomComponent G]
    dsimp only [G_slice]
    simp only [← Finset.sum_sub_distrib]
  rw [hdecomp]
  refine Submodule.sum_mem J fun i _ => Submodule.sum_mem J fun j _ => ?_
  split_ifs with hcond
  · rw [sub_self]; exact J.zero_mem
  · rw [zero_sub]
    apply J.neg_mem
    by_contra hnot
    have hne : bihomQuotProj J hJ i j y.1 ≠ 0 := by
      rw [← hG, bihomQuotProj_mk, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hnot
    exact hcond (y.2 i j hne)

/-- **Cartier Divisor Čech Cochain Complex Short Exact Sequence (`cartierDiv_cechBoundedComplexSES`):**
Resolves Obstruction 1 completely (for ANY `(p₀, q₀) : ℤ × ℤ`, including negative `p₀` when `k₀_gen ≥ 2`)! -/
def cartierDiv_cechBoundedComplexSES {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P) (hPrime : P.IsPrime)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) (hc_ne : c ≠ 0)
    (a b : ℤ) :
    BoundedComplexSES
      (cechBoundedComplex (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)))
      (cechBoundedComplex (bihomSliceModule P hP k_seg a b))
      (cechBoundedComplex (bihomSliceModule (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) k_seg a b)) where
  f i := {
    toFun := fun ch σ => cartierMulLoc hP c a b σ (ch σ)
    map_add' := fun ch₁ ch₂ => by funext σ; exact map_add _ _ _
    map_smul' := fun k ch => by funext σ; exact map_smul (cartierMulLoc hP c a b σ) k (ch σ) }
  g i := cechMap (bihomInclQuotMap hP (cartierDivIdeal_isBihomogeneous c) (le_cartierDivIdeal c) k_seg a b) i.val
  f_inj i ch₁ ch₂ h := by
    funext σ
    exact cartierMulLoc_injective hP hPrime c hc_ne a b σ (congrFun h σ)
  g_surj i ch := by
    have hloc : ∀ σ, ∃ x, LocDegZero.map
        (bihomInclQuotMap hP (cartierDivIdeal_isBihomogeneous c) (le_cartierDivIdeal c) k_seg a b) σ x = ch σ :=
      fun σ => locDegZero_bihomInclQuotMap_surjective hP (cartierDivIdeal_isBihomogeneous c)
        (le_cartierDivIdeal c) a b σ (ch σ)
    choose x hx using hloc
    exact ⟨x, funext hx⟩
  exact i := by
    ext ch
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨ch', rfl⟩
      funext σ
      exact (cartierMulLoc_exact hk_seg hP c a b σ _).mpr ⟨ch' σ, rfl⟩
    · intro h0
      have hloc : ∀ σ, ∃ x, cartierMulLoc hP c a b σ x = ch σ :=
        fun σ => (cartierMulLoc_exact hk_seg hP c a b σ (ch σ)).mp (congrFun h0 σ)
      choose x hx using hloc
      exact ⟨x, funext hx⟩
  comm_f j := by
    apply LinearMap.ext; intro ch; funext σ
    change ∑ k : Fin (j.val + 2), ((-1 : ℂ) ^ (k : ℕ)) •
        LocDegZero.resMap _ σ k (cartierMulLoc hP c a b (face σ k) (ch (face σ k))) =
      cartierMulLoc hP c a b σ (∑ k : Fin (j.val + 2), ((-1 : ℂ) ^ (k : ℕ)) •
        LocDegZero.resMap _ σ k (ch (face σ k)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, cartierMulLoc_resMap]
  comm_g j := by
    apply LinearMap.ext; intro ch; funext σ
    have h := cechMap_cechDiff
      (bihomInclQuotMap hP (cartierDivIdeal_isBihomogeneous c) (le_cartierDivIdeal c) k_seg a b) j.val ch
    exact (congrFun h σ).symm

/-- **Exact Euler Characteristic Difference for `cartierDivIdeal c`:**
Works for ANY `(p₀, q₀) : ℤ × ℤ` (including `p₀ < 0`)! -/
theorem cartierDivIdeal_eulerChar_sub {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P) (hPrime : P.IsPrime)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) (hc_ne : c ≠ 0)
    (a b : ℤ) :
    bihomEulerChar hk_seg (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) a b =
      bihomEulerChar hk_seg P hP a b - bihomEulerChar hk_seg P hP (a - p₀) (b - q₀) := by
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule P hP k_seg (a - p₀) (b - q₀)).carrier :=
    bihomSliceModule_finite hk_seg P hP _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule P hP k_seg a b).carrier :=
    bihomSliceModule_finite hk_seg P hP _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) k_seg a b).carrier :=
    bihomSliceModule_finite hk_seg (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) _ _
  have hadd := eulerChar_projSubschemeComplex_add_of_ses
    (bihomSliceModule P hP k_seg (a - p₀) (b - q₀))
    (bihomSliceModule P hP k_seg a b)
    (bihomSliceModule (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c) k_seg a b)
    (cartierDiv_cechBoundedComplexSES hk_seg hP hPrime c hc_ne a b)
  change eulerChar (projSubschemeComplex _) = eulerChar (projSubschemeComplex _) - eulerChar (projSubschemeComplex _)
  omega

/-- Outside `V(cartierDivIdeal c)`, the global section `c` is nonvanishing! -/
lemma cartierDivIdeal_eval_ne_zero_of_not_mem {k_seg : ℕ}
    {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (x : BihomPoint P)
    (hx : ¬ ∀ G ∈ cartierDivIdeal c, MvPolynomial.eval (Sum.elim x.1.1 x.1.2) G = 0) :
    bihomCechH0Eval P hP k_seg p₀ q₀ c x ≠ 0 := by
  intro hc0
  apply hx
  intro G hG
  let h := bihomPoint_exists_segre_ne_zero k_seg x
  let ν := h.choose
  have hν : bihomSegreEval k_seg x (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  have hev := bihomLocEvalAt_mk hP k_seg p₀ q₀ x ν hν (c.1 (vertexSimplex ν))
    (cartierRepExp c ν) (cartierRepMod c ν) (cartierRepPoly c ν)
    (cartierRepPoly_mk c ν) (c.1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2
  change bihomLocEvalAt hP k_seg p₀ q₀ x ν hν (c.1 (vertexSimplex ν)) = 0 at hc0
  rw [hev, div_eq_zero_iff] at hc0
  have hPν0 : MvPolynomial.eval (Sum.elim x.1.1 x.1.2) (cartierRepPoly c ν) = 0 :=
    hc0.resolve_right (pow_ne_zero _ hν)
  rcases hG ν with ⟨e, he⟩
  rcases Submodule.mem_sup.mp he with ⟨A, hA, B, hB, hsum⟩
  rcases Ideal.mem_span_singleton.mp hB with ⟨Q, rfl⟩
  have h0 := congrArg (MvPolynomial.eval (Sum.elim x.1.1 x.1.2)) hsum
  rw [map_add, map_mul, x.2.2.2 A hA, hPν0, zero_mul, add_zero, map_mul, map_pow] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero e hν)

/-- Explicit `BoundedFDComplexSES` on finite-dimensional subcomplexes `(comap f UB, UB, map g UB)`. -/
private def mkSubcomplexFDSES {N' : ℕ} {A B C : BoundedComplex ℂ N'}
    (cses : BoundedComplexSES A B C)
    (UB : ∀ i : Fin (N' + 1), Submodule ℂ (B.obj i))
    [∀ i, Module.Finite ℂ (UB i)]
    [∀ i, Module.Finite ℂ (Submodule.comap (cses.f i) (UB i))]
    [∀ i, Module.Finite ℂ (Submodule.map (cses.g i) (UB i))]
    (hUB_closed : ∀ j : Fin N', Submodule.map (B.diff j) (UB j.castSucc) ≤ UB j.succ)
    (hUA_closed : ∀ j : Fin N', Submodule.map (A.diff j)
      (Submodule.comap (cses.f j.castSucc) (UB j.castSucc)) ≤ Submodule.comap (cses.f j.succ) (UB j.succ))
    (hUC_closed : ∀ j : Fin N', Submodule.map (C.diff j)
      (Submodule.map (cses.g j.castSucc) (UB j.castSucc)) ≤ Submodule.map (cses.g j.succ) (UB j.succ)) :
    BoundedFDComplexSES
      (subcomplexToFD A (fun t => Submodule.comap (cses.f t) (UB t)) hUA_closed)
      (subcomplexToFD B UB hUB_closed)
      (subcomplexToFD C (fun t => Submodule.map (cses.g t) (UB t)) hUC_closed) where
  f i := {
    toFun := fun x => ⟨cses.f i x.1, x.2⟩
    map_add' := fun x y => Subtype.ext (map_add (cses.f i) x.1 y.1)
    map_smul' := fun k x => Subtype.ext (map_smul (cses.f i) k x.1) }
  g i := {
    toFun := fun x => ⟨cses.g i x.1, Submodule.mem_map_of_mem x.2⟩
    map_add' := fun x y => Subtype.ext (map_add (cses.g i) x.1 y.1)
    map_smul' := fun k x => Subtype.ext (map_smul (cses.g i) k x.1) }
  f_inj i x y h := Subtype.ext (cses.f_inj i (congrArg Subtype.val h))
  g_surj i z := by
    rcases z.2 with ⟨b, hb, hgb⟩
    exact ⟨⟨b, hb⟩, Subtype.ext hgb⟩
  exact i := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, ha⟩
      apply Subtype.ext
      have h1 : cses.f i a.1 = x.1 := congrArg Subtype.val ha
      change cses.g i x.1 = 0
      rw [← h1]
      have hmem : cses.f i a.1 ∈ LinearMap.ker (cses.g i) := by
        rw [← cses.exact i]; exact ⟨a.1, rfl⟩
      exact hmem
    · intro h0
      have hx : x.1 ∈ LinearMap.range (cses.f i) := by
        rw [cses.exact i]; exact congrArg Subtype.val h0
      rcases hx with ⟨a, ha⟩
      exact ⟨⟨a, by change cses.f i a ∈ UB i; rw [ha]; exact x.2⟩, Subtype.ext ha⟩
  comm_f j := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact LinearMap.ext_iff.mp (cses.comm_f j) x.1
  comm_g j := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact LinearMap.ext_iff.mp (cses.comm_g j) x.1

/-- Global section surjectivity onto `cartierDivIdeal c` from `H¹(cartierDivIdeal c, (n+1)m L) = 0`!
Uses `cartierDiv_cechBoundedComplexSES`, `exists_fd_quasiIso_subcomplex_ses`,
`cohom_stabilizes_of_divisor_vanishing`, and `h0_eventually_surjects_divisor_of_h1_surjective`! -/
theorem cartierDiv_eventually_h0_surj {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    {P : Ideal (BihomRing N M_gen)} (hP : IsBihomogeneousIdeal P) (hPrime : P.IsPrime)
    {α β : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (c : CechH 0 (bihomSliceModule P hP k_seg ((m : ℤ) * α) ((m : ℤ) * β))) (hc_ne : c ≠ 0)
    (hJ_H1 : ∃ nJ : ℤ, ∀ n ≥ nJ,
      Subsingleton (CechH 1 (bihomSliceModule (cartierDivIdeal c) (cartierDivIdeal_isBihomogeneous c)
        k_seg (n * α) (n * β)))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁,
      Function.Surjective (cechHMap
        (bihomInclQuotMap hP (cartierDivIdeal_isBihomogeneous c) (le_cartierDivIdeal c) k_seg
          ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β)) 0) := by
  let J := cartierDivIdeal c
  let hJ := cartierDivIdeal_isBihomogeneous c
  -- For each `n : ℕ`, build the finite-dimensional LES maps `r n : H⁰(P, (n+1)m) → H⁰(J, (n+1)m)`,
  -- `δ n : H⁰(J, (n+1)m) → H¹(P, nm)`, `φ n : H¹(P, nm) → H¹(P, (n+1)m)` via `exists_fd_quasiIso_subcomplex_ses`!
  have hstep_les : ∀ n : ℕ,
      ∃ (δ : CechH 0 (bihomSliceModule J hJ k_seg ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β)) →ₗ[ℂ]
            CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)))
        (φ : CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)) →ₗ[ℂ]
            CechH 1 (bihomSliceModule P hP k_seg ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β))),
        LinearMap.range (cechHMap (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg
            ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β)) 0) = LinearMap.ker δ ∧
        LinearMap.range δ = LinearMap.ker φ ∧
        (Subsingleton (CechH 1 (bihomSliceModule J hJ k_seg ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β))) →
          Function.Surjective φ) := by
    intro n
    let a : ℤ := (((n + 1) * m : ℕ) : ℤ) * α
    let b : ℤ := (((n + 1) * m : ℕ) : ℤ) * β
    have ha_sub : a - (m : ℤ) * α = ((n * m : ℕ) : ℤ) * α := by dsimp only [a]; push_cast; ring
    have hb_sub : b - (m : ℤ) * β = ((n * m : ℕ) : ℤ) * β := by dsimp only [b]; push_cast; ring
    let M_A := bihomSliceModule P hP k_seg (a - (m : ℤ) * α) (b - (m : ℤ) * β)
    let M_B := bihomSliceModule P hP k_seg a b
    let M_C := bihomSliceModule J hJ k_seg a b
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_A.carrier :=
      bihomSliceModule_finite hk_seg P hP _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_B.carrier :=
      bihomSliceModule_finite hk_seg P hP _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_C.carrier :=
      bihomSliceModule_finite hk_seg J hJ _ _
    have : ∀ i, Module.Finite ℂ (bcCohom (cechBoundedComplex M_A) i) := fun i =>
      Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_A i).symm
    have : ∀ i, Module.Finite ℂ (bcCohom (cechBoundedComplex M_B) i) := fun i =>
      Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_B i).symm
    have : ∀ i, Module.Finite ℂ (bcCohom (cechBoundedComplex M_C) i) := fun i =>
      Module.Finite.equiv (cechBoundedComplex_cohom_equiv M_C i).symm
    let cses := cartierDiv_cechBoundedComplexSES hk_seg hP hPrime c hc_ne a b
    rcases exists_fd_quasiIso_subcomplex_ses cses with
      ⟨UB, hUB_fin, hUB_closed, hUA_fin, hUC_fin, hUA_closed, hUC_closed,
        _, hA_bij, hB_bij, hC_bij⟩
    let ses_fd := mkSubcomplexFDSES cses UB hUB_closed hUA_closed hUC_closed
    let eCast1 : CechH 1 M_A ≃ₗ[ℂ]
        CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)) :=
      cechHEquivOfIso (bihomSliceCast ha_sub hb_sub) (bihomSliceCast ha_sub.symm hb_sub.symm)
        (fun x => Subtype.ext rfl) (fun x => Subtype.ext rfl) 1
    let UA := fun t => Submodule.comap (cses.f t) (UB t)
    let UC := fun t => Submodule.map (cses.g t) (UB t)
    let eA1 : cohom (subcomplexToFD (cechBoundedComplex M_A) UA hUA_closed) (finOne hN') ≃ₗ[ℂ]
        CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)) :=
      ((LinearEquiv.ofBijective _ (hA_bij (finOne hN'))).trans
        (cechBoundedComplex_cohom_equiv M_A (finOne hN'))).trans eCast1
    let eB0 : cohom (subcomplexToFD (cechBoundedComplex M_B) UB hUB_closed) (finZero hN') ≃ₗ[ℂ]
        CechH 0 M_B :=
      (LinearEquiv.ofBijective _ (hB_bij (finZero hN'))).trans
        (cechBoundedComplex_cohom_equiv M_B (finZero hN'))
    let eB1 : cohom (subcomplexToFD (cechBoundedComplex M_B) UB hUB_closed) (finOne hN') ≃ₗ[ℂ]
        CechH 1 M_B :=
      (LinearEquiv.ofBijective _ (hB_bij (finOne hN'))).trans
        (cechBoundedComplex_cohom_equiv M_B (finOne hN'))
    let eC0 : cohom (subcomplexToFD (cechBoundedComplex M_C) UC hUC_closed) (finZero hN') ≃ₗ[ℂ]
        CechH 0 M_C :=
      (LinearEquiv.ofBijective _ (hC_bij (finZero hN'))).trans
        (cechBoundedComplex_cohom_equiv M_C (finZero hN'))
    let eC1 : cohom (subcomplexToFD (cechBoundedComplex M_C) UC hUC_closed) (finOne hN') ≃ₗ[ℂ]
        CechH 1 M_C :=
      (LinearEquiv.ofBijective _ (hC_bij (finOne hN'))).trans
        (cechBoundedComplex_cohom_equiv M_C (finOne hN'))
    -- Check that `eC0 ∘ cohomMapG ses_fd 0 ∘ eB0.symm = cechHMap (bihomInclQuotMap ...) 0`!
    have hg0_fwd : ∀ x : cohom (subcomplexToFD (cechBoundedComplex M_B) UB hUB_closed) (finZero hN'),
        eC0 (cohomMapG ses_fd (finZero hN') x) =
          cechHMap (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) 0 (eB0 x) := by
      intro x
      induction x using cohom_ind with
      | h b_coc =>
        apply Subtype.ext
        change cses.g (finZero hN') b_coc.1.1 =
          cechMap (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) 0 b_coc.1.1
        rfl
    have hg0_eq : (eC0.toLinearMap.comp (cohomMapG ses_fd (finZero hN'))).comp eB0.symm.toLinearMap =
        cechHMap (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg a b) 0 := by
      apply LinearMap.ext; intro y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hg0_fwd, eB0.apply_symm_apply]
    let δ : CechH 0 M_C →ₗ[ℂ] CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)) :=
      (eA1.toLinearMap.comp (connectingHom0 ses_fd hN')).comp eC0.symm.toLinearMap
    let φ : CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)) →ₗ[ℂ]
        CechH 1 M_B :=
      (eB1.toLinearMap.comp (cohomMapF ses_fd (finOne hN'))).comp eA1.symm.toLinearMap
    refine ⟨δ, φ, ?_, ?_, ?_⟩
    · rw [← hg0_eq]
      ext z
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, δ]
      constructor
      · rintro ⟨w, rfl⟩
        have hmem : cohomMapG ses_fd (finZero hN') (eB0.symm w) ∈ LinearMap.ker (connectingHom0 ses_fd hN') := by
          rw [← cohom_exact_at_C0 ses_fd hN']; exact ⟨eB0.symm w, rfl⟩
        rw [eC0.symm_apply_apply, show connectingHom0 ses_fd hN' (cohomMapG ses_fd (finZero hN') (eB0.symm w)) = 0 from hmem,
          map_zero]
      · intro h0
        have hker : eC0.symm z ∈ LinearMap.ker (connectingHom0 ses_fd hN') :=
          eA1.injective (by simpa using h0)
        rw [← cohom_exact_at_C0 ses_fd hN'] at hker
        rcases hker with ⟨w, hw⟩
        exact ⟨eB0 w, by rw [eB0.symm_apply_apply, hw, eC0.apply_symm_apply]⟩
    · ext z
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, δ, φ]
      constructor
      · rintro ⟨w, rfl⟩
        rw [eA1.symm_apply_apply]
        have hmem : connectingHom0 ses_fd hN' (eC0.symm w) ∈ LinearMap.ker (cohomMapF ses_fd (finOne hN')) := by
          rw [← cohom_exact_at_A1 ses_fd hN']; exact ⟨eC0.symm w, rfl⟩
        rw [show cohomMapF ses_fd (finOne hN') (connectingHom0 ses_fd hN' (eC0.symm w)) = 0 from hmem, map_zero]
      · intro h0
        have hker : eA1.symm z ∈ LinearMap.ker (cohomMapF ses_fd (finOne hN')) :=
          eB1.injective (by simpa using h0)
        rw [← cohom_exact_at_A1 ses_fd hN'] at hker
        rcases hker with ⟨w, hw⟩
        exact ⟨eC0 w, by rw [eC0.symm_apply_apply, hw, eA1.apply_symm_apply]⟩
    · intro hsub y
      have hsub_C1 : Subsingleton (cohom (subcomplexToFD (cechBoundedComplex M_C) _ hUC_closed) (finOne hN')) :=
        eC1.toEquiv.subsingleton
      have hy_ker : eB1.symm y ∈ LinearMap.ker (cohomMapG ses_fd (finOne hN')) :=
        Subsingleton.elim _ 0
      rw [← cohom_exact_at_B ses_fd (finOne hN')] at hy_ker
      rcases hy_ker with ⟨w, hw⟩
      exact ⟨eA1 w, by
        dsimp only [φ]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
          eA1.symm_apply_apply, hw, eB1.apply_symm_apply]⟩
  choose δ φ hEx1 hEx2 hSurj using hstep_les
  rcases hJ_H1 with ⟨nJ, hnJ⟩
  have hfin_H1 : ∀ n : ℕ, Module.Finite ℂ
      (CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β))) := fun n => by
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)).carrier :=
      bihomSliceModule_finite hk_seg P hP _ _
    exact serre_finiteness _ 1
  rcases h0_eventually_surjects_divisor_of_h1_surjective
    (fun n => CechH 0 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)))
    (fun n => CechH 0 (bihomSliceModule J hJ k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)))
    (fun n => CechH 1 (bihomSliceModule P hP k_seg (((n * m : ℕ) : ℤ) * α) (((n * m : ℕ) : ℤ) * β)))
    (fun n => cechHMap (bihomInclQuotMap hP hJ (le_cartierDivIdeal c) k_seg
      ((((n + 1) * m : ℕ) : ℤ) * α) ((((n + 1) * m : ℕ) : ℤ) * β)) 0)
    δ φ hEx1 hEx2 nJ.toNat
    (fun n hn => hSurj n (hnJ ((((n + 1) * m : ℕ) : ℤ)) (by
      have h1 : nJ.toNat ≤ (n + 1) * m := by
        calc nJ.toNat ≤ n := hn
          _ ≤ n + 1 := Nat.le_succ n
          _ = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * m := Nat.mul_le_mul_left (n + 1) hm
      omega))) with ⟨n₁, _, hn₁⟩
  exact ⟨n₁, hn₁⟩

end CartierDivisorSES

/-! ### Section 3: General `H^{≥ 2}` Boundedness for Arbitrary `(α, β)` (Obstruction 3 Fix) -/

section GeneralHigherCohomBounded

variable {N M_gen : ℕ}

private lemma bihom_pow_nzd' {I : Ideal (BihomRing N M_gen)} {F : BihomRing N M_gen}
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I F * x = 0 → x = 0) :
    ∀ k : ℕ, ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I (F ^ k) * x = 0 → x = 0
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [pow_succ, map_mul, mul_assoc] at hx
    exact hnzd x (bihom_pow_nzd' hnzd k (Ideal.Quotient.mk I F * x) hx)

private lemma bihom_mul_nzd' {I : Ideal (BihomRing N M_gen)} {F G : BihomRing N M_gen}
    (hF : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I F * x = 0 → x = 0)
    (hG : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I G * x = 0 → x = 0) :
    ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I (F * G) * x = 0 → x = 0 := by
  intro x hx
  rw [map_mul, mul_assoc] at hx
  exact hG x (hF _ hx)

private lemma finrank_cechH_le_of_subsingleton_pred' {N' : ℕ}
    {M' M M'' : GradedSModule ℂ N'}
    [Module.Finite (PolyRing ℂ N') M'.carrier]
    [Module.Finite (PolyRing ℂ N') M.carrier]
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q' : ℕ) (hsub : Subsingleton (CechH q' M'')) :
    Module.finrank ℂ (CechH (q' + 1) M') ≤ Module.finrank ℂ (CechH (q' + 1) M) := by
  have : Module.Finite ℂ (CechH (q' + 1) M') := serre_finiteness M' (q' + 1)
  have : Module.Finite ℂ (CechH (q' + 1) M) := serre_finiteness M (q' + 1)
  have hinj : Function.Injective (cechHMap f (q' + 1)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [← cechH_exact_at_sub f g hf hg hexact q'] at hx
    rcases hx with ⟨y, hy⟩
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hy.symm
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma finrank_cechH_le_of_subsingleton_quot' {N' : ℕ}
    {M' M M'' : GradedSModule ℂ N'}
    [Module.Finite (PolyRing ℂ N') M'.carrier]
    [Module.Finite (PolyRing ℂ N') M.carrier]
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ m : M.carrier, g m = 0 ↔ ∃ m' : M'.carrier, f m' = m)
    (q : ℕ) (hsub : Subsingleton (CechH q M'')) :
    Module.finrank ℂ (CechH q M) ≤ Module.finrank ℂ (CechH q M') := by
  have : Module.Finite ℂ (CechH q M') := serre_finiteness M' q
  have : Module.Finite ℂ (CechH q M) := serre_finiteness M q
  have hsurj : Function.Surjective (cechHMap f q) := by
    intro y
    have hy : y ∈ LinearMap.ker (cechHMap g q) := Subsingleton.elim (cechHMap g q y) 0
    rw [← cechH_exact_at_mid f g hf hg hexact q] at hy
    exact hy
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Helper: cutting `I` by `L_X ^ a * L_Y ^ b` (where `L_X, L_Y` are `(1, 0)` and `(0, 1)`
non-zerodivisors mod `I`) drops `projDim` by at least 1 whenever the saturated cut is proper! -/
lemma projDim_comap_cut_LX_LY_le {k_seg d a b : ℕ} (hk_seg : 1 ≤ k_seg)
    {I : Ideal (BihomRing N M_gen)} (hI : IsBihomogeneousIdeal I)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I ≠ ⊤)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I) = d + 1)
    {L_X L_Y : BihomRing N M_gen}
    (hLX_bihom : IsBihomogeneous L_X 1 0) (hLY_bihom : IsBihomogeneous L_Y 0 1)
    (hLX_nzd : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I L_X * x = 0 → x = 0)
    (hLY_nzd : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I L_Y * x = 0 → x = 0)
    (hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b})) ≠ ⊤) :
    projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b}))) ≤ d := by
  let F := L_X ^ a * L_Y ^ b
  have hF_bihom : IsBihomogeneous F a b := by
    simpa [Nat.mul_one, Nat.mul_zero] using (hLX_bihom.pow a).mul (hLY_bihom.pow b)
  let J₀ := I ⊔ Ideal.span {F}
  let J := bihomSatIdeal k_seg J₀
  have hJ : IsBihomogeneousIdeal J :=
    bihomSatIdeal_isBihomogeneousIdeal k_seg J₀ (isBihomogeneousIdeal_sup_span_singleton I hI hF_bihom)
  let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I
  let J_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J
  have hs_bihom : IsBihomogeneous (L_X ^ k_seg * L_Y) (1 * k_seg) 1 := by
    simpa [Nat.mul_one, Nat.mul_zero, one_mul] using (hLX_bihom.pow k_seg).mul hLY_bihom
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hs_bihom with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let P_s : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    MvPolynomial.rename (weightedSegreEquiv N M_gen k_seg).symm Q₀
  have hPs_hom : P_s.IsHomogeneous 1 := by
    dsimp only [P_s]; rw [Q₀.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum; intro γ hγ
    rw [MvPolynomial.rename_monomial]; apply MvPolynomial.isHomogeneous_monomial
    have hγ1 : (γ.sum fun _ k => k) = 1 := by
      have h1 := hQ₀_hom (MvPolynomial.mem_support_iff.mp hγ); simpa [Finsupp.weight_apply] using h1
    change ((Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg).symm γ).sum fun _ k => k) = 1
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact hγ1
  have hφPs : weightedSegreEmb N M_gen k_seg P_s = L_X ^ k_seg * L_Y := by
    dsimp only [weightedSegreEmb, P_s]; rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
    have hid : (weightedSegreEquiv N M_gen k_seg) ∘ (weightedSegreEquiv N M_gen k_seg).symm = id := by
      funext z; simp
    rw [hid, MvPolynomial.rename_id]; exact hQ₀_eq
  have hPs_nzd : ∀ x : PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ I_proj, P_s • x = 0 → x = 0 := by
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨A, rfl⟩
    change Ideal.Quotient.mk I_proj (P_s * A) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    change weightedSegreEmb N M_gen k_seg (P_s * A) ∈ I at hx
    rw [map_mul, hφPs] at hx
    have hmul0 : Ideal.Quotient.mk I (L_X ^ k_seg * L_Y) *
        Ideal.Quotient.mk I (weightedSegreEmb N M_gen k_seg A) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx
    have h0 := bihom_mul_nzd' (bihom_pow_nzd' hLX_nzd k_seg) hLY_nzd _ hmul0
    change weightedSegreEmb N M_gen k_seg A ∈ I
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
  have hdrop : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat + 1 =
      (irrelQuotIdeal I_proj).height.toNat :=
    height_irrelQuotIdeal_sup_span_singleton
      (isGradedSubmodule_comap_weightedSegreEmb I hI k_seg) hProper le_rfl hPs_hom hPs_nzd
  have hPs_pow_mem : P_s ^ (max a b) ∈ J_proj := by
    change weightedSegreEmb N M_gen k_seg (P_s ^ (max a b)) ∈ J
    apply le_bihomSatIdeal k_seg J₀; apply Ideal.mem_sup_right; rw [Ideal.mem_span_singleton]
    have h1 : a ≤ max a b * k_seg := by
      have hm : max a b * 1 ≤ max a b * k_seg := Nat.mul_le_mul_left _ hk_seg
      have ha : a ≤ max a b := le_max_left a b
      omega
    have h2 : b ≤ max a b := le_max_right a b
    refine ⟨L_X ^ (max a b * k_seg - a) * L_Y ^ (max a b - b), ?_⟩
    rw [map_pow, hφPs, mul_pow, ← pow_mul]
    dsimp only [F]
    have hmulX : L_X ^ (k_seg * max a b) = L_X ^ a * L_X ^ (max a b * k_seg - a) := by
      rw [← pow_add, mul_comm k_seg (max a b), Nat.add_sub_cancel' h1]
    have hmulY : L_Y ^ (max a b) = L_Y ^ b * L_Y ^ (max a b - b) := by
      rw [← pow_add, Nat.add_sub_cancel' h2]
    rw [hmulX, hmulY]; ring
  have hPs_le : I_proj ⊔ Ideal.span {P_s} ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    sup_le (homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb I hI k_seg) hProper)
      ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal le_rfl hPs_hom))
  have hJ_le : J_proj ≤ irrelIdeal (weightedSegreDim N M_gen k_seg) :=
    homogeneous_le_irrelIdeal (isGradedSubmodule_comap_weightedSegreEmb J hJ k_seg) hJ_proper
  have hht_le : (irrelQuotIdeal J_proj).height ≤ (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height := by
    apply height_irrelQuotIdeal_le_of_prime_le hPs_le hJ_le
    intro Q hQ hJQ
    refine sup_le (le_trans (Ideal.comap_mono (le_trans le_sup_left (le_bihomSatIdeal k_seg J₀))) hJQ) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact hQ.mem_of_pow_mem (max a b) (hJQ hPs_pow_mem)
  have hpoly_dim : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) =
      ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).IsPrime := (irrelQuotIdeal_isMaximal hPs_le).isPrime
  have hPs_fin : (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height ≠ ⊤ := by
    have hR_le : ringKrullDim (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ (I_proj ⊔ Ideal.span {P_s})) ≤
        ((weightedSegreDim N M_gen k_seg + 1 : ℕ) : WithBot ℕ∞) :=
      (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
    have hq_le := (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s}))).trans hR_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (WithBot.coe_le_coe.mp hq_le)
  have hJ_fin : (irrelQuotIdeal J_proj).height ≠ ⊤ := ne_top_of_le_ne_top hPs_fin hht_le
  have htoNat : (irrelQuotIdeal J_proj).height.toNat ≤
      (irrelQuotIdeal (I_proj ⊔ Ideal.span {P_s})).height.toNat := by
    rw [← ENat.natCast_toNat hJ_fin, ← ENat.natCast_toNat hPs_fin] at hht_le
    exact_mod_cast hht_le
  have hdimI : (irrelQuotIdeal I_proj).height.toNat - 1 = d + 1 := hdim
  change (irrelQuotIdeal J_proj).height.toNat - 1 ≤ d
  omega

/-- **General `H^{≥ 2}` Boundedness for Arbitrary `(α, β)` (`bivariate_general_higher_cohom_bounded_ge_two`):**
Resolves Obstruction 3 completely: for ANY `(α, β) : ℤ × ℤ` and ANY saturated `I` of dimension `d + 1`,
if every saturated `J ≥ I` of dimension `≤ d` has shift-arbitrary higher vanishing along `(α, β)`,
then `finrank ℂ (CechH q (I, n * α, n * β))` is uniformly bounded for all `n ≥ n₁` and `q ≥ 2`! -/
theorem bivariate_general_higher_cohom_bounded_ge_two {k_seg d : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (hSat : bihomSatIdeal k_seg I = I)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I ≠ ⊤)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I) = d + 1)
    (α β : ℤ)
    (hlower_van : ∀ (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J),
      I ≤ J → bihomSatIdeal k_seg J = J →
      Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J ≠ ⊤ →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) ≤ d →
      ∀ p q_deg : ℤ, ∃ n₁ : ℤ, ∀ n ≥ n₁, ∀ r : ℕ, 1 ≤ r →
        Subsingleton (CechH r (bihomSliceModule J hJ k_seg (p + n * α) (q_deg + n * β)))) :
    ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I hI k_seg (n * α) (n * β))) ≤ B := by
  rcases exists_bihom_nzd_10 hk_seg I with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk_seg I with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hSat] at hLX_nzd hLY_nzd
  let r₀ : ℕ := max 1 (max β.toNat α.toNat)
  have hr₀_ge_β : β ≤ (r₀ : ℤ) := by
    have : β.toNat ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hr₀_ge_α : α ≤ (r₀ : ℤ) * (k_seg : ℤ) := by
    have h1 : α.toNat ≤ r₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (r₀ : ℤ) ≤ (r₀ : ℤ) * (k_seg : ℤ) := by
      have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
      nlinarith
    omega
  let aA : ℕ := r₀ * k_seg
  let bA : ℕ := r₀
  let aB : ℕ := ((aA : ℤ) - α).toNat
  let bB : ℕ := ((bA : ℤ) - β).toNat
  have haB_eq : (aB : ℤ) = (aA : ℤ) - α := Int.toNat_of_nonneg (by dsimp only [aA]; push_cast; omega)
  have hbB_eq : (bB : ℤ) = (bA : ℤ) - β := Int.toNat_of_nonneg (by dsimp only [bA]; omega)
  let F_A : BihomRing N M_gen := L_X ^ aA * L_Y ^ bA
  let F_B : BihomRing N M_gen := L_X ^ aB * L_Y ^ bB
  have hFA_bihom : IsBihomogeneous F_A aA bA := by
    simpa [Nat.mul_one, Nat.mul_zero] using (hLX_bihom.pow aA).mul (hLY_bihom.pow bA)
  have hFB_bihom : IsBihomogeneous F_B aB bB := by
    simpa [Nat.mul_one, Nat.mul_zero] using (hLX_bihom.pow aB).mul (hLY_bihom.pow bB)
  have hFA_nzd := bihom_mul_nzd' (bihom_pow_nzd' hLX_nzd aA) (bihom_pow_nzd' hLY_nzd bA)
  have hFB_nzd := bihom_mul_nzd' (bihom_pow_nzd' hLX_nzd aB) (bihom_pow_nzd' hLY_nzd bB)
  let J_A0 := I ⊔ Ideal.span {F_A}
  let J_B0 := I ⊔ Ideal.span {F_B}
  have hJA0 : IsBihomogeneousIdeal J_A0 := isBihomogeneousIdeal_sup_span_singleton I hI hFA_bihom
  have hJB0 : IsBihomogeneousIdeal J_B0 := isBihomogeneousIdeal_sup_span_singleton I hI hFB_bihom
  let J_A := bihomSatIdeal k_seg J_A0
  let J_B := bihomSatIdeal k_seg J_B0
  have hJA : IsBihomogeneousIdeal J_A := bihomSatIdeal_isBihomogeneousIdeal k_seg J_A0 hJA0
  have hJB : IsBihomogeneousIdeal J_B := bihomSatIdeal_isBihomogeneousIdeal k_seg J_B0 hJB0
  have hvan_cut : ∀ (a b : ℕ) (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J),
      J = bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b}) →
      ∃ n_cut : ℤ, ∀ n ≥ n_cut, ∀ r : ℕ, 1 ≤ r →
        Subsingleton (CechH r (bihomSliceModule J hJ k_seg (((aA : ℤ) - α) + n * α) (((bA : ℤ) - β) + n * β))) := by
    intro a b J hJ hJeq
    subst hJeq
    by_cases htop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
        (bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b})) = ⊤
    · refine ⟨0, fun n _ r _ => ?_⟩
      have hsat_top : bihomSatIdeal k_seg (bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b})) = ⊤ := by
        rw [bihomSatIdeal_idem, Ideal.eq_top_iff_one]
        have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
            Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
              (bihomSatIdeal k_seg (I ⊔ Ideal.span {L_X ^ a * L_Y ^ b})) := by rw [htop]; trivial
        simpa using h1
      exact cechH_bihomSliceModule_subsingleton_of_sat_top k_seg _ hJ hsat_top _ _ r
    · exact hlower_van _ hJ (le_trans le_sup_left (le_bihomSatIdeal k_seg _))
        (bihomSatIdeal_idem k_seg _) htop
        (projDim_comap_cut_LX_LY_le hk_seg hI hProper hdim hLX_bihom hLY_bihom hLX_nzd hLY_nzd htop)
        ((aA : ℤ) - α) ((bA : ℤ) - β)
  rcases hvan_cut aA bA J_A hJA rfl with ⟨nA, hnA⟩
  rcases hvan_cut aB bB J_B hJB rfl with ⟨nB, hnB⟩
  let n₁ : ℤ := max nA nB
  let B : ℕ := Finset.univ.sup fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
    Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I hI k_seg (n₁ * α) (n₁ * β)))
  have hstep : ∀ (n : ℤ) (q : ℕ), n₁ < n → 2 ≤ q →
      Module.finrank ℂ (CechH q (bihomSliceModule I hI k_seg (n * α) (n * β))) ≤
      Module.finrank ℂ (CechH q (bihomSliceModule I hI k_seg ((n - 1) * α) ((n - 1) * β))) := by
    intro n q hn hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    let p_mid : ℤ := ((aA : ℤ) - α) + n * α
    let q_mid : ℤ := ((bA : ℤ) - β) + n * β
    have hsubB : Subsingleton (CechH q' (bihomSliceModule J_B hJB k_seg p_mid q_mid)) :=
      hnB n (le_trans (le_max_right _ _) (le_of_lt hn)) q' (by omega)
    have hsubA : Subsingleton (CechH (q' + 1) (bihomSliceModule J_A hJA k_seg p_mid q_mid)) :=
      hnA n (le_trans (le_max_left _ _) (le_of_lt hn)) (q' + 1) (by omega)
    have hsubB0 : Subsingleton (CechH q' (bihomSliceModule J_B0 hJB0 k_seg p_mid q_mid)) :=
      (bihomSatCechHEquiv k_seg J_B0 hJB0 p_mid q_mid q').toEquiv.subsingleton
    have hsubA0 : Subsingleton (CechH (q' + 1) (bihomSliceModule J_A0 hJA0 k_seg p_mid q_mid)) :=
      (bihomSatCechHEquiv k_seg J_A0 hJA0 p_mid q_mid (q' + 1)).toEquiv.subsingleton
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I hI k_seg (p_mid - (aB : ℤ)) (q_mid - (bB : ℤ))).carrier :=
      bihomSliceModule_finite hk_seg I hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I hI k_seg (p_mid - (aA : ℤ)) (q_mid - (bA : ℤ))).carrier :=
      bihomSliceModule_finite hk_seg I hI _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I hI k_seg p_mid q_mid).carrier :=
      bihomSliceModule_finite hk_seg I hI _ _
    have hle1 := finrank_cechH_le_of_subsingleton_pred'
      (bihomMulF I hI k_seg aB bB F_B hFB_bihom p_mid q_mid)
      (bihomQuotMap I hI k_seg aB bB F_B hFB_bihom p_mid q_mid)
      (bihomMulF_injective I hI k_seg aB bB F_B hFB_bihom hFB_nzd p_mid q_mid)
      (bihomQuotMap_surjective I hI k_seg aB bB F_B hFB_bihom p_mid q_mid)
      (bihom_section_graded_exact I hI k_seg aB bB F_B hFB_bihom p_mid q_mid)
      q' hsubB0
    have hle2 := finrank_cechH_le_of_subsingleton_quot'
      (bihomMulF I hI k_seg aA bA F_A hFA_bihom p_mid q_mid)
      (bihomQuotMap I hI k_seg aA bA F_A hFA_bihom p_mid q_mid)
      (bihomMulF_injective I hI k_seg aA bA F_A hFA_bihom hFA_nzd p_mid q_mid)
      (bihomQuotMap_surjective I hI k_seg aA bA F_A hFA_bihom p_mid q_mid)
      (bihom_section_graded_exact I hI k_seg aA bA F_A hFA_bihom p_mid q_mid)
      (q' + 1) hsubA0
    have hpB : p_mid - (aB : ℤ) = n * α := by dsimp only [p_mid]; rw [haB_eq]; ring
    have hqB : q_mid - (bB : ℤ) = n * β := by dsimp only [q_mid]; rw [hbB_eq]; ring
    have hpA : p_mid - (aA : ℤ) = (n - 1) * α := by dsimp only [p_mid]; ring
    have hqA : q_mid - (bA : ℤ) = (n - 1) * β := by dsimp only [q_mid]; ring
    rw [hpB, hqB] at hle1
    rw [hpA, hqA] at hle2
    exact le_trans hle1 hle2
  have hmono : ∀ (k : ℕ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I hI k_seg ((n₁ + (k : ℤ)) * α) ((n₁ + (k : ℤ)) * β))) ≤ B := by
    intro k
    induction k with
    | zero =>
      intro q _
      have h0 : n₁ + ((0 : ℕ) : ℤ) = n₁ := by simp
      rw [h0]
      exact Finset.le_sup (f := fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I hI k_seg (n₁ * α) (n₁ * β))))
        (Finset.mem_univ q)
    | succ k ih =>
      intro q hq
      have h1 := hstep (n₁ + ((k + 1 : ℕ) : ℤ)) (q : ℕ) (by omega) hq
      have hsub1 : n₁ + ((k + 1 : ℕ) : ℤ) - 1 = n₁ + (k : ℤ) := by push_cast; ring
      rw [hsub1] at h1
      exact le_trans h1 (ih q hq)
  refine ⟨n₁, B, fun n hn q hq => ?_⟩
  have hkn : n₁ + ((n - n₁).toNat : ℤ) = n := by omega
  have hres := hmono (n - n₁).toNat q hq
  rwa [hkn] at hres

end GeneralHigherCohomBounded

/-! ### Section 4: Serre Vanishing from Basepoint-Free `K L - H` (Obstruction 2 Fix) -/

section BpfSubSegreSerreVanishing

variable {N M_gen : ℕ}

/-- Every proper saturated bihomogeneous ideal `I` has a nonempty point set `BihomPoint I`
(by Hilbert's Nullstellensatz over `ℂ`). -/
lemma nonempty_bihomPoint_of_sat_ne_top {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M_gen)) (hSat : bihomSatIdeal k_seg I = I)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I ≠ ⊤) :
    Nonempty (BihomPoint I) := by
  by_contra hemp
  have hvan : ∀ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      ∃ e : ℕ, (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e ∈ I := by
    intro ν
    have hmem_rad : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro z hz
      by_contra hne
      let x : Fin (N + 1) → ℂ := fun i => z (Sum.inl i)
      let y : Fin (M_gen + 1) → ℂ := fun j => z (Sum.inr j)
      have hz_eq : z = Sum.elim x y := by ext (i | j) <;> rfl
      let αj := weightedSegreEquiv N M_gen k_seg ν
      have huν_eq : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
          (∏ i : Fin (N + 1), (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)) *
            MvPolynomial.X (Sum.inr αj.2) := by
        simp only [weightedSegreEmb, weightedSegreHom, xMonomial, αj, AlgHom.comp_apply,
          MvPolynomial.rename_X, MvPolynomial.aeval_X]
        congr 1
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [huν_eq, map_mul, map_prod, MvPolynomial.aeval_X] at hne
      have hy_ne : y ≠ 0 := by
        intro hy0
        have : z (Sum.inr αj.2) = 0 := congrFun hy0 αj.2
        rw [this, mul_zero] at hne
        exact hne rfl
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hex_pos : ∃ i₀ : Fin (N + 1), 1 ≤ αj.1.1 i₀ := by
          by_contra h0; push Not at h0
          have hsum : ∑ i : Fin (N + 1), αj.1.1 i = 0 :=
            Finset.sum_eq_zero fun i _ => by have := h0 i; omega
          have hdeg := αj.1.2
          rw [Finsupp.degree_eq_sum] at hdeg
          omega
        rcases hex_pos with ⟨i₀, hi₀⟩
        have hxi0 : z (Sum.inl i₀) = 0 := congrFun hx0 i₀
        have hprod0 : (∏ i : Fin (N + 1), (MvPolynomial.aeval z (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen)) ^ (αj.1.1 i)) = 0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), MvPolynomial.aeval_X, hxi0,
            zero_pow (by omega), zero_mul]
        simp only [map_pow] at hne
        rw [hprod0, zero_mul] at hne
        exact hne rfl
      apply hemp
      refine ⟨⟨(x, y), Function.ne_iff.mp hx_ne, Function.ne_iff.mp hy_ne, fun G hG => ?_⟩⟩
      rw [← hz_eq]
      simpa [MvPolynomial.aeval_eq_eval] using hz G hG
    exact hmem_rad
  choose e_fn he_fn using hvan
  let E : ℕ := Finset.univ.sup e_fn
  have h1_mem : (1 : BihomRing N M_gen) ∈ I := by
    rw [← hSat]
    refine ⟨E, fun ν => ?_⟩
    rw [mul_one]
    have hle : e_fn ν ≤ E := Finset.le_sup (Finset.mem_univ ν)
    rw [← Nat.add_sub_cancel' hle, pow_add]
    exact I.mul_mem_right _ (he_fn ν)
  apply hProper
  rw [Ideal.eq_top_iff_one]
  change weightedSegreEmb N M_gen k_seg (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈ I
  rw [map_one]
  exact h1_mem

/-- General finite basis extraction for a basepoint-free system in arbitrary bidegree `(pM, qM)`. -/
lemma bihom_bpf_finite_basis_general {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (hnonempty : Nonempty (BihomPoint I)) (pM qM : ℤ)
    (hbpf : ∀ xy : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg pM qM),
        bihomCechH0Eval I hI k_seg pM qM c xy ≠ 0) :
    ∃ (s : ℕ) (w : Fin (s + 1) → CechH 0 (bihomSliceModule I hI k_seg pM qM)),
      ∀ xy : BihomPoint I,
        ∃ a : Fin (s + 1), bihomCechH0Eval I hI k_seg pM qM (w a) xy ≠ 0 := by
  let M_mod := bihomSliceModule I hI k_seg pM qM
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_mod.carrier :=
    bihomSliceModule_finite hk_seg I hI pM qM
  have : Module.Finite ℂ (CechH 0 M_mod) := serre_finiteness M_mod 0
  have hpos : 0 < Module.finrank ℂ (CechH 0 M_mod) := by
    rcases hnonempty with ⟨xy₀⟩
    rcases hbpf xy₀ with ⟨c₀, hc₀⟩
    have hne : c₀ ≠ 0 := fun h0 => hc₀ (by rw [h0, map_zero]; rfl)
    exact Module.finrank_pos_iff.mpr ⟨⟨c₀, 0, hne⟩⟩
  let s : ℕ := Module.finrank ℂ (CechH 0 M_mod) - 1
  have hs : s + 1 = Module.finrank ℂ (CechH 0 M_mod) := Nat.sub_add_cancel hpos
  let b : Module.Basis (Fin (s + 1)) ℂ (CechH 0 M_mod) :=
    (Module.finBasis ℂ (CechH 0 M_mod)).reindex (finCongr hs.symm)
  refine ⟨s, fun a => b a, fun xy => ?_⟩
  rcases hbpf xy with ⟨c, hc⟩
  by_contra hall
  push Not at hall
  apply hc
  rw [← b.sum_repr c, map_sum]
  simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun l _ => by rw [hall l, mul_zero]

/-- **Nullstellensatz Partition of Unity on Each Chart `D_+(u_ν)` (`bihom_bpf_nullstellensatz`):**
If `w_0, ..., w_s ∈ CechH 0 (P, pM, qM)` have no common zeros on `BihomPoint P`, then on every
Segre chart `ν : Fin (N' + 1)`, there exists `e : ℕ` such that
`(weightedSegreEmb (X ν)) ^ e ∈ P ⊔ Ideal.span (Set.range fun a => cartierRepPoly (w a) ν)`! -/
lemma bihom_bpf_nullstellensatz {k_seg s : ℕ} (hk_seg : 1 ≤ k_seg)
    (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P)
    (pM qM : ℤ) (w : Fin (s + 1) → CechH 0 (bihomSliceModule P hP k_seg pM qM))
    (hncz : ∀ xy : BihomPoint P,
      ∃ a : Fin (s + 1), bihomCechH0Eval P hP k_seg pM qM (w a) xy ≠ 0)
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) :
    ∃ e : ℕ, (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ e ∈
      P ⊔ Ideal.span (Set.range fun a : Fin (s + 1) => cartierRepPoly (w a) ν) := by
  let A_ν : Ideal (BihomRing N M_gen) :=
    P ⊔ Ideal.span (Set.range fun a : Fin (s + 1) => cartierRepPoly (w a) ν)
  have hmem_rad : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∈ A_ν.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    by_contra hne
    let x : Fin (N + 1) → ℂ := fun i => z (Sum.inl i)
    let y : Fin (M_gen + 1) → ℂ := fun j => z (Sum.inr j)
    have hz_eq : z = Sum.elim x y := by ext (i | j) <;> rfl
    let αj := weightedSegreEquiv N M_gen k_seg ν
    have huν_eq : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
        (∏ i : Fin (N + 1), (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)) *
          MvPolynomial.X (Sum.inr αj.2) := by
      simp only [weightedSegreEmb, weightedSegreHom, xMonomial, αj, AlgHom.comp_apply,
        MvPolynomial.rename_X, MvPolynomial.aeval_X]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hne' := hne
    rw [huν_eq, map_mul, map_prod, MvPolynomial.aeval_X] at hne'
    have hy_ne : y ≠ 0 := by
      intro hy0; have : z (Sum.inr αj.2) = 0 := congrFun hy0 αj.2
      rw [this, mul_zero] at hne'; exact hne' rfl
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hex_pos : ∃ i₀ : Fin (N + 1), 1 ≤ αj.1.1 i₀ := by
        by_contra h0; push Not at h0
        have hsum : ∑ i : Fin (N + 1), αj.1.1 i = 0 :=
          Finset.sum_eq_zero fun i _ => by have := h0 i; omega
        have hdeg := αj.1.2; rw [Finsupp.degree_eq_sum] at hdeg; omega
      rcases hex_pos with ⟨i₀, hi₀⟩
      have hxi0 : z (Sum.inl i₀) = 0 := congrFun hx0 i₀
      have hprod0 : (∏ i : Fin (N + 1), (MvPolynomial.aeval z (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen)) ^ (αj.1.1 i)) = 0 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), MvPolynomial.aeval_X, hxi0,
          zero_pow (by omega), zero_mul]
      simp only [map_pow] at hne'; rw [hprod0, zero_mul] at hne'; exact hne' rfl
    let xy : BihomPoint P := ⟨(x, y), Function.ne_iff.mp hx_ne, Function.ne_iff.mp hy_ne, fun G hG => by
      rw [← hz_eq]; simpa [MvPolynomial.aeval_eq_eval] using hz G (Ideal.mem_sup_left hG)⟩
    rcases hncz xy with ⟨a, ha⟩
    have hν_xy : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0 := by
      change MvPolynomial.eval (Sum.elim x y) (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ≠ 0
      rw [← hz_eq]; simpa [MvPolynomial.aeval_eq_eval] using hne
    have hev_eq : bihomCechH0Eval P hP k_seg pM qM (w a) xy =
        bihomLocEvalAt hP k_seg pM qM xy ν hν_xy ((w a).1 (vertexSimplex ν)) := by
      -- Both evaluate the same 0-cocycle at `xy` on charts where `u_μ(xy) ≠ 0` and `u_ν(xy) ≠ 0`!
      let h := bihomPoint_exists_segre_ne_zero k_seg xy
      let μ := h.choose
      have hμ_xy : bihomSegreEval k_seg xy (MvPolynomial.X μ) ≠ 0 := h.choose_spec
      change bihomLocEvalAt hP k_seg pM qM xy μ hμ_xy ((w a).1 (vertexSimplex μ)) =
        bihomLocEvalAt hP k_seg pM qM xy ν hν_xy ((w a).1 (vertexSimplex ν))
      rw [bihomLocEvalAt_mk hP k_seg pM qM xy μ hμ_xy _ (cartierRepExp (w a) μ) (cartierRepMod (w a) μ)
          (cartierRepPoly (w a) μ) (cartierRepPoly_mk (w a) μ)
          ((w a).1 (vertexSimplex μ)).prop.choose_spec.choose_spec.2,
        bihomLocEvalAt_mk hP k_seg pM qM xy ν hν_xy _ (cartierRepExp (w a) ν) (cartierRepMod (w a) ν)
          (cartierRepPoly (w a) ν) (cartierRepPoly_mk (w a) ν)
          ((w a).1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2]
      rcases cartierRepPoly_cocycle (w a) μ ν with ⟨t, ht⟩
      have h0 := xy.2.2.2 _ ht
      simp only [map_mul, map_pow, map_sub] at h0
      have hprod_ne : (bihomSegreEval k_seg xy (MvPolynomial.X μ) *
          bihomSegreEval k_seg xy (MvPolynomial.X ν)) ^ t ≠ 0 :=
        pow_ne_zero t (mul_ne_zero hμ_xy hν_xy)
      have hdiff0 := (mul_eq_zero.mp h0).resolve_left hprod_ne
      have hcross : bihomSegreEval k_seg xy (MvPolynomial.X ν) ^ cartierRepExp (w a) ν *
          MvPolynomial.eval (Sum.elim x y) (cartierRepPoly (w a) μ) =
          bihomSegreEval k_seg xy (MvPolynomial.X μ) ^ cartierRepExp (w a) μ *
          MvPolynomial.eval (Sum.elim x y) (cartierRepPoly (w a) ν) :=
        sub_eq_zero.mp hdiff0
      rw [div_eq_div_iff (pow_ne_zero _ hμ_xy) (pow_ne_zero _ hν_xy)]
      linear_combination hcross
    rw [hev_eq, bihomLocEvalAt_mk hP k_seg pM qM xy ν hν_xy _ (cartierRepExp (w a) ν)
      (cartierRepMod (w a) ν) (cartierRepPoly (w a) ν) (cartierRepPoly_mk (w a) ν)
      ((w a).1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2] at ha
    have hPa0 : MvPolynomial.eval (Sum.elim x y) (cartierRepPoly (w a) ν) = 0 := by
      rw [← hz_eq]
      simpa [MvPolynomial.aeval_eq_eval] using hz _ (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))
    rw [hPa0, zero_div] at ha
    exact ha rfl
  exact hmem_rad

/-- Function field `Frac(BihomRing N M_gen ⧸ P)` for a prime ideal `P`. -/
abbrev FracP (P : Ideal (BihomRing N M_gen)) := FractionRing (BihomRing N M_gen ⧸ P)

/-- Canonical `ℂ`-algebra structure on `FracP P` via `ℂ → BihomRing → BihomRing ⧸ P → FracP P`. -/
def fracPMap (P : Ideal (BihomRing N M_gen)) [P.IsPrime] : BihomRing N M_gen →+* FracP P :=
  (algebraMap (BihomRing N M_gen ⧸ P) (FracP P)).comp (Ideal.Quotient.mk P)

lemma fracPMap_eq_zero_iff (P : Ideal (BihomRing N M_gen)) [P.IsPrime] (F : BihomRing N M_gen) :
    fracPMap P F = 0 ↔ F ∈ P := by
  have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  change algebraMap (BihomRing N M_gen ⧸ P) (FracP P) (Ideal.Quotient.mk P F) = 0 ↔ F ∈ P
  rw [← map_zero (algebraMap (BihomRing N M_gen ⧸ P) (FracP P)),
    (IsFractionRing.injective (BihomRing N M_gen ⧸ P) (FracP P)).eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

lemma algebraMap_bihomSlice_smul {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P)
    [P.IsPrime] {a b : ℤ} (f : PolyRing ℂ (weightedSegreDim N M_gen k_seg))
    (m : (bihomSliceModule P hP k_seg a b).carrier) :
    algebraMap (BihomRing N M_gen ⧸ P) (FracP P) (f • m).1 =
      fracPMap P (weightedSegreEmb N M_gen k_seg f) *
        algebraMap (BihomRing N M_gen ⧸ P) (FracP P) m.1 := by
  change algebraMap (BihomRing N M_gen ⧸ P) (FracP P)
      (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg f) * m.1) = _
  rw [map_mul]; rfl

lemma algebraMap_bihomSlice_add {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P)
    [P.IsPrime] {a b : ℤ} (m₁ m₂ : (bihomSliceModule P hP k_seg a b).carrier) :
    algebraMap (BihomRing N M_gen ⧸ P) (FracP P) (m₁ + m₂).1 =
      algebraMap (BihomRing N M_gen ⧸ P) (FracP P) m₁.1 +
        algebraMap (BihomRing N M_gen ⧸ P) (FracP P) m₂.1 := by
  change algebraMap (BihomRing N M_gen ⧸ P) (FracP P) (m₁.1 + m₂.1) = _
  rw [map_add]

/-- Embed `LocDegZero (bihomSliceModule P hP k_seg a b) σ` into `FracP P` (as `0` if `u_σ ∈ P`). -/
def locToFrac {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r) :
    LocDegZero (bihomSliceModule P hP k_seg a b) σ →ₗ[ℂ] FracP P :=
  letI : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  { toFun := fun x =>
      if weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ P then 0
      else
        let ax := x.prop.choose
        let mx := x.prop.choose_spec.choose
        algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mx.1 /
          (fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ ax
    map_add' := fun x y => by
      split_ifs with hu
      · simp
      · have hu_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
          fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
        set ax := x.prop.choose
        set mx := x.prop.choose_spec.choose
        have hx : x.val = LocalizedModule.mk mx (simplexPow ℂ σ ax) := x.prop.choose_spec.choose_spec.2
        set ay := y.prop.choose
        set my := y.prop.choose_spec.choose
        have hy : y.val = LocalizedModule.mk my (simplexPow ℂ σ ay) := y.prop.choose_spec.choose_spec.2
        set axy := (x + y).prop.choose
        set mxy := (x + y).prop.choose_spec.choose
        have hxy : (x + y).val = LocalizedModule.mk mxy (simplexPow ℂ σ axy) := (x + y).prop.choose_spec.choose_spec.2
        have hsum_val : (x + y).val =
            LocalizedModule.mk ((simplexProd ℂ σ ^ ay) • mx + (simplexProd ℂ σ ^ ax) • my)
              (simplexPow ℂ σ (ax + ay)) := by
          change x.val + y.val = _
          rw [hx, hy, LocalizedModule.mk_add_mk]
          congr 1; apply Subtype.ext; simp [simplexPow, pow_add]
        rcases LocalizedModule.mk_eq.mp (hxy.symm.trans hsum_val) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
        have hval := congrArg (fun z : (bihomSliceModule P hP k_seg a b).carrier =>
          algebraMap (BihomRing N M_gen ⧸ P) (FracP P) z.1) ht
        simp only [Submonoid.smul_def, simplexPow, algebraMap_bihomSlice_smul,
          algebraMap_bihomSlice_add, map_pow] at hval
        have hcancel := mul_left_cancel₀ (pow_ne_zero t hu_ne) hval
        rw [pow_add] at hcancel
        change algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mxy.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ axy =
          algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mx.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ ax +
          algebraMap (BihomRing N M_gen ⧸ P) (FracP P) my.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ ay
        rw [div_add_div _ _ (pow_ne_zero ax hu_ne) (pow_ne_zero ay hu_ne),
          div_eq_div_iff (pow_ne_zero axy hu_ne) (mul_ne_zero (pow_ne_zero ax hu_ne) (pow_ne_zero ay hu_ne))]
        linear_combination hcancel
    map_smul' := fun k x => by
      split_ifs with hu
      · simp
      · have hu_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
          fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
        set ax := x.prop.choose
        set mx := x.prop.choose_spec.choose
        have hx : x.val = LocalizedModule.mk mx (simplexPow ℂ σ ax) := x.prop.choose_spec.choose_spec.2
        set akx := (k • x).prop.choose
        set mkx := (k • x).prop.choose_spec.choose
        have hkx : (k • x).val = LocalizedModule.mk mkx (simplexPow ℂ σ akx) := (k • x).prop.choose_spec.choose_spec.2
        let ck : PolyRing ℂ (weightedSegreDim N M_gen k_seg) := MvPolynomial.C k
        have hkx_val : (k • x).val = LocalizedModule.mk (ck • mx) (simplexPow ℂ σ ax) := by
          change ck • x.val = _; rw [hx, LocalizedModule.smul'_mk]
        rcases LocalizedModule.mk_eq.mp (hkx.symm.trans hkx_val) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
        have hval := congrArg (fun z : (bihomSliceModule P hP k_seg a b).carrier =>
          algebraMap (BihomRing N M_gen ⧸ P) (FracP P) z.1) ht
        simp only [Submonoid.smul_def, simplexPow, algebraMap_bihomSlice_smul, map_pow] at hval
        have hcancel := mul_left_cancel₀ (pow_ne_zero t hu_ne) hval
        have hck_eq : weightedSegreEmb N M_gen k_seg ck = MvPolynomial.C k := by
          simp [ck, weightedSegreEmb, weightedSegreHom]
        rw [hck_eq] at hcancel
        dsimp only [RingHom.id_apply]
        change algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mkx.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ akx =
          k • (algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mx.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ ax)
        rw [Algebra.smul_def]
        change algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mkx.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ akx =
          fracPMap P (MvPolynomial.C k) * (algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mx.1 /
            fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ^ ax)
        rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero akx hu_ne) (pow_ne_zero ax hu_ne)]
        linear_combination hcancel }

lemma locToFrac_mk {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ P)
    (x : LocDegZero (bihomSliceModule P hP k_seg a b) σ)
    (ax : ℕ) (mx : (bihomSliceModule P hP k_seg a b).carrier)
    (hx : x.val = LocalizedModule.mk mx (simplexPow ℂ σ ax)) :
    locToFrac P hP a b σ x =
      algebraMap (BihomRing N M_gen ⧸ P) (FracP P) mx.1 /
        (fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ ax := by
  have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  have hu_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
    fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
  unfold locToFrac
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hu)]
  set ax' := x.prop.choose
  set mx' := x.prop.choose_spec.choose
  have hx' : x.val = LocalizedModule.mk mx' (simplexPow ℂ σ ax') := x.prop.choose_spec.choose_spec.2
  rcases LocalizedModule.mk_eq.mp (hx'.symm.trans hx) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
  have hval := congrArg (fun z : (bihomSliceModule P hP k_seg a b).carrier =>
    algebraMap (BihomRing N M_gen ⧸ P) (FracP P) z.1) ht
  simp only [Submonoid.smul_def, simplexPow, algebraMap_bihomSlice_smul, map_pow] at hval
  have hcancel := mul_left_cancel₀ (pow_ne_zero t hu_ne) hval
  rw [div_eq_div_iff (pow_ne_zero ax' hu_ne) (pow_ne_zero ax hu_ne)]
  linear_combination hcancel

lemma locToFrac_injective {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) r) :
    Function.Injective (locToFrac P hP a b σ) := by
  have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply LocDegZero.ext
  rw [show (0 : LocDegZero (bihomSliceModule P hP k_seg a b) σ).val = LocalizedModule.mk 0 1 from
    (LocalizedModule.zero_mk 1).symm]
  rcases x.prop with ⟨ax, mx, _, hxx⟩
  rw [hxx, LocalizedModule.mk_eq]
  by_cases hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ P
  · refine ⟨simplexPow ℂ σ 1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * mx.1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ 1)) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ax)) * 0)
    rw [pow_one, (Ideal.Quotient.eq_zero_iff_mem).mpr hu, zero_mul, mul_zero, zero_mul]
  · have hu_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
      fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
    rw [locToFrac_mk P hP a b σ hu x ax mx hxx, div_eq_zero_iff] at hx
    have hmx0 : mx.1 = 0 :=
      IsFractionRing.injective (BihomRing N M_gen ⧸ P) (FracP P)
        (by rw [map_zero]; exact hx.resolve_right (pow_ne_zero ax hu_ne))
    refine ⟨1, Subtype.ext ?_⟩
    change Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) * mx.1) =
      Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg 1) *
        (Ideal.Quotient.mk P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ ^ ax)) * 0)
    rw [hmx0]; simp

lemma locToFrac_resMap {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (a b : ℤ) {r : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) (r + 1)) (j : Fin (r + 2))
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ P)
    (x : LocDegZero (bihomSliceModule P hP k_seg a b) (face σ j)) :
    locToFrac P hP a b σ (LocDegZero.resMap (bihomSliceModule P hP k_seg a b) σ j x) =
      locToFrac P hP a b (face σ j) x := by
  have hprod_eq : simplexProd ℂ σ = (MvPolynomial.X (σ j) : PolyRing ℂ _) * simplexProd ℂ (face σ j) :=
    simplexProd_eq_X_mul_face ℂ σ j
  have hu_face : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j)) ∉ P := by
    intro hmem; apply hu; rw [hprod_eq, map_mul]; exact P.mul_mem_left _ hmem
  have hu_X : fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ j))) ≠ 0 := by
    intro h; apply hu; rw [hprod_eq, map_mul]
    exact P.mul_mem_right _ ((fracPMap_eq_zero_iff P _).mp h)
  have hu_f_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j))) ≠ 0 :=
    fun h => hu_face ((fracPMap_eq_zero_iff P _).mp h)
  rcases x.prop with ⟨ax, mx, _, hxx⟩
  have hres_val : (LocDegZero.resMap (bihomSliceModule P hP k_seg a b) σ j x).val =
      LocalizedModule.mk ((MvPolynomial.X (σ j) : PolyRing ℂ _) ^ ax • mx) (simplexPow ℂ σ ax) := by
    change LocDegZero.resLoc _ σ j x.val = _
    rw [hxx, LocDegZero.resLoc_mk]
  rw [locToFrac_mk P hP a b σ hu _ ax _ hres_val, locToFrac_mk P hP a b (face σ j) hu_face x ax mx hxx,
    algebraMap_bihomSlice_smul, hprod_eq]
  simp only [map_mul, map_pow, mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero ax hu_X)]

lemma exists_segre_not_mem {k_seg : ℕ} (P : Ideal (BihomRing N M_gen))
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤) :
    ∃ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P := by
  by_contra hall; push Not at hall
  apply hProper; rw [Ideal.eq_top_iff_one]
  change weightedSegreEmb N M_gen k_seg (1 : PolyRing ℂ _) ∈ P
  rw [map_one, ← hSat]; exact ⟨1, fun ν => by simpa using hall ν⟩

/-- Rational function value of a global section `c ∈ CechH 0 (P, p₀, q₀)` in `FracP P`. -/
def cechH0ToFrac {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) : FracP P :=
  let μ := (exists_segre_not_mem P hSat hProper).choose
  locToFrac P hP p₀ q₀ (vertexSimplex μ) (c.1 (vertexSimplex μ))

lemma cechH0ToFrac_eq_at {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀))
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P) :
    cechH0ToFrac P hP hSat hProper c =
      fracPMap P (cartierRepPoly c ν) /
        (fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν))) ^ (cartierRepExp c ν) := by
  have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  unfold cechH0ToFrac
  let μ := (exists_segre_not_mem P hSat hProper).choose
  have hμ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ) ∉ P :=
    (exists_segre_not_mem P hSat hProper).choose_spec
  have hμ_prod : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex μ)) ∉ P := by
    rwa [simplexProd_vertexSimplex]
  rw [locToFrac_mk P hP p₀ q₀ (vertexSimplex μ) hμ_prod (c.1 (vertexSimplex μ))
    (cartierRepExp c μ) (cartierRepMod c μ)
    (c.1 (vertexSimplex μ)).prop.choose_spec.choose_spec.2, simplexProd_vertexSimplex]
  rw [← cartierRepPoly_mk c μ]
  change fracPMap P (cartierRepPoly c μ) /
      fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ^ cartierRepExp c μ = _
  rcases cartierRepPoly_cocycle c μ ν with ⟨t, ht⟩
  have h0 : fracPMap P _ = 0 := (fracPMap_eq_zero_iff P _).mpr ht
  simp only [map_mul, map_pow, map_sub] at h0
  have hμ_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) ≠ 0 :=
    fun h => hμ ((fracPMap_eq_zero_iff P _).mp h)
  have hν_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ≠ 0 :=
    fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
  have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero t (mul_ne_zero hμ_ne hν_ne))
  rw [div_eq_div_iff (pow_ne_zero _ hμ_ne) (pow_ne_zero _ hν_ne)]
  linear_combination sub_eq_zero.mp hdiff0

lemma cechH0ToFrac_eq_zero_iff {k_seg : ℕ} (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    {p₀ q₀ : ℤ} (c : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) :
    cechH0ToFrac P hP hSat hProper c = 0 ↔ c = 0 := by
  have hex : ∃ ν : Fin (weightedSegreDim N M_gen k_seg + 1),
      weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P := by
    by_contra hall; push Not at hall
    apply hProper; rw [Ideal.eq_top_iff_one]
    change weightedSegreEmb N M_gen k_seg (1 : PolyRing ℂ _) ∈ P
    rw [map_one, ← hSat]; exact ⟨1, fun ν => by simpa using hall ν⟩
  rcases hex with ⟨ν, huν⟩
  rw [cechH0ToFrac_eq_at P hP hSat hProper c ν huν]
  have hu_ne : fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ≠ 0 :=
    fun h => huν ((fracPMap_eq_zero_iff P _).mp h)
  rw [div_eq_zero_iff]
  constructor
  · intro h
    have hPν : cartierRepPoly c ν ∈ P := (fracPMap_eq_zero_iff P _).mp (h.resolve_right (pow_ne_zero _ hu_ne))
    by_contra hc_ne
    exact cartierRepPoly_not_mem_of_u_not_mem (inferInstance : P.IsPrime) c hc_ne ν huν hPν
  · rintro rfl
    left
    rw [fracPMap_eq_zero_iff]
    have hmk : Ideal.Quotient.mk P (cartierRepPoly (0 : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)) ν) = 0 := by
      rw [cartierRepPoly_mk]
      have h0 : locToFrac P hP p₀ q₀ (vertexSimplex ν)
          ((0 : CechH 0 (bihomSliceModule P hP k_seg p₀ q₀)).1 (vertexSimplex ν)) = 0 := map_zero _
      have hν_prod : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex ν)) ∉ P := by
        rwa [simplexProd_vertexSimplex]
      rw [locToFrac_mk P hP p₀ q₀ (vertexSimplex ν) hν_prod _ (cartierRepExp (0 : CechH 0 _) ν)
        (cartierRepMod (0 : CechH 0 _) ν)
        ((0 : CechH 0 _).1 (vertexSimplex ν)).prop.choose_spec.choose_spec.2,
        simplexProd_vertexSimplex, div_eq_zero_iff] at h0
      have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
      exact IsFractionRing.injective (BihomRing N M_gen ⧸ P) (FracP P)
        (by rw [map_zero]; exact h0.resolve_right (pow_ne_zero _ hu_ne))
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk

/-- Explicit invertible monomial `trivMonomial ν p q` on chart `D_+(u_ν)`:
has bidegree `(p + d₀ * k_seg, q + d₀)` where `d₀ = (-p).toNat + (-q).toNat`, is not in `P` when
`u_ν ∉ P`, and divides a power of `u_ν` (so `trivMonomial ν p q / u_ν^d₀` is invertible in `LocDegZero`). -/
lemma exists_chart_triv_monomial {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (P : Ideal (BihomRing N M_gen)) [P.IsPrime]
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (_hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P)
    (p q : ℤ) :
    let d₀ : ℕ := (-p).toNat + (-q).toNat
    ∃ (H H_inv : BihomRing N M_gen) (d_inv : ℕ),
      IsBihomogeneous H (p + (d₀ : ℤ) * (k_seg : ℤ)).toNat (q + (d₀ : ℤ)).toNat ∧
      0 ≤ p + (d₀ : ℤ) * (k_seg : ℤ) ∧
      0 ≤ q + (d₀ : ℤ) ∧
      IsBihomogeneous H_inv (-p + (d_inv : ℤ) * (k_seg : ℤ)).toNat (-q + (d_inv : ℤ)).toNat ∧
      0 ≤ -p + (d_inv : ℤ) * (k_seg : ℤ) ∧
      0 ≤ -q + (d_inv : ℤ) ∧
      H * H_inv = (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ (d₀ + d_inv) := by
  intro d₀
  let αj := weightedSegreEquiv N M_gen k_seg ν
  have huν_eq : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) =
      (∏ i : Fin (N + 1), (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)) *
        MvPolynomial.X (Sum.inr αj.2) := by
    simp only [weightedSegreEmb, weightedSegreHom, xMonomial, αj, AlgHom.comp_apply,
      MvPolynomial.rename_X, MvPolynomial.aeval_X]
    congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hex_pos : ∃ i₀ : Fin (N + 1), 1 ≤ αj.1.1 i₀ := by
    by_contra h0; push Not at h0
    have hsum : ∑ i : Fin (N + 1), αj.1.1 i = 0 :=
      Finset.sum_eq_zero fun i _ => by have := h0 i; omega
    have hdeg := αj.1.2; rw [Finsupp.degree_eq_sum] at hdeg; omega
  rcases hex_pos with ⟨i₀, hi₀⟩
  let X₀ : BihomRing N M_gen := MvPolynomial.X (Sum.inl i₀)
  let Y₀ : BihomRing N M_gen := MvPolynomial.X (Sum.inr αj.2)
  let R₀ : BihomRing N M_gen :=
    X₀ ^ (αj.1.1 i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i)
  have hu_fact : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) = X₀ * R₀ * Y₀ := by
    rw [huν_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hpow : X₀ ^ (αj.1.1 i₀) = X₀ * X₀ ^ (αj.1.1 i₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi₀, pow_succ']
    dsimp only [R₀, X₀, Y₀]
    rw [hpow]; ring
  have hX₀ : IsBihomogeneous X₀ 1 0 := by
    intro e he; rw [MvPolynomial.coeff_X] at he
    split_ifs at he with heq
    · subst heq; exact ⟨by simp [xDeg, Finsupp.single_apply], by simp [yDeg]⟩
    · exact absurd rfl he
  have hY₀ : IsBihomogeneous Y₀ 0 1 := by
    intro e he; rw [MvPolynomial.coeff_X] at he
    split_ifs at he with heq
    · subst heq; exact ⟨by simp [xDeg], by simp [yDeg, Finsupp.single_apply]⟩
    · exact absurd rfl he
  have hR₀ : IsBihomogeneous R₀ (k_seg - 1) 0 := by
    have h1 : IsBihomogeneous (X₀ ^ (αj.1.1 i₀ - 1)) (αj.1.1 i₀ - 1) 0 := by
      simpa [Nat.mul_one, Nat.mul_zero] using hX₀.pow (αj.1.1 i₀ - 1)
    have h2 : IsBihomogeneous
        (∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i))
        (∑ i ∈ Finset.univ.erase i₀, αj.1.1 i) 0 := by
      have hprod : ∀ (S : Finset (Fin (N + 1))),
          IsBihomogeneous (∏ i ∈ S, (MvPolynomial.X (Sum.inl i) : BihomRing N M_gen) ^ (αj.1.1 i))
            (∑ i ∈ S, αj.1.1 i) 0 := by
        intro S; induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          intro e he
          have hsupp : e ∈ (1 : BihomRing N M_gen).support := MvPolynomial.mem_support_iff.mpr he
          have he0 : e = 0 := by
            rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hsupp
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsupp)
          subst he0; exact ⟨by simp [xDeg], by simp [yDeg]⟩
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hXa : IsBihomogeneous ((MvPolynomial.X (Sum.inl a) : BihomRing N M_gen) ^ (αj.1.1 a)) (αj.1.1 a) 0 := by
            have h1' : IsBihomogeneous (MvPolynomial.X (Sum.inl a) : BihomRing N M_gen) 1 0 := by
              intro e he; rw [MvPolynomial.coeff_X] at he
              split_ifs at he with heq
              · subst heq; exact ⟨by simp [xDeg, Finsupp.single_apply], by simp [yDeg]⟩
              · exact absurd rfl he
            simpa [Nat.mul_one, Nat.mul_zero] using h1'.pow (αj.1.1 a)
          simpa using hXa.mul ih
      exact hprod _
    have hsum : αj.1.1 i₀ - 1 + ∑ i ∈ Finset.univ.erase i₀, αj.1.1 i = k_seg - 1 := by
      have hdeg := αj.1.2
      rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hdeg
      omega
    simpa [hsum] using h1.mul h2
  -- Build `H` of bidegree `(p + d₀ k_seg, q + d₀)` and `H_inv` of bidegree `(-p + d_inv k_seg, -q + d_inv)`
  -- with `H * H_inv = u_ν ^ (d₀ + d_inv)`!
  -- Write `p = p⁺ - p⁻` and `q = q⁺ - q⁻` where `p⁺ = p.toNat, p⁻ = (-p).toNat, q⁺ = q.toNat, q⁻ = (-q).toNat`.
  -- Then `d₀ = p⁻ + q⁻`, `d_inv = p⁺ + q⁺`.
  -- `H = X₀^{p⁺} * (R₀ Y₀)^{p⁻} * Y₀^{q⁺} * (X₀ R₀)^{q⁻}`!
  -- `H_inv = (R₀ Y₀)^{p⁺} * X₀^{p⁻} * (X₀ R₀)^{q⁺} * Y₀^{q⁻}`!
  -- Check product: `(X₀ * R₀ Y₀)^{p⁺ + p⁻} * (Y₀ * X₀ R₀)^{q⁺ + q⁻} = u_ν^{p⁺ + p⁻ + q⁺ + q⁻} = u_ν^{d₀ + d_inv}`!!
  let p_pos := p.toNat; let p_neg := (-p).toNat
  let q_pos := q.toNat; let q_neg := (-q).toNat
  let d_inv : ℕ := p_pos + q_pos
  let H : BihomRing N M_gen := X₀ ^ p_pos * (R₀ * Y₀) ^ p_neg * (Y₀ ^ q_pos * (X₀ * R₀) ^ q_neg)
  let H_inv : BihomRing N M_gen := (R₀ * Y₀) ^ p_pos * X₀ ^ p_neg * ((X₀ * R₀) ^ q_pos * Y₀ ^ q_neg)
  have hRY : IsBihomogeneous (R₀ * Y₀) (k_seg - 1) 1 := by simpa using hR₀.mul hY₀
  have hXR : IsBihomogeneous (X₀ * R₀) k_seg 0 := by
    have h1 := hX₀.mul hR₀
    have hk : 1 + (k_seg - 1) = k_seg := by omega
    simpa [hk] using h1
  have hp_split : (p_pos : ℤ) - (p_neg : ℤ) = p := by dsimp only [p_pos, p_neg]; omega
  have hq_split : (q_pos : ℤ) - (q_neg : ℤ) = q := by dsimp only [q_pos, q_neg]; omega
  have hnn1 : 0 ≤ p + (d₀ : ℤ) * (k_seg : ℤ) := by
    have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
    have : (d₀ : ℤ) = (p_neg : ℤ) + (q_neg : ℤ) := by dsimp only [d₀, p_neg, q_neg]; push_cast; rfl
    nlinarith [(Nat.cast_nonneg p_pos : (0 : ℤ) ≤ p_pos), (Nat.cast_nonneg p_neg : (0 : ℤ) ≤ p_neg), (Nat.cast_nonneg q_neg : (0 : ℤ) ≤ q_neg)]
  have hnn2 : 0 ≤ q + (d₀ : ℤ) := by
    have : (d₀ : ℤ) = (p_neg : ℤ) + (q_neg : ℤ) := by dsimp only [d₀, p_neg, q_neg]; push_cast; rfl
    omega
  have hnn3 : 0 ≤ -p + (d_inv : ℤ) * (k_seg : ℤ) := by
    have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
    have : (d_inv : ℤ) = (p_pos : ℤ) + (q_pos : ℤ) := by dsimp only [d_inv]; push_cast; rfl
    nlinarith [(Nat.cast_nonneg p_pos : (0 : ℤ) ≤ p_pos), (Nat.cast_nonneg p_neg : (0 : ℤ) ≤ p_neg), (Nat.cast_nonneg q_pos : (0 : ℤ) ≤ q_pos)]
  have hnn4 : 0 ≤ -q + (d_inv : ℤ) := by
    have : (d_inv : ℤ) = (p_pos : ℤ) + (q_pos : ℤ) := by dsimp only [d_inv]; push_cast; rfl
    omega
  refine ⟨H, H_inv, d_inv, ?_, hnn1, hnn2, ?_, hnn3, hnn4, ?_⟩
  · have hH_bihom := ((hX₀.pow p_pos).mul (hRY.pow p_neg)).mul ((hY₀.pow q_pos).mul (hXR.pow q_neg))
    have h1 : p_pos * 1 + p_neg * (k_seg - 1) + (q_pos * 0 + q_neg * k_seg) = (p + (d₀ : ℤ) * (k_seg : ℤ)).toNat := by
      have hZ : ((p_pos * 1 + p_neg * (k_seg - 1) + (q_pos * 0 + q_neg * k_seg) : ℕ) : ℤ) = p + (d₀ : ℤ) * (k_seg : ℤ) := by
        have hksub : ((k_seg - 1 : ℕ) : ℤ) = (k_seg : ℤ) - 1 := Int.ofNat_sub hk_seg
        push_cast [d₀, p_neg, q_neg]; rw [hksub]; linarith
      omega
    have h2 : p_pos * 0 + p_neg * 1 + (q_pos * 1 + q_neg * 0) = (q + (d₀ : ℤ)).toNat := by
      have hZ : ((p_pos * 0 + p_neg * 1 + (q_pos * 1 + q_neg * 0) : ℕ) : ℤ) = q + (d₀ : ℤ) := by
        push_cast [d₀, p_neg, q_neg]; linarith
      omega
    rwa [h1, h2] at hH_bihom
  · have hHi_bihom := ((hRY.pow p_pos).mul (hX₀.pow p_neg)).mul ((hXR.pow q_pos).mul (hY₀.pow q_neg))
    have h1 : p_pos * (k_seg - 1) + p_neg * 1 + (q_pos * k_seg + q_neg * 0) = (-p + (d_inv : ℤ) * (k_seg : ℤ)).toNat := by
      have hZ : ((p_pos * (k_seg - 1) + p_neg * 1 + (q_pos * k_seg + q_neg * 0) : ℕ) : ℤ) = -p + (d_inv : ℤ) * (k_seg : ℤ) := by
        have hksub : ((k_seg - 1 : ℕ) : ℤ) = (k_seg : ℤ) - 1 := Int.ofNat_sub hk_seg
        push_cast [d_inv]; rw [hksub]; linarith
      omega
    have h2 : p_pos * 1 + p_neg * 0 + (q_pos * 0 + q_neg * 1) = (-q + (d_inv : ℤ)).toNat := by
      have hZ : ((p_pos * 1 + p_neg * 0 + (q_pos * 0 + q_neg * 1) : ℕ) : ℤ) = -q + (d_inv : ℤ) := by
        push_cast [d_inv]; linarith
      omega
    rwa [h1, h2] at hHi_bihom
  · rw [hu_fact]
    dsimp only [H, H_inv, d₀, d_inv, p_neg, q_neg]
    have hexp : p_neg + q_neg + (p_pos + q_pos) = (p_pos + p_neg) + (q_pos + q_neg) := by omega
    rw [hexp, pow_add, pow_add, pow_add]
    simp only [mul_pow]; ring

/-- Every bihomogeneous polynomial of bidegree `(d * k_seg, d)` is the image under
`weightedSegreEmb` of a homogeneous polynomial of degree `d`. -/
lemma exists_weightedSegreEmb_eq_of_isBihomogeneous {k_seg d : ℕ} (hk_seg : 1 ≤ k_seg)
    {G : BihomRing N M_gen} (hG : IsBihomogeneous G (d * k_seg) d) :
    ∃ f : PolyRing ℂ (weightedSegreDim N M_gen k_seg),
      f.IsHomogeneous d ∧ weightedSegreEmb N M_gen k_seg f = G := by
  rcases exists_weightedSegreHom_eq_of_isBihomogeneous hk_seg hG with ⟨Q₀, hQ₀_hom, hQ₀_eq⟩
  let f : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    MvPolynomial.rename (weightedSegreEquiv N M_gen k_seg).symm Q₀
  have hf_hom : f.IsHomogeneous d := by
    intro m hm
    have hm_eq : m = Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg).symm
        (Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg) m) := by
      rw [← Finsupp.mapDomain_comp]
      have hid : (weightedSegreEquiv N M_gen k_seg).symm ∘ (weightedSegreEquiv N M_gen k_seg) = id := by
        funext x; simp
      rw [hid, Finsupp.mapDomain_id]
    have hcoeff : Q₀.coeff (Finsupp.mapDomain (weightedSegreEquiv N M_gen k_seg) m) ≠ 0 := by
      rw [← MvPolynomial.coeff_rename_mapDomain _ (weightedSegreEquiv N M_gen k_seg).symm.injective]
      rwa [← hm_eq]
    have hdeg := hQ₀_hom hcoeff
    rw [hm_eq, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj (weightedSegreEquiv N M_gen k_seg).symm.injective]
    simpa [Finsupp.weight_apply] using hdeg
  refine ⟨f, hf_hom, ?_⟩
  dsimp only [weightedSegreEmb, f]
  rw [AlgHom.comp_apply, MvPolynomial.rename_rename]
  have hid : (weightedSegreEquiv N M_gen k_seg) ∘ (weightedSegreEquiv N M_gen k_seg).symm = id := by
    funext z; simp
  rw [hid, MvPolynomial.rename_id]
  exact hQ₀_eq

set_option maxHeartbeats 400000 in
/-- **Nullstellensatz High-Power Partition of Unity on Chart `D_+(u_ν)`:**
For any `ν` with `u_ν ∉ P` and any `M : ℕ`, there exist `e : ℕ` and bihomogeneous polynomials
`Q b` of bidegree `(e * k_seg - M * K * α, e - M * K * β)` such that
`∑ b, (Q b / u_ν^e) * (u_ν * w_b)^M = 1` in `FracP P`. -/
lemma bihom_bpf_partition_of_unity_frac {k_seg s : ℕ} (hk_seg : 1 ≤ k_seg)
    (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    (K : ℕ) (α β : ℤ)
    (w : Fin (s + 1) → CechH 0 (bihomSliceModule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1)))
    (hncz : ∀ xy : BihomPoint P,
      ∃ a : Fin (s + 1), bihomCechH0Eval P hP k_seg _ _ (w a) xy ≠ 0)
    (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ P)
    (M : ℕ) :
    ∃ (e : ℕ) (Q : Fin (s + 1) → BihomRing N M_gen),
      0 ≤ (e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((K : ℤ) * α) ∧
      0 ≤ (e : ℤ) - (M : ℤ) * ((K : ℤ) * β) ∧
      (∀ b : Fin (s + 1),
        IsBihomogeneous (Q b)
          ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((K : ℤ) * α)).toNat
          ((e : ℤ) - (M : ℤ) * ((K : ℤ) * β)).toNat) ∧
      (∑ b : Fin (s + 1),
        (fracPMap P (Q b) / (fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν))) ^ e) *
          (fracPMap P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) *
            cechH0ToFrac P hP hSat hProper (w b)) ^ M) = 1 := by
  have : IsDomain (BihomRing N M_gen ⧸ P) := Ideal.Quotient.isDomain P
  let uν := weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)
  have hu_ne : fracPMap P uν ≠ 0 := fun h => hu ((fracPMap_eq_zero_iff P _).mp h)
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · refine ⟨0, fun b => if b = 0 then 1 else 0, by simp, by simp, fun b => ?_, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, sub_zero, Int.toNat_zero]
      split_ifs
      · intro d hd
        have hsupp : d ∈ (1 : BihomRing N M_gen).support := MvPolynomial.mem_support_iff.mpr hd
        have hd0 : d = 0 := by
          rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hsupp
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsupp)
        subst hd0; exact ⟨by simp [xDeg], by simp [yDeg]⟩
      · intro d hd; simp at hd
    · simp [Finset.sum_ite_eq']
  -- Step 1: `uν ∈ (P ⊔ ⟨(P_{ν, b})^M⟩).radical` via `bihom_bpf_nullstellensatz`.
  let A_M : Ideal (BihomRing N M_gen) :=
    P ⊔ Ideal.span (Set.range fun b : Fin (s + 1) => (cartierRepPoly (w b) ν) ^ M)
  have hsub_rad : P ⊔ Ideal.span (Set.range fun b : Fin (s + 1) => cartierRepPoly (w b) ν) ≤ A_M.radical := by
    refine sup_le (le_trans le_sup_left Ideal.le_radical) ?_
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact ⟨M, Ideal.mem_sup_right (Ideal.subset_span ⟨b, rfl⟩)⟩
  rcases bihom_bpf_nullstellensatz hk_seg P hP _ _ w hncz ν with ⟨e₀, he₀⟩
  have hu_rad : uν ∈ A_M.radical := by
    have h1 : uν ^ e₀ ∈ A_M.radical := hsub_rad he₀
    rcases h1 with ⟨r, hr⟩
    exact ⟨e₀ * r, by rwa [pow_mul]⟩
  rcases hu_rad with ⟨E₀, hE₀⟩
  -- Ensure `E` is large enough that all shifted bidegrees are nonnegative.
  let e_max : ℕ := Finset.univ.sup (fun b : Fin (s + 1) => cartierRepExp (w b) ν)
  let E : ℕ := E₀ + M * (e_max + 1) + (M * ((K : ℤ) * α)).toNat + (M * ((K : ℤ) * β)).toNat
  have hE_mem : uν ^ E ∈ A_M := by
    have hle : E₀ ≤ E := by omega
    rw [← Nat.add_sub_cancel' hle, pow_add]
    exact A_M.mul_mem_right _ hE₀
  rcases Submodule.mem_sup.mp hE_mem with ⟨p_err, hp_err, g_span, hg_span, hEq⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hg_span
  rcases hg_span with ⟨R, hR⟩
  -- Take the `(E * k_seg, E)`-bihomogeneous component of `uν ^ E = p_err + ∑ b, R b * (P_{ν, b})^M`.
  have huE_bihom : IsBihomogeneous (uν ^ E) (E * k_seg) E := by
    have h1 : IsBihomogeneous uν k_seg 1 := by
      simpa [Nat.one_mul] using
        (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
          (MvPolynomial.isHomogeneous_X ℂ ν))
    simpa [Nat.mul_one] using h1.pow E
  have hcomp_eq : uν ^ E = bihomComponent (E * k_seg) E p_err +
      ∑ b : Fin (s + 1), bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M) := by
    have h1 := congrArg (bihomComponent (E * k_seg) E) hEq.symm
    rw [bihomComponent_of_isBihomogeneous huE_bihom, bihomComponent_add, ← hR, bihomComponent_sum] at h1
    simpa only [and_self, ↓reduceIte] using h1
  -- For each `b`, `P_{ν, b} ^ M` has bidegree `(M * dx_b, M * dy_b)` where
  -- `dx_b = (K*α - k_seg + e_b*k_seg).toNat`, `dy_b = (K*β - 1 + e_b).toNat`.
  -- Multiply the `b`-th quotient component by `uν ^ (M * e_b)` so the common denominator is `uν ^ (E + M)`.
  let e : ℕ := E + M
  have hnn_x : 0 ≤ (e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((K : ℤ) * α) := by
    have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
    have hE1 : (M * ((K : ℤ) * α)).toNat ≤ e := by dsimp only [e, E]; omega
    have h1 : (M : ℤ) * ((K : ℤ) * α) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) := Int.self_le_toNat _
    nlinarith [show ((M * ((K : ℤ) * α)).toNat : ℤ) ≤ (e : ℤ) by exact_mod_cast hE1]
  have hnn_y : 0 ≤ (e : ℤ) - (M : ℤ) * ((K : ℤ) * β) := by
    have hE1 : (M * ((K : ℤ) * β)).toNat ≤ e := by dsimp only [e, E]; omega
    have h1 : (M : ℤ) * ((K : ℤ) * β) ≤ ((M * ((K : ℤ) * β)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((M * ((K : ℤ) * β)).toNat : ℤ) ≤ (e : ℤ) := by exact_mod_cast hE1
    omega
  -- Define `Q b` explicitly: if `P_{ν, b} = 0` (which happens if `K*α - k_seg + e_b*k_seg < 0` or `K*β - 1 + e_b < 0`), set `Q b = 0`;
  -- otherwise set `Q b = bihomComponent (E*k_seg - M*dx_b) (E - M*dy_b) (R b) * uν^(M * e_b)`.
  let Q : Fin (s + 1) → BihomRing N M_gen := fun b =>
    if h : 0 ≤ ((K : ℤ) * α - (k_seg : ℤ)) + (cartierRepExp (w b) ν : ℤ) * (k_seg : ℤ) ∧
           0 ≤ ((K : ℤ) * β - 1) + (cartierRepExp (w b) ν : ℤ) then
      bihomComponent
        (E * k_seg - M * (((K : ℤ) * α - (k_seg : ℤ)) + (cartierRepExp (w b) ν : ℤ) * (k_seg : ℤ)).toNat)
        (E - M * (((K : ℤ) * β - 1) + (cartierRepExp (w b) ν : ℤ)).toNat)
        (R b) * uν ^ (M * cartierRepExp (w b) ν)
    else 0
  refine ⟨e, Q, hnn_x, hnn_y, ?_, ?_⟩
  · intro b
    dsimp only [Q]
    split_ifs with h
    · let eb := cartierRepExp (w b) ν
      let dxb := (((K : ℤ) * α - (k_seg : ℤ)) + (eb : ℤ) * (k_seg : ℤ)).toNat
      let dyb := (((K : ℤ) * β - 1) + (eb : ℤ)).toNat
      have h1 := bihomComponent_isBihomogeneous (E * k_seg - M * dxb) (E - M * dyb) (R b)
      have h2 : IsBihomogeneous (uν ^ (M * eb)) ((M * eb) * k_seg) (M * eb) := by
        have hu1 : IsBihomogeneous uν k_seg 1 := by
          simpa [Nat.one_mul] using
            (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
              (MvPolynomial.isHomogeneous_X ℂ ν))
        simpa [Nat.mul_one] using hu1.pow (M * eb)
      have hmul := h1.mul h2
      have heb_le : eb ≤ e_max := Finset.le_sup (f := fun b' => cartierRepExp (w b') ν) (Finset.mem_univ b)
      have hdxb_Z : (dxb : ℤ) = (K : ℤ) * α - (k_seg : ℤ) + (eb : ℤ) * (k_seg : ℤ) := Int.toNat_of_nonneg h.1
      have hdyb_Z : (dyb : ℤ) = (K : ℤ) * β - 1 + (eb : ℤ) := Int.toNat_of_nonneg h.2
      have hle_x : M * dxb ≤ E * k_seg := by
        have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
        have hE1 : (M * ((K : ℤ) * α)).toNat + M * (e_max + 1) ≤ E := by dsimp only [E]; omega
        have h1' : (M : ℤ) * ((K : ℤ) * α) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) := Int.self_le_toNat _
        have hZ : ((M * dxb : ℕ) : ℤ) ≤ ((E * k_seg : ℕ) : ℤ) := by
          push_cast; rw [hdxb_Z]
          have hE1Z : ((M * ((K : ℤ) * α)).toNat : ℤ) + (M : ℤ) * ((e_max : ℤ) + 1) ≤ (E : ℤ) := by
            exact_mod_cast hE1
          have hebZ : (eb : ℤ) ≤ (e_max : ℤ) := by exact_mod_cast heb_le
          have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
          have htoNat_nn : (0 : ℤ) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) := Nat.cast_nonneg _
          have h1k : (M : ℤ) * ((K : ℤ) * α) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) * (k_seg : ℤ) := by
            nlinarith
          have h2k : (M : ℤ) * (eb : ℤ) * (k_seg : ℤ) ≤ (M : ℤ) * ((e_max : ℤ) + 1) * (k_seg : ℤ) := by
            have : (0 : ℤ) ≤ (M : ℤ) * (k_seg : ℤ) := by nlinarith
            nlinarith
          nlinarith
        exact_mod_cast hZ
      have hle_y : M * dyb ≤ E := by
        have hE1 : (M * ((K : ℤ) * β)).toNat + M * (e_max + 1) ≤ E := by dsimp only [E]; omega
        have h1' : (M : ℤ) * ((K : ℤ) * β) ≤ ((M * ((K : ℤ) * β)).toNat : ℤ) := Int.self_le_toNat _
        have hZ : ((M * dyb : ℕ) : ℤ) ≤ (E : ℤ) := by
          push_cast; rw [hdyb_Z]
          have hE1Z : ((M * ((K : ℤ) * β)).toNat : ℤ) + (M : ℤ) * ((e_max : ℤ) + 1) ≤ (E : ℤ) := by
            exact_mod_cast hE1
          have hebZ : (eb : ℤ) ≤ (e_max : ℤ) := by exact_mod_cast heb_le
          nlinarith [show (0 : ℤ) ≤ (M : ℤ) by exact_mod_cast Nat.zero_le M]
        exact_mod_cast hZ
      have hdeg_x : E * k_seg - M * dxb + M * eb * k_seg =
          ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((K : ℤ) * α)).toNat := by
        have hZ : ((E * k_seg - M * dxb + M * eb * k_seg : ℕ) : ℤ) =
            (e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((K : ℤ) * α) := by
          rw [Nat.cast_add, Int.ofNat_sub hle_x]; push_cast [e]; rw [hdxb_Z]; ring
        omega
      have hdeg_y : E - M * dyb + M * eb = ((e : ℤ) - (M : ℤ) * ((K : ℤ) * β)).toNat := by
        have hZ : ((E - M * dyb + M * eb : ℕ) : ℤ) = (e : ℤ) - (M : ℤ) * ((K : ℤ) * β) := by
          rw [Nat.cast_add, Int.ofNat_sub hle_y]; push_cast [e]; rw [hdyb_Z]; ring
        omega
      rwa [hdeg_x, hdeg_y] at hmul
    · intro d hd; simp at hd
  · -- Verify `∑ b, (Q b / uν ^ e) * (uν * w_b)^M = 1` in `FracP P`.
    have hcomp_frac : fracPMap P (uν ^ E) =
        ∑ b : Fin (s + 1), fracPMap P (bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M)) := by
      have h1 := congrArg (fracPMap P) hcomp_eq
      rw [map_add, map_sum, (fracPMap_eq_zero_iff P _).mpr (hP p_err hp_err (E * k_seg) E), zero_add] at h1
      exact h1
    have hterm : ∀ b : Fin (s + 1),
        (fracPMap P (Q b) / (fracPMap P uν) ^ e) * (fracPMap P uν * cechH0ToFrac P hP hSat hProper (w b)) ^ M =
          fracPMap P (bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M)) / (fracPMap P uν) ^ E := by
      intro b
      rw [cechH0ToFrac_eq_at P hP hSat hProper (w b) ν hu]
      let eb := cartierRepExp (w b) ν
      dsimp only [Q]
      split_ifs with h
      · let dxb := (((K : ℤ) * α - (k_seg : ℤ)) + (eb : ℤ) * (k_seg : ℤ)).toNat
        let dyb := (((K : ℤ) * β - 1) + (eb : ℤ)).toNat
        have hPb : IsBihomogeneous (cartierRepPoly (w b) ν) dxb dyb := by
          dsimp only [cartierRepPoly]
          rw [ite_eq_left_iff.mpr (fun hnot => absurd h hnot)]
          exact bihomComponent_isBihomogeneous _ _ _
        have hPbM : IsBihomogeneous ((cartierRepPoly (w b) ν) ^ M) (M * dxb) (M * dyb) := by
          simpa [Nat.mul_comm] using hPb.pow M
        have hle_x : M * dxb ≤ E * k_seg := by
          have heb_le : eb ≤ e_max := Finset.le_sup (f := fun b' => cartierRepExp (w b') ν) (Finset.mem_univ b)
          have hdxb_Z : (dxb : ℤ) = (K : ℤ) * α - (k_seg : ℤ) + (eb : ℤ) * (k_seg : ℤ) := Int.toNat_of_nonneg h.1
          have hk1 : (1 : ℤ) ≤ (k_seg : ℤ) := by exact_mod_cast hk_seg
          have hE1 : (M * ((K : ℤ) * α)).toNat + M * (e_max + 1) ≤ E := by dsimp only [E]; omega
          have h1' : (M : ℤ) * ((K : ℤ) * α) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) := Int.self_le_toNat _
          have hZ : ((M * dxb : ℕ) : ℤ) ≤ ((E * k_seg : ℕ) : ℤ) := by
            push_cast; rw [hdxb_Z]
            have hE1Z : ((M * ((K : ℤ) * α)).toNat : ℤ) + (M : ℤ) * ((e_max : ℤ) + 1) ≤ (E : ℤ) := by
              exact_mod_cast hE1
            have hebZ : (eb : ℤ) ≤ (e_max : ℤ) := by exact_mod_cast heb_le
            have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
            have htoNat_nn : (0 : ℤ) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) := Nat.cast_nonneg _
            have h1k : (M : ℤ) * ((K : ℤ) * α) ≤ ((M * ((K : ℤ) * α)).toNat : ℤ) * (k_seg : ℤ) := by
              nlinarith
            have h2k : (M : ℤ) * (eb : ℤ) * (k_seg : ℤ) ≤ (M : ℤ) * ((e_max : ℤ) + 1) * (k_seg : ℤ) := by
              have : (0 : ℤ) ≤ (M : ℤ) * (k_seg : ℤ) := by nlinarith
              nlinarith
            nlinarith
          exact_mod_cast hZ
        have hle_y : M * dyb ≤ E := by
          have heb_le : eb ≤ e_max := Finset.le_sup (f := fun b' => cartierRepExp (w b') ν) (Finset.mem_univ b)
          have hdyb_Z : (dyb : ℤ) = (K : ℤ) * β - 1 + (eb : ℤ) := Int.toNat_of_nonneg h.2
          have hE1 : (M * ((K : ℤ) * β)).toNat + M * (e_max + 1) ≤ E := by dsimp only [E]; omega
          have h1' : (M : ℤ) * ((K : ℤ) * β) ≤ ((M * ((K : ℤ) * β)).toNat : ℤ) := Int.self_le_toNat _
          have hZ : ((M * dyb : ℕ) : ℤ) ≤ (E : ℤ) := by
            push_cast; rw [hdyb_Z]
            have hE1Z : ((M * ((K : ℤ) * β)).toNat : ℤ) + (M : ℤ) * ((e_max : ℤ) + 1) ≤ (E : ℤ) := by
              exact_mod_cast hE1
            have hebZ : (eb : ℤ) ≤ (e_max : ℤ) := by exact_mod_cast heb_le
            nlinarith [show (0 : ℤ) ≤ (M : ℤ) by exact_mod_cast Nat.zero_le M]
          exact_mod_cast hZ
        have hbc : bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M) =
            (cartierRepPoly (w b) ν) ^ M * bihomComponent (E * k_seg - M * dxb) (E - M * dyb) (R b) := by
          rw [mul_comm (R b), bihomComponent_mul_of_isBihomogeneous hPbM]
          exact ite_eq_left_iff.mpr (fun hnot => absurd ⟨hle_x, hle_y⟩ hnot)
        have halg : ∀ (A B U1 U2 U3 : FracP P), U1 ≠ 0 → U2 ≠ 0 → U3 ≠ 0 →
            (A * U3 / (U1 * U2)) * (U2 * (B / U3)) = B * A / U1 := by
          intro A B U1 U2 U3 h1 h2 h3; field_simp [h1, h2, h3]
        have hbc' : bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M) =
            (cartierRepPoly (w b) ν) ^ M * bihomComponent (E * k_seg - M * dxb) (E - M * dyb) (R b) := hbc
        rw [hbc', map_mul, map_mul, map_pow, map_pow, mul_pow, div_pow, ← pow_mul]
        have hu_pow_e : (fracPMap P uν) ^ e = (fracPMap P uν) ^ E * (fracPMap P uν) ^ M := by
          dsimp only [e]; rw [pow_add]
        rw [hu_pow_e]
        have hmul_comm : cartierRepExp (w b) ν * M = M * cartierRepExp (w b) ν := Nat.mul_comm _ _
        rw [hmul_comm]
        exact halg _ _ _ _ _ (pow_ne_zero E hu_ne) (pow_ne_zero M hu_ne) (pow_ne_zero _ hu_ne)
      · -- If `¬ (0 ≤ ... ∧ 0 ≤ ...)`, then `cartierRepPoly (w b) ν ∈ P` (actually its mod class is 0)!
        have hP0 : fracPMap P (cartierRepPoly (w b) ν) = 0 := by
          rw [fracPMap_eq_zero_iff]
          have hmk : Ideal.Quotient.mk P (cartierRepPoly (w b) ν) = 0 := by
            rw [cartierRepPoly_mk]
            have hmem := ((w b).1 (vertexSimplex ν)).prop.choose_spec.choose_spec.1
            have hproj : (bihomSliceModule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1)).proj
                ((eb : ℤ) * ((0 : ℕ) + 1)) (cartierRepMod (w b) ν) = cartierRepMod (w b) ν := by
              have h1 := GradedSModule.proj_of_mem (bihomSliceModule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1))
                (d' := (eb : ℤ) * ((0 : ℕ) + 1)) hmem
              simpa only [eb, cartierRepExp, cartierRepMod, ↓reduceIte] using h1
            let m' : bihomSliceSubmodule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1) :=
              cartierRepMod (w b) ν
            have hval : m'.1 = (bihomSliceProjFun P hP k_seg _ _ ((eb : ℤ) * ((0 : ℕ) + 1)) m').1 :=
              congrArg Subtype.val hproj.symm
            rw [bihomSliceProjFun_val] at hval
            have hnot : ¬ (0 ≤ ((K : ℤ) * α - (k_seg : ℤ)) + ((eb : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ) ∧
                0 ≤ ((K : ℤ) * β - 1) + ((eb : ℤ) * ((0 : ℕ) + 1))) := by
              simpa [eb] using h
            rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot)] at hval
            exact hval
          exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
        have hPbM_mem : (cartierRepPoly (w b) ν) ^ M ∈ P := by
          have : M = (M - 1) + 1 := by omega
          rw [this, pow_succ]
          exact P.mul_mem_left _ ((fracPMap_eq_zero_iff P _).mp hP0)
        have hbc_mem : bihomComponent (E * k_seg) E (R b * (cartierRepPoly (w b) ν) ^ M) ∈ P :=
          hP _ (P.mul_mem_left _ hPbM_mem) (E * k_seg) E
        rw [(fracPMap_eq_zero_iff P _).mpr hbc_mem, map_zero, zero_div, zero_div, zero_mul]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.sum_div, ← hcomp_frac, map_pow,
      div_self (pow_ne_zero E hu_ne)]

/-- Context bundling the prime saturated ideal `P`, the basepoint-free global sections
`w : Fin (s + 1) → CechH 0 (P, K α - k_seg, K β - 1)`, and fixed shift `(p, q)`. -/
structure BpfSegreCtx (N M_gen k_seg : ℕ) where
  hk_seg : 1 ≤ k_seg
  P : Ideal (BihomRing N M_gen)
  hP : IsBihomogeneousIdeal P
  hPrime : P.IsPrime
  hSat : bihomSatIdeal k_seg P = P
  hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤
  K : ℕ
  hK : 1 ≤ K
  α : ℤ
  β : ℤ
  s : ℕ
  w : Fin (s + 1) → CechH 0 (bihomSliceModule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1))
  hncz : ∀ xy : BihomPoint P,
    ∃ a : Fin (s + 1), bihomCechH0Eval P hP k_seg _ _ (w a) xy ≠ 0
  p : ℤ
  q : ℤ

attribute [instance] BpfSegreCtx.hPrime

namespace BpfSegreCtx

variable {k_seg : ℕ} (C : BpfSegreCtx N M_gen k_seg)

abbrev N' : ℕ := weightedSegreDim N M_gen k_seg

/-- Dimension index `R_idx` of the combined cover `{(ν, a) : Fin (N' + 1) × Fin (s + 1)}`. -/
def R_idx : ℕ := (N' (N := N) (M_gen := M_gen) (k_seg := k_seg) + 1) * (C.s + 1) - 1

lemma R_idx_add_one : C.R_idx + 1 = (weightedSegreDim N M_gen k_seg + 1) * (C.s + 1) := by
  dsimp only [R_idx, N']
  have hpos : 1 ≤ (weightedSegreDim N M_gen k_seg + 1) * (C.s + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  omega

/-- Equivalence `Fin (R_idx + 1) ≃ Fin (N' + 1) × Fin (s + 1)`. -/
def eIdx : Fin (C.R_idx + 1) ≃ Fin (weightedSegreDim N M_gen k_seg + 1) × Fin (C.s + 1) :=
  (finCongr C.R_idx_add_one).trans finProdFinEquiv.symm

/-- Rational function `ξ idx = u_ν * w_a ∈ FracP P` for `idx ↔ (ν, a)`. -/
noncomputable def xi (idx : Fin (C.R_idx + 1)) : FracP C.P :=
  let ν := (C.eIdx idx).1
  let a := (C.eIdx idx).2
  fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) *
    cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a)

/-- Product `∏ l, ξ (τ l)` for a simplex `τ : Simplex C.R_idx r`. -/
noncomputable def xiProd {r : ℕ} (τ : Simplex C.R_idx r) : FracP C.P :=
  ∏ l : Fin (r + 1), C.xi (τ l)

lemma xiProd_eq_mul_face {r : ℕ} (τ : Simplex C.R_idx (r + 1)) (j : Fin (r + 2)) :
    C.xiProd τ = C.xi (τ j) * C.xiProd (face τ j) := by
  unfold xiProd face
  rw [Fin.prod_univ_succAbove _ j]; rfl

/-- `ℂ`-algebra homomorphism `PolyRing ℂ C.R_idx →ₐ[ℂ] AddMonoidAlgebra (FracP C.P) ℤ`
sending `X idx ↦ single 1 (ξ idx)`. -/
noncomputable def phiXi : PolyRing ℂ C.R_idx →ₐ[ℂ] AddMonoidAlgebra (FracP C.P) ℤ :=
  MvPolynomial.aeval (fun idx : Fin (C.R_idx + 1) => AddMonoidAlgebra.single (1 : ℤ) (C.xi idx))

lemma phiXi_X (idx : Fin (C.R_idx + 1)) :
    C.phiXi (MvPolynomial.X idx) = AddMonoidAlgebra.single (1 : ℤ) (C.xi idx) := by
  simp [phiXi]

lemma phiXi_monomial (m : Fin (C.R_idx + 1) →₀ ℕ) (c : ℂ) :
    C.phiXi (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (m.degree : ℤ)
        (c • ∏ idx ∈ m.support, (C.xi idx) ^ (m idx)) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : C.phiXi (MvPolynomial.C c) = algebraMap ℂ (AddMonoidAlgebra (FracP C.P) ℤ) c := MvPolynomial.aeval_C _ c
  rw [hC]
  have hprod : (∏ x ∈ m.support, C.phiXi (MvPolynomial.X x ^ m x)) =
      AddMonoidAlgebra.single ((∑ x ∈ m.support, m x : ℕ) : ℤ)
        (∏ x ∈ m.support, (C.xi x) ^ (m x)) := by
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact AddMonoidAlgebra.one_def.symm
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih, map_pow, phiXi_X]
      have hpow : (AddMonoidAlgebra.single (1 : ℤ) (C.xi a)) ^ (m a) =
          AddMonoidAlgebra.single ((m a : ℕ) : ℤ) ((C.xi a) ^ (m a)) := by
        rw [AddMonoidAlgebra.single_pow]; simp
      rw [hpow, AddMonoidAlgebra.single_mul_single]; congr 1
  rw [hprod]
  have hdeg : m.degree = ∑ x ∈ m.support, m x := rfl
  rw [← hdeg, Algebra.algebraMap_eq_smul_one]
  change (c • (1 : AddMonoidAlgebra (FracP C.P) ℤ)) * _ = _
  rw [smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single]

lemma phiXi_of_isHomogeneous {d : ℕ} {f : PolyRing ℂ C.R_idx} (hf : f.IsHomogeneous d) :
    C.phiXi f = AddMonoidAlgebra.single (d : ℤ) (MvPolynomial.aeval C.xi f) := by
  rw [f.as_sum, map_sum, map_sum]
  have hsum : ∀ (S : Finset (Fin (C.R_idx + 1) →₀ ℕ)) (g : (Fin (C.R_idx + 1) →₀ ℕ) → FracP C.P),
      ∑ m ∈ S, AddMonoidAlgebra.single (d : ℤ) (g m) = AddMonoidAlgebra.single (d : ℤ) (∑ m ∈ S, g m) := by
    intro S g; induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.single_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]
  rw [← hsum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C.phiXi_monomial]
  have hdeg : m.degree = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at h1
    exact show ∑ x ∈ m.support, m x = d by simpa [Finsupp.sum] using h1
  rw [hdeg]
  congr 1
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun idx _ => by simp

lemma phiXi_simplexProd {r : ℕ} (τ : Simplex C.R_idx r) :
    C.phiXi (simplexProd ℂ τ) = AddMonoidAlgebra.single ((r + 1 : ℕ) : ℤ) (C.xiProd τ) := by
  rw [C.phiXi_of_isHomogeneous (simplexProd_isHomogeneous ℂ τ)]
  congr 1
  unfold simplexProd xiProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => by simp

/-- Shift exponent `d₀ = (-p).toNat + (-q).toNat` for chart trivializing monomials. -/
def d₀ : ℕ := (-C.p).toNat + (-C.q).toNat

/-- Trivializing monomial `H_ν` on chart `ν` (if `u_ν ∉ P`, else `0`). -/
noncomputable def trivH (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) : BihomRing N M_gen :=
  if hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ C.P then
    (exists_chart_triv_monomial C.hk_seg C.P ν hu C.p C.q).choose
  else 0

/-- Inverse trivializing monomial `H_ν_inv` on chart `ν` (if `u_ν ∉ P`, else `0`). -/
noncomputable def trivHInv (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) : BihomRing N M_gen :=
  if hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ C.P then
    (exists_chart_triv_monomial C.hk_seg C.P ν hu C.p C.q).choose_spec.choose
  else 0

/-- Inverse shift exponent `d_inv` on chart `ν` (if `u_ν ∉ P`, else `0`). -/
noncomputable def trivDInv (ν : Fin (weightedSegreDim N M_gen k_seg + 1)) : ℕ :=
  if hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ C.P then
    (exists_chart_triv_monomial C.hk_seg C.P ν hu C.p C.q).choose_spec.choose_spec.choose
  else 0

lemma trivH_spec (ν : Fin (weightedSegreDim N M_gen k_seg + 1))
    (hu : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ C.P) :
    IsBihomogeneous (C.trivH ν) (C.p + (C.d₀ : ℤ) * (k_seg : ℤ)).toNat (C.q + (C.d₀ : ℤ)).toNat ∧
    0 ≤ C.p + (C.d₀ : ℤ) * (k_seg : ℤ) ∧
    0 ≤ C.q + (C.d₀ : ℤ) ∧
    IsBihomogeneous (C.trivHInv ν) (-C.p + (C.trivDInv ν : ℤ) * (k_seg : ℤ)).toNat (-C.q + (C.trivDInv ν : ℤ)).toNat ∧
    0 ≤ -C.p + (C.trivDInv ν : ℤ) * (k_seg : ℤ) ∧
    0 ≤ -C.q + (C.trivDInv ν : ℤ) ∧
    C.trivH ν * C.trivHInv ν =
      (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ (C.d₀ + C.trivDInv ν) := by
  simp only [trivH, trivHInv, trivDInv, d₀, hu]
  exact (exists_chart_triv_monomial C.hk_seg C.P ν hu C.p C.q).choose_spec.choose_spec.choose_spec

/-- Ambient `PolyRing ℂ C.R_idx`-module structure on `AddMonoidAlgebra (FracP C.P) ℤ` via `phiXi`. -/
@[instance_reducible]
noncomputable def ambientModuleS : Module (PolyRing ℂ C.R_idx) (AddMonoidAlgebra (FracP C.P) ℤ) :=
  Module.compHom (AddMonoidAlgebra (FracP C.P) ℤ) C.phiXi.toRingHom

/-- Ambient `ℤ`-graded `PolyRing ℂ C.R_idx`-module `AddMonoidAlgebra (FracP C.P) ℤ`. -/
noncomputable def ambientGraded : GradedSModule ℂ C.R_idx :=
  { carrier := AddMonoidAlgebra (FracP C.P) ℤ
    moduleS := C.ambientModuleS
    isScalarTower :=
      @IsScalarTower.mk ℂ (PolyRing ℂ C.R_idx) (AddMonoidAlgebra (FracP C.P) ℤ) _ C.ambientModuleS.toSMul _
        fun c f x => by
          change C.phiXi (c • f) * x = c • (C.phiXi f * x)
          rw [map_smul, smul_mul_assoc]
    piece := fun d =>
      { carrier := {x : AddMonoidAlgebra (FracP C.P) ℤ | ∀ k ≠ d, x.coeff k = 0}
        add_mem' := fun hx hy k hk => by simp [hx k hk, hy k hk]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c _ hx k hk => by simp [hx k hk] }
    proj := fun d =>
      { toFun := fun x => AddMonoidAlgebra.single d (x.coeff d)
        map_add' := fun x y => by simp [AddMonoidAlgebra.single_add]
        map_smul' := fun c x => by
          apply AddMonoidAlgebra.ext; ext k
          dsimp only [RingHom.id_apply]
          rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> simp }
    proj_mem := fun d x k hk => by
      change (AddMonoidAlgebra.single d (x.coeff d)).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne hk
    proj_of_mem := fun {d d' x} hx => by
      change AddMonoidAlgebra.single d' (x.coeff d') = if d' = d then x else 0
      split_ifs with h
      · subst h
        apply AddMonoidAlgebra.ext
        ext k
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hk : k = d'
        · subst hk; simp
        · rw [Finsupp.single_eq_of_ne hk, hx k hk]
      · rw [hx d' h, AddMonoidAlgebra.single_zero]
    proj_support := fun x => by
      refine Set.Finite.subset x.coeff.support.finite_toSet fun d hd => ?_
      simp only [Set.mem_ofPred_eq, LinearMap.coe_mk, AddHom.coe_mk, ne_eq] at hd
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0; apply hd; rw [h0, AddMonoidAlgebra.single_zero]
    sum_proj := fun x s hs => by
      apply AddMonoidAlgebra.ext
      ext k
      simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      by_cases hk : k ∈ s
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        by_contra hne
        have hmem : k ∈ {d : ℤ | AddMonoidAlgebra.single d (x.coeff d) ≠ 0} := by
          intro h0; apply hne
          have h1 := congrArg (fun f : AddMonoidAlgebra (FracP C.P) ℤ => f.coeff k) h0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply] at h1
          exact h1.symm
        exact hk (hs hmem)
    smul_X := fun idx d {x} hx k hk => by
      change (C.phiXi (MvPolynomial.X idx) * x).coeff k = 0
      rw [C.phiXi_X]
      have hx_eq : x = AddMonoidAlgebra.single d (x.coeff d) := by
        apply AddMonoidAlgebra.ext; ext j
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hj : j = d
        · subst hj; simp
        · rw [Finsupp.single_eq_of_ne hj, hx j hj]
      rw [hx_eq, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by omega) }

/-- Finite family of generators of `N_mod` in degree `d₀`:
`gen idx = single d₀ (trivH ν * (w a)^d₀)` for `idx ↔ (ν, a)`. -/
noncomputable def nGen (idx : Fin (C.R_idx + 1)) : C.ambientGraded.carrier :=
  let ν := (C.eIdx idx).1
  let a := (C.eIdx idx).2
  AddMonoidAlgebra.single (C.d₀ : ℤ)
    (fracPMap C.P (C.trivH ν) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a)) ^ C.d₀)

lemma nGen_mem_piece (idx : Fin (C.R_idx + 1)) :
    C.nGen idx ∈ C.ambientGraded.piece (C.d₀ : ℤ) := by
  change ∀ k ≠ (C.d₀ : ℤ), (C.nGen idx).coeff k = 0
  intro k hk
  dsimp only [nGen]
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne hk

/-- The finitely generated `PolyRing ℂ C.R_idx`-submodule `N_sub` of `ambientGraded.carrier`
spanned by `{ nGen idx | idx : Fin (R_idx + 1) }`. -/
noncomputable def nSubmodule : Submodule (PolyRing ℂ C.R_idx) C.ambientGraded.carrier :=
  Submodule.span (PolyRing ℂ C.R_idx) (Set.range C.nGen)

lemma nSubmodule_isGraded : IsGradedSubmodule C.ambientGraded C.nSubmodule := by
  intro d x hx
  induction hx using Submodule.span_induction generalizing d with
  | mem y hy =>
    rcases hy with ⟨idx, rfl⟩
    rw [C.ambientGraded.proj_of_mem (C.nGen_mem_piece idx)]
    split_ifs
    · exact Submodule.subset_span ⟨idx, rfl⟩
    · exact C.nSubmodule.zero_mem
  | zero => rw [map_zero]; exact C.nSubmodule.zero_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact C.nSubmodule.add_mem (ihx d) (ihy d)
  | smul f x hx ih =>
    have hf : f = ∑ k ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent k f :=
      (MvPolynomial.sum_homogeneousComponent f).symm
    have hfin := C.ambientGraded.proj_support x
    let sx : Finset ℤ := hfin.toFinset
    have hx_sum : x = ∑ j ∈ sx, C.ambientGraded.proj j x :=
      (C.ambientGraded.sum_proj x sx (fun j hj => hfin.mem_toFinset.mpr hj)).symm
    rw [hf, Finset.sum_smul, map_sum]
    refine C.nSubmodule.sum_mem fun k _ => ?_
    rw [hx_sum, Finset.smul_sum, map_sum]
    refine C.nSubmodule.sum_mem fun j _ => ?_
    have hmem_piece : (MvPolynomial.homogeneousComponent k f) • C.ambientGraded.proj j x ∈
        C.ambientGraded.piece (j + (k : ℤ)) := by
      have hhom := MvPolynomial.homogeneousComponent_isHomogeneous k f
      change ∀ m ≠ j + (k : ℤ),
        (C.phiXi (MvPolynomial.homogeneousComponent k f) * AddMonoidAlgebra.single j (x.coeff j)).coeff m = 0
      intro m hm
      rw [C.phiXi_of_isHomogeneous hhom, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by omega)
    rw [C.ambientGraded.proj_of_mem hmem_piece]
    split_ifs
    · exact C.nSubmodule.smul_mem _ (ih j)
    · exact C.nSubmodule.zero_mem

/-- The finitely generated `GradedSModule ℂ C.R_idx` whose `n`-th twist computes
`CechH r (bihomSliceModule P hP k_seg (p + n K α) (q + n K β))`. -/
noncomputable def N_mod : GradedSModule ℂ C.R_idx where
  carrier := C.nSubmodule
  moduleK := (C.nSubmodule.restrictScalars ℂ).module
  moduleS := C.nSubmodule.module
  isScalarTower :=
    { smul_assoc := fun c f x => Subtype.ext (smul_assoc c f x.1) }
  piece d := (C.ambientGraded.piece d).comap (C.nSubmodule.restrictScalars ℂ).subtype
  proj d :=
    { toFun := fun x => ⟨C.ambientGraded.proj d x.1, C.nSubmodule_isGraded d x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
  proj_mem d x := C.ambientGraded.proj_mem d x.1
  proj_of_mem {d d' x} hx := Subtype.ext (by
    change C.ambientGraded.proj d' x.1 = (if d' = d then x else 0).1
    have h1 : x.1 ∈ C.ambientGraded.piece d := hx
    rw [C.ambientGraded.proj_of_mem h1]
    split_ifs <;> rfl)
  proj_support x := by
    refine Set.Finite.subset (C.ambientGraded.proj_support x.1) fun d hd => ?_
    intro h0; apply hd; exact Subtype.ext h0
  sum_proj x s hs := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine C.ambientGraded.sum_proj x.1 s fun d hd => hs ?_
    intro h0; exact hd (congrArg Subtype.val h0))
  smul_X idx d {x} hx := C.ambientGraded.smul_X idx d hx

lemma N_mod_finite : Module.Finite (PolyRing ℂ C.R_idx) C.N_mod.carrier := by
  change Module.Finite (PolyRing ℂ C.R_idx) C.nSubmodule
  rw [Module.Finite.iff_fg]
  exact Submodule.fg_span (Set.finite_range C.nGen)

/-- Extract the underlying `AddMonoidAlgebra (FracP C.P) ℤ` element of `x : C.N_mod.carrier`. -/
noncomputable def nVal (x : C.N_mod.carrier) : AddMonoidAlgebra (FracP C.P) ℤ := x.1

/-- Extract the coefficient at `d : ℤ` of an element of `N_mod.carrier`. -/
noncomputable def nCoeff (d : ℤ) (x : C.N_mod.carrier) : FracP C.P :=
  (C.nVal x).coeff d

lemma nVal_smul (f : PolyRing ℂ C.R_idx) (x : C.N_mod.carrier) :
    C.nVal (f • x) = C.phiXi f * C.nVal x := rfl

lemma nVal_add (x y : C.N_mod.carrier) :
    C.nVal (x + y) = C.nVal x + C.nVal y := rfl

lemma nMod_smul_homog_piece {k : ℕ} {f : PolyRing ℂ C.R_idx} (hf : f.IsHomogeneous k)
    {d : ℤ} {x : C.N_mod.carrier} (hx : x ∈ C.N_mod.piece d) :
    f • x ∈ C.N_mod.piece (d + (k : ℤ)) := by
  have hx' : ∀ j ≠ d, (C.nVal x).coeff j = 0 := hx
  have hx_eq : C.nVal x = AddMonoidAlgebra.single d ((C.nVal x).coeff d) := by
    apply AddMonoidAlgebra.ext; ext j
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hj : j = d
    · subst hj; simp
    · rw [Finsupp.single_eq_of_ne hj, hx' j hj]
  change ∀ j ≠ d + (k : ℤ), (C.nVal (f • x)).coeff j = 0
  intro j hj
  rw [C.nVal_smul, C.phiXi_of_isHomogeneous hf, hx_eq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (by omega)

lemma nCoeff_smul_homog {k : ℕ} {f : PolyRing ℂ C.R_idx} (hf : f.IsHomogeneous k)
    {d : ℤ} {x : C.N_mod.carrier} (hx : x ∈ C.N_mod.piece d) :
    C.nCoeff (d + (k : ℤ)) (f • x) = MvPolynomial.aeval C.xi f * C.nCoeff d x := by
  have hx' : ∀ j ≠ d, (C.nVal x).coeff j = 0 := hx
  have hx_eq : C.nVal x = AddMonoidAlgebra.single d ((C.nVal x).coeff d) := by
    apply AddMonoidAlgebra.ext; ext j
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hj : j = d
    · subst hj; simp
    · rw [Finsupp.single_eq_of_ne hj, hx' j hj]
  change (C.nVal (f • x)).coeff (d + (k : ℤ)) = _
  rw [C.nVal_smul, C.phiXi_of_isHomogeneous hf, hx_eq, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single]
  have hcomm : (k : ℤ) + d = d + (k : ℤ) := add_comm _ _
  rw [hcomm]; simp [nCoeff]

lemma nCoeff_add (d : ℤ) (x y : C.N_mod.carrier) :
    C.nCoeff d (x + y) = C.nCoeff d x + C.nCoeff d y := by
  unfold nCoeff; rw [C.nVal_add, AddMonoidAlgebra.coeff_add]; rfl

lemma nCoeff_smul_C (d : ℤ) (k : ℂ) (x : C.N_mod.carrier) :
    C.nCoeff d ((MvPolynomial.C k : PolyRing ℂ C.R_idx) • x) = k • C.nCoeff d x := by
  unfold nCoeff
  rw [C.nVal_smul]
  have hC : C.phiXi (MvPolynomial.C k) = algebraMap ℂ (AddMonoidAlgebra (FracP C.P) ℤ) k :=
    MvPolynomial.aeval_C _ k
  rw [hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp

/-- Embed `LocDegZero (C.N_mod.twist n) τ` into `FracP C.P` (as `0` if `xiProd τ = 0`). -/
noncomputable def nLocToFrac (n : ℤ) {r : ℕ} (τ : Simplex C.R_idx r) :
    LocDegZero (C.N_mod.twist n) τ →ₗ[ℂ] FracP C.P where
  toFun x :=
    if C.xiProd τ = 0 then 0
    else
      let ax := x.prop.choose
      let mx := x.prop.choose_spec.choose
      C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx / (C.xiProd τ) ^ ax
  map_add' x y := by
    split_ifs with h0
    · simp
    · set ax := x.prop.choose
      set mx := x.prop.choose_spec.choose
      let mx₀ : C.N_mod.carrier := mx
      have hmx : mx₀ ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)) := by
        have h1 : mx₀ ∈ C.N_mod.piece ((ax : ℤ) * ((r : ℤ) + 1) + n) := x.prop.choose_spec.choose_spec.1
        rwa [add_comm] at h1
      have hx : x.val = LocalizedModule.mk mx (simplexPow ℂ τ ax) := x.prop.choose_spec.choose_spec.2
      set ay := y.prop.choose
      set my := y.prop.choose_spec.choose
      let my₀ : C.N_mod.carrier := my
      have hmy : my₀ ∈ C.N_mod.piece (n + (ay : ℤ) * ((r : ℤ) + 1)) := by
        have h1 : my₀ ∈ C.N_mod.piece ((ay : ℤ) * ((r : ℤ) + 1) + n) := y.prop.choose_spec.choose_spec.1
        rwa [add_comm] at h1
      have hy : y.val = LocalizedModule.mk my (simplexPow ℂ τ ay) := y.prop.choose_spec.choose_spec.2
      set axy := (x + y).prop.choose
      set mxy := (x + y).prop.choose_spec.choose
      let mxy₀ : C.N_mod.carrier := mxy
      have hmxy : mxy₀ ∈ C.N_mod.piece (n + (axy : ℤ) * ((r : ℤ) + 1)) := by
        have h1 : mxy₀ ∈ C.N_mod.piece ((axy : ℤ) * ((r : ℤ) + 1) + n) := (x + y).prop.choose_spec.choose_spec.1
        rwa [add_comm] at h1
      have hxy : (x + y).val = LocalizedModule.mk mxy (simplexPow ℂ τ axy) := (x + y).prop.choose_spec.choose_spec.2
      have hsum_val : (x + y).val =
          LocalizedModule.mk ((simplexProd ℂ τ ^ ay) • mx + (simplexProd ℂ τ ^ ax) • my)
            (simplexPow ℂ τ (ax + ay)) := by
        change x.val + y.val = _
        rw [hx, hy, LocalizedModule.mk_add_mk]
        congr 1; apply Subtype.ext; simp [simplexPow, pow_add]
      rcases LocalizedModule.mk_eq.mp (hxy.symm.trans hsum_val) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
      let D : ℤ := n + ((t + axy + ax + ay : ℕ) : ℤ) * ((r : ℤ) + 1)
      have hval : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ (ax + ay)) • mxy₀) =
          C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ axy) •
            ((simplexProd ℂ τ ^ ay) • mx₀ + (simplexProd ℂ τ ^ ax) • my₀)) :=
        congrArg (C.nCoeff D) ht
      have hhom : ∀ k : ℕ, (simplexProd ℂ τ ^ k).IsHomogeneous (k * (r + 1)) := fun k => by
        simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ τ).pow k
      have heval : ∀ k : ℕ, MvPolynomial.aeval C.xi (simplexProd ℂ τ ^ k) = (C.xiProd τ) ^ k := fun k => by
        rw [map_pow]; congr 1
        unfold simplexProd xiProd; rw [map_prod]; exact Finset.prod_congr rfl fun l _ => by simp
      have hD1 : D = (n + (axy : ℤ) * ((r : ℤ) + 1) + (((ax + ay) * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
        dsimp only [D]; push_cast; ring
      have hD3 : D = (n + ((ax + ay) : ℤ) * ((r : ℤ) + 1) + ((axy * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
        dsimp only [D]; push_cast; ring
      have hsum_piece : (simplexProd ℂ τ ^ ay) • mx₀ + (simplexProd ℂ τ ^ ax) • my₀ ∈
          C.N_mod.piece (n + ((ax + ay) : ℤ) * ((r : ℤ) + 1)) := by
        have h1 := C.nMod_smul_homog_piece (hhom ay) hmx
        have h2 := C.nMod_smul_homog_piece (hhom ax) hmy
        have heq1 : n + (ax : ℤ) * ((r : ℤ) + 1) + ((ay * (r + 1) : ℕ) : ℤ) =
            n + ((ax + ay) : ℤ) * ((r : ℤ) + 1) := by push_cast; ring
        have heq2 : n + (ay : ℤ) * ((r : ℤ) + 1) + ((ax * (r + 1) : ℕ) : ℤ) =
            n + ((ax + ay) : ℤ) * ((r : ℤ) + 1) := by push_cast; ring
        rw [heq1] at h1; rw [heq2] at h2
        exact (C.N_mod.piece _).add_mem h1 h2
      have hLHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ (ax + ay)) • mxy₀) =
          (C.xiProd τ) ^ t * ((C.xiProd τ) ^ (ax + ay) * C.nCoeff (n + (axy : ℤ) * ((r : ℤ) + 1)) mxy₀) := by
        rw [hD1, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom (ax + ay)) hmxy),
          C.nCoeff_smul_homog (hhom (ax + ay)) hmxy, heval, heval]
      have hRHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ axy) •
            ((simplexProd ℂ τ ^ ay) • mx₀ + (simplexProd ℂ τ ^ ax) • my₀)) =
          (C.xiProd τ) ^ t * ((C.xiProd τ) ^ axy *
            ((C.xiProd τ) ^ ay * C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀ +
             (C.xiProd τ) ^ ax * C.nCoeff (n + (ay : ℤ) * ((r : ℤ) + 1)) my₀)) := by
        rw [hD3, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom axy) hsum_piece),
          C.nCoeff_smul_homog (hhom axy) hsum_piece, heval, heval, C.nCoeff_add]
        congr 2
        have heq1 : n + ((ax + ay) : ℤ) * ((r : ℤ) + 1) =
            (n + (ax : ℤ) * ((r : ℤ) + 1)) + ((ay * (r + 1) : ℕ) : ℤ) := by push_cast; ring
        have heq2 : n + ((ax + ay) : ℤ) * ((r : ℤ) + 1) =
            (n + (ay : ℤ) * ((r : ℤ) + 1)) + ((ax * (r + 1) : ℕ) : ℤ) := by push_cast; ring
        have h1 : C.nCoeff (n + ((ax + ay) : ℤ) * ((r : ℤ) + 1)) ((simplexProd ℂ τ ^ ay) • mx₀) =
            (C.xiProd τ) ^ ay * C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀ := by
          rw [heq1]; exact (C.nCoeff_smul_homog (hhom ay) hmx).trans (by rw [heval])
        have h2 : C.nCoeff (n + ((ax + ay) : ℤ) * ((r : ℤ) + 1)) ((simplexProd ℂ τ ^ ax) • my₀) =
            (C.xiProd τ) ^ ax * C.nCoeff (n + (ay : ℤ) * ((r : ℤ) + 1)) my₀ := by
          rw [heq2]; exact (C.nCoeff_smul_homog (hhom ax) hmy).trans (by rw [heval])
        rw [h1, h2]
      rw [hLHS, hRHS] at hval
      have hcancel := mul_left_cancel₀ (pow_ne_zero t h0) hval
      rw [pow_add] at hcancel
      change C.nCoeff (n + (axy : ℤ) * ((r : ℤ) + 1)) mxy₀ / (C.xiProd τ) ^ axy =
        C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀ / (C.xiProd τ) ^ ax +
        C.nCoeff (n + (ay : ℤ) * ((r : ℤ) + 1)) my₀ / (C.xiProd τ) ^ ay
      rw [div_add_div _ _ (pow_ne_zero ax h0) (pow_ne_zero ay h0),
        div_eq_div_iff (pow_ne_zero axy h0) (mul_ne_zero (pow_ne_zero ax h0) (pow_ne_zero ay h0))]
      linear_combination hcancel
  map_smul' k x := by
    split_ifs with h0
    · simp
    · set ax := x.prop.choose
      set mx := x.prop.choose_spec.choose
      let mx₀ : C.N_mod.carrier := mx
      have hmx : mx₀ ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)) := by
        have h1 : mx₀ ∈ C.N_mod.piece ((ax : ℤ) * ((r : ℤ) + 1) + n) := x.prop.choose_spec.choose_spec.1
        rwa [add_comm] at h1
      have hx : x.val = LocalizedModule.mk mx (simplexPow ℂ τ ax) := x.prop.choose_spec.choose_spec.2
      set akx := (k • x).prop.choose
      set mkx := (k • x).prop.choose_spec.choose
      let mkx₀ : C.N_mod.carrier := mkx
      have hmkx : mkx₀ ∈ C.N_mod.piece (n + (akx : ℤ) * ((r : ℤ) + 1)) := by
        have h1 : mkx₀ ∈ C.N_mod.piece ((akx : ℤ) * ((r : ℤ) + 1) + n) := (k • x).prop.choose_spec.choose_spec.1
        rwa [add_comm] at h1
      have hkx : (k • x).val = LocalizedModule.mk mkx (simplexPow ℂ τ akx) := (k • x).prop.choose_spec.choose_spec.2
      let ck : PolyRing ℂ C.R_idx := MvPolynomial.C k
      have hkx_val : (k • x).val = LocalizedModule.mk (ck • mx) (simplexPow ℂ τ ax) := by
        change ck • x.val = _; rw [hx, LocalizedModule.smul'_mk]
      rcases LocalizedModule.mk_eq.mp (hkx.symm.trans hkx_val) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
      let D : ℤ := n + ((t + akx + ax : ℕ) : ℤ) * ((r : ℤ) + 1)
      have hval : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax) • mkx₀) =
          C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ akx) • (ck • mx₀)) :=
        congrArg (C.nCoeff D) ht
      have hhom : ∀ j : ℕ, (simplexProd ℂ τ ^ j).IsHomogeneous (j * (r + 1)) := fun j => by
        simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ τ).pow j
      have heval : ∀ j : ℕ, MvPolynomial.aeval C.xi (simplexProd ℂ τ ^ j) = (C.xiProd τ) ^ j := fun j => by
        rw [map_pow]; congr 1
        unfold simplexProd xiProd; rw [map_prod]; exact Finset.prod_congr rfl fun l _ => by simp
      have hck_piece : ck • mx₀ ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)) := by
        have h1 := C.nMod_smul_homog_piece (MvPolynomial.isHomogeneous_C _ k) hmx
        simpa [ck] using h1
      have hD1 : D = (n + (akx : ℤ) * ((r : ℤ) + 1) + ((ax * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
        dsimp only [D]; push_cast; ring
      have hD2 : D = (n + (ax : ℤ) * ((r : ℤ) + 1) + ((akx * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
        dsimp only [D]; push_cast; ring
      have hLHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax) • mkx₀) =
          (C.xiProd τ) ^ t * ((C.xiProd τ) ^ ax * C.nCoeff (n + (akx : ℤ) * ((r : ℤ) + 1)) mkx₀) := by
        rw [hD1, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom ax) hmkx),
          C.nCoeff_smul_homog (hhom ax) hmkx, heval, heval]
      have hRHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ akx) • (ck • mx₀)) =
          (C.xiProd τ) ^ t * ((C.xiProd τ) ^ akx * (k • C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀)) := by
        rw [hD2, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom akx) hck_piece),
          C.nCoeff_smul_homog (hhom akx) hck_piece, heval, heval, C.nCoeff_smul_C]
      rw [hLHS, hRHS] at hval
      have hcancel := mul_left_cancel₀ (pow_ne_zero t h0) hval
      dsimp only [RingHom.id_apply]
      change C.nCoeff (n + (akx : ℤ) * ((r : ℤ) + 1)) mkx₀ / (C.xiProd τ) ^ akx =
        k • (C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀ / (C.xiProd τ) ^ ax)
      rw [← smul_div_assoc, div_eq_div_iff (pow_ne_zero akx h0) (pow_ne_zero ax h0)]
      rw [Algebra.smul_def] at hcancel ⊢
      linear_combination hcancel
lemma nLocToFrac_mk (n : ℤ) {r : ℕ} (τ : Simplex C.R_idx r) (h0 : C.xiProd τ ≠ 0)
    (x : LocDegZero (C.N_mod.twist n) τ) (ax : ℕ) (mx : C.N_mod.carrier)
    (hmx : mx ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)))
    (hx : x.val = LocalizedModule.mk (M := (C.N_mod.twist n).carrier) mx (simplexPow ℂ τ ax)) :
    C.nLocToFrac n τ x = C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx / (C.xiProd τ) ^ ax := by
  unfold nLocToFrac
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  set ax' := x.prop.choose
  set mx' := x.prop.choose_spec.choose
  let mx₀' : C.N_mod.carrier := mx'
  have hmx' : mx₀' ∈ C.N_mod.piece (n + (ax' : ℤ) * ((r : ℤ) + 1)) := by
    have h1 : mx₀' ∈ C.N_mod.piece ((ax' : ℤ) * ((r : ℤ) + 1) + n) := x.prop.choose_spec.choose_spec.1
    rwa [add_comm] at h1
  have hx' : x.val = LocalizedModule.mk mx' (simplexPow ℂ τ ax') := x.prop.choose_spec.choose_spec.2
  rcases LocalizedModule.mk_eq.mp (hx'.symm.trans hx) with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
  let D : ℤ := n + ((t + ax' + ax : ℕ) : ℤ) * ((r : ℤ) + 1)
  have hval : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax) • mx₀') =
      C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax') • mx) := congrArg (C.nCoeff D) ht
  have hhom : ∀ j : ℕ, (simplexProd ℂ τ ^ j).IsHomogeneous (j * (r + 1)) := fun j => by
    simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ τ).pow j
  have heval : ∀ j : ℕ, MvPolynomial.aeval C.xi (simplexProd ℂ τ ^ j) = (C.xiProd τ) ^ j := fun j => by
    rw [map_pow]; congr 1
    unfold simplexProd xiProd; rw [map_prod]; exact Finset.prod_congr rfl fun l _ => by simp
  have hD1 : D = (n + (ax' : ℤ) * ((r : ℤ) + 1) + ((ax * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
    dsimp only [D]; push_cast; ring
  have hD2 : D = (n + (ax : ℤ) * ((r : ℤ) + 1) + ((ax' * (r + 1) : ℕ) : ℤ)) + ((t * (r + 1) : ℕ) : ℤ) := by
    dsimp only [D]; push_cast; ring
  have hLHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax) • mx₀') =
      (C.xiProd τ) ^ t * ((C.xiProd τ) ^ ax * C.nCoeff (n + (ax' : ℤ) * ((r : ℤ) + 1)) mx₀') := by
    rw [hD1, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom ax) hmx'),
      C.nCoeff_smul_homog (hhom ax) hmx', heval, heval]
  have hRHS : C.nCoeff D ((simplexProd ℂ τ ^ t) • (simplexProd ℂ τ ^ ax') • mx) =
      (C.xiProd τ) ^ t * ((C.xiProd τ) ^ ax' * C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx) := by
    rw [hD2, C.nCoeff_smul_homog (hhom t) (C.nMod_smul_homog_piece (hhom ax') hmx),
      C.nCoeff_smul_homog (hhom ax') hmx, heval, heval]
  rw [hLHS, hRHS] at hval
  have hcancel := mul_left_cancel₀ (pow_ne_zero t h0) hval
  rw [div_eq_div_iff (pow_ne_zero ax' h0) (pow_ne_zero ax h0)]
  linear_combination hcancel

lemma nLocToFrac_injective (n : ℤ) {r : ℕ} (τ : Simplex C.R_idx r) :
    Function.Injective (C.nLocToFrac n τ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply LocDegZero.ext
  rw [show (0 : LocDegZero (C.N_mod.twist n) τ).val = LocalizedModule.mk 0 1 from
    (LocalizedModule.zero_mk 1).symm]
  rcases x.prop with ⟨ax, mx, hmx, hxx⟩
  let mx₀ : C.N_mod.carrier := mx
  have hmx₀ : mx₀ ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)) := by
    have h1 : mx₀ ∈ C.N_mod.piece ((ax : ℤ) * ((r : ℤ) + 1) + n) := hmx
    rwa [add_comm] at h1
  rw [hxx, LocalizedModule.mk_eq]
  by_cases h0 : C.xiProd τ = 0
  · refine ⟨simplexPow ℂ τ 1, ?_⟩
    apply Subtype.ext
    change C.phiXi (simplexProd ℂ τ ^ 1) * (C.phiXi 1 * C.nVal mx₀) =
      C.phiXi (simplexProd ℂ τ ^ 1) * (C.phiXi (simplexProd ℂ τ ^ ax) * 0)
    rw [pow_one, C.phiXi_simplexProd, h0, AddMonoidAlgebra.single_zero, zero_mul, zero_mul]
  · rw [C.nLocToFrac_mk n τ h0 x ax mx₀ hmx₀ hxx, div_eq_zero_iff] at hx
    have hc0 : C.nCoeff (n + (ax : ℤ) * ((r : ℤ) + 1)) mx₀ = 0 :=
      hx.resolve_right (pow_ne_zero ax h0)
    have hmx0 : mx = 0 := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext; ext j
      change (C.nVal mx₀).coeff j = 0
      by_cases hj : j = n + (ax : ℤ) * ((r : ℤ) + 1)
      · subst hj; exact hc0
      · exact hmx₀ j hj
    refine ⟨1, ?_⟩
    rw [hmx0]; simp

lemma nLocToFrac_resMap (n : ℤ) {r : ℕ} (τ : Simplex C.R_idx (r + 1)) (j : Fin (r + 2))
    (h0 : C.xiProd τ ≠ 0) (x : LocDegZero (C.N_mod.twist n) (face τ j)) :
    C.nLocToFrac n τ (LocDegZero.resMap (C.N_mod.twist n) τ j x) =
      C.nLocToFrac n (face τ j) x := by
  have hprod_eq := C.xiProd_eq_mul_face τ j
  have hxj : C.xi (τ j) ≠ 0 := fun h => h0 (by rw [hprod_eq, h, zero_mul])
  have hface : C.xiProd (face τ j) ≠ 0 := fun h => h0 (by rw [hprod_eq, h, mul_zero])
  rcases x.prop with ⟨ax, mx, hmx, hxx⟩
  let mx₀ : C.N_mod.carrier := mx
  have hmx₀ : mx₀ ∈ C.N_mod.piece (n + (ax : ℤ) * ((r : ℤ) + 1)) := by
    have h1 : mx₀ ∈ C.N_mod.piece ((ax : ℤ) * ((r : ℤ) + 1) + n) := hmx
    rwa [add_comm] at h1
  have hhom_X : ((MvPolynomial.X (τ j) : PolyRing ℂ C.R_idx) ^ ax).IsHomogeneous ax := by
    simpa [Nat.mul_one] using (MvPolynomial.isHomogeneous_X ℂ (τ j)).pow ax
  have hres_piece : ((MvPolynomial.X (τ j) : PolyRing ℂ C.R_idx) ^ ax) • mx₀ ∈
      C.N_mod.piece (n + (ax : ℤ) * (((r + 1 : ℕ) : ℤ) + 1)) := by
    have h1 := C.nMod_smul_homog_piece hhom_X hmx₀
    have heq : n + (ax : ℤ) * ((r : ℤ) + 1) + (ax : ℤ) = n + (ax : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) := by
      push_cast; ring
    rwa [heq] at h1
  have hres_val : (LocDegZero.resMap (C.N_mod.twist n) τ j x).val =
      LocalizedModule.mk (M := (C.N_mod.twist n).carrier)
        (((MvPolynomial.X (τ j) : PolyRing ℂ C.R_idx) ^ ax) • mx₀) (simplexPow ℂ τ ax) := by
    change LocDegZero.resLoc _ τ j x.val = _
    rw [hxx, LocDegZero.resLoc_mk]; rfl
  rw [C.nLocToFrac_mk n τ h0 _ ax _ hres_piece hres_val,
    C.nLocToFrac_mk n (face τ j) hface x ax mx₀ hmx₀ hxx]
  have heq : n + (ax : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) = (n + (ax : ℤ) * ((r : ℤ) + 1)) + (ax : ℤ) := by
    push_cast; ring
  rw [heq, C.nCoeff_smul_homog hhom_X hmx₀, map_pow, MvPolynomial.aeval_X, hprod_eq, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero ax hxj)]

/-- Image of `LocDegZero (bihomSliceModule P hP k_seg (p + m K α) (q + m K β)) σ` in `FracP P`. -/
noncomputable def S_sigma (m : ℤ) {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx) :
    Submodule ℂ (FracP C.P) :=
  LinearMap.range (locToFrac C.P C.hP (C.p + m * (C.K : ℤ) * C.α) (C.q + m * (C.K : ℤ) * C.β) σ)

/-- Membership criterion for `S_sigma m σ`: any bihomogeneous polynomial `F` of the matching
bidegree divided by `u_σ ^ d` lies in `S_sigma m σ`. -/
lemma mem_S_sigma_of_bihom (m : ℤ) {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (d : ℕ) (F : BihomRing N M_gen)
    (hnnx : 0 ≤ (C.p + m * (C.K : ℤ) * C.α) + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ))
    (hnny : 0 ≤ (C.q + m * (C.K : ℤ) * C.β) + (d : ℤ) * ((q_idx : ℤ) + 1))
    (hF : IsBihomogeneous F
      ((C.p + m * (C.K : ℤ) * C.α) + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
      ((C.q + m * (C.K : ℤ) * C.β) + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat) :
    fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d ∈
      C.S_sigma m σ := by
  let M_m := bihomSliceModule C.P C.hP k_seg (C.p + m * (C.K : ℤ) * C.α) (C.q + m * (C.K : ℤ) * C.β)
  let dx := ((C.p + m * (C.K : ℤ) * C.α) + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
  let dy := ((C.q + m * (C.K : ℤ) * C.β) + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat
  have hmem_sub : Ideal.Quotient.mk C.P F ∈
      bihomSliceSubmodule C.P C.hP k_seg (C.p + m * (C.K : ℤ) * C.α) (C.q + m * (C.K : ℤ) * C.β) := by
    intro d₁ d₂ hne
    rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hF] at hne
    split_ifs at hne with heq
    · exact ⟨(d : ℤ) * ((q_idx : ℤ) + 1),
        by rw [heq.1, Int.toNat_of_nonneg hnnx],
        by rw [heq.2, Int.toNat_of_nonneg hnny]⟩
    · exact absurd (map_zero _) hne
  let mx : bihomSliceSubmodule C.P C.hP k_seg (C.p + m * (C.K : ℤ) * C.α) (C.q + m * (C.K : ℤ) * C.β) :=
    ⟨Ideal.Quotient.mk C.P F, hmem_sub⟩
  have hmx_piece : (mx : M_m.carrier) ∈ M_m.piece ((d : ℤ) * ((q_idx : ℤ) + 1)) := by
    refine ⟨fun _ => ?_, fun hnot => absurd ⟨hnnx, hnny⟩ hnot⟩
    change bihomQuotProj C.P C.hP _ _ (Ideal.Quotient.mk C.P F) = Ideal.Quotient.mk C.P F
    rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hF]
    simp
  let x : LocDegZero M_m σ := ⟨LocalizedModule.mk mx (simplexPow ℂ σ d), ⟨d, mx, hmx_piece, rfl⟩⟩
  refine ⟨x, ?_⟩
  rw [locToFrac_mk C.P C.hP _ _ σ hu x d mx rfl]
  rfl

lemma S_sigma_mono_face (m : ℤ) {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) (q_idx + 1))
    (j : Fin (q_idx + 2)) (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) :
    C.S_sigma m (face σ j) ≤ C.S_sigma m σ := by
  rintro v ⟨x, rfl⟩
  exact ⟨LocDegZero.resMap _ σ j x, locToFrac_resMap C.P C.hP _ _ σ j hu x⟩

/-- Multiplying by `C.xi idx` maps `S_sigma m σ` into `S_sigma (m + 1) σ`. -/
lemma S_sigma_mul_xi (m : ℤ) {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (idx : Fin (C.R_idx + 1)) {v : FracP C.P} (hv : v ∈ C.S_sigma m σ) :
    C.xi idx * v ∈ C.S_sigma (m + 1) σ := by
  have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
  let ν := (C.eIdx idx).1
  let a := (C.eIdx idx).2
  let ν₀ := σ 0
  have hprod_split : simplexProd ℂ σ =
      (MvPolynomial.X ν₀ : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) *
        (∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)) := by
    unfold simplexProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
  let rest_σ : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)
  have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
    intro hmem; apply hu; rw [hprod_split, map_mul]; exact C.P.mul_mem_right _ hmem
  have hrest_hom : rest_σ.IsHomogeneous q_idx := by
    have hcard : (Finset.univ.erase (0 : Fin (q_idx + 1))).card = q_idx := by simp
    rw [← hcard]
    have hprod_hom : ∀ S : Finset (Fin (q_idx + 1)),
        (∏ l ∈ S, (MvPolynomial.X (σ l) : PolyRing ℂ (weightedSegreDim N M_gen k_seg))).IsHomogeneous S.card := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert b S hb ih =>
        rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_comm S.card 1]
        exact (MvPolynomial.isHomogeneous_X ℂ (σ b)).mul ih
    exact hprod_hom _
  -- Represent `v = F / u_σ^d` where `F` is bihomogeneous of the matching bidegree.
  rcases hv with ⟨x, rfl⟩
  rcases x.prop with ⟨d, mx, hmx, hx⟩
  rw [locToFrac_mk C.P C.hP _ _ σ hu x d mx hx]
  let pm := C.p + m * (C.K : ℤ) * C.α
  let qm := C.q + m * (C.K : ℤ) * C.β
  have hmx_proj : (bihomSliceModule C.P C.hP k_seg pm qm).proj ((d : ℤ) * ((q_idx : ℤ) + 1)) mx = mx := by
    have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg pm qm)
      (d' := (d : ℤ) * ((q_idx : ℤ) + 1)) hmx
    simpa only [↓reduceIte] using h1
  let mx' : bihomSliceSubmodule C.P C.hP k_seg pm qm := mx
  have hmx_val : mx'.1 = (bihomSliceProjFun C.P C.hP k_seg pm qm ((d : ℤ) * ((q_idx : ℤ) + 1)) mx').1 :=
    congrArg Subtype.val hmx_proj.symm
  rw [bihomSliceProjFun_val] at hmx_val
  by_cases hnn : 0 ≤ pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) ∧
                 0 ≤ qm + (d : ℤ) * ((q_idx : ℤ) + 1)
  · rw [ite_eq_left_iff.mpr (fun hnot => absurd hnn hnot)] at hmx_val
    rcases Ideal.Quotient.mk_surjective mx'.1 with ⟨G, hG⟩
    let F := bihomComponent (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
      (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat G
    have hF_mk : Ideal.Quotient.mk C.P F = mx.1 := by
      rw [hmx_val, ← hG, bihomQuotProj_mk]
    have hF_bihom : IsBihomogeneous F
        (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
        (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat := bihomComponent_isBihomogeneous _ _ _
    -- Represent `w a` on `ν₀`: `cechH0ToFrac (w a) = P_{ν₀, a} / u_{ν₀}^{e_a}`.
    let ea := cartierRepExp (C.w a) ν₀
    by_cases hnna : 0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ) ∧
                    0 ≤ ((C.K : ℤ) * C.β - 1) + (ea : ℤ)
    · have hPa_bihom : IsBihomogeneous (cartierRepPoly (C.w a) ν₀)
          (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat
          (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat := by
        dsimp only [cartierRepPoly]
        rw [ite_eq_left_iff.mpr (fun hnot => absurd hnna hnot)]
        exact bihomComponent_isBihomogeneous _ _ _
      let num : BihomRing N M_gen :=
        weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) *
          cartierRepPoly (C.w a) ν₀ *
          (weightedSegreEmb N M_gen k_seg rest_σ) ^ ea * F
      have hnnx' : 0 ≤ (C.p + (m + 1) * (C.K : ℤ) * C.α) +
          (((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
        have h1 := hnn.1; have h2 := hnna.1
        have hq : (0 : ℤ) ≤ (ea : ℤ) * (q_idx : ℤ) * (k_seg : ℤ) := by positivity
        dsimp only [pm] at h1; push_cast; linarith
      have hnny' : 0 ≤ (C.q + (m + 1) * (C.K : ℤ) * C.β) +
          ((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
        have h1 := hnn.2; have h2 := hnna.2
        have hq : (0 : ℤ) ≤ (ea : ℤ) * (q_idx : ℤ) := by positivity
        dsimp only [qm] at h1; push_cast; linarith
      have hnum_bihom : IsBihomogeneous num
          ((C.p + (m + 1) * (C.K : ℤ) * C.α) + (((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
          ((C.q + (m + 1) * (C.K : ℤ) * C.β) + ((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
        have huν_b : IsBihomogeneous (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) k_seg 1 := by
          simpa [Nat.one_mul] using
            (weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
              (MvPolynomial.isHomogeneous_X ℂ ν))
        have hrest_b : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg rest_σ) ^ ea)
            (ea * (q_idx * k_seg)) (ea * q_idx) := by
          have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hrest_hom
          simpa [Nat.mul_comm] using h1.pow ea
        have hmul := ((huν_b.mul hPa_bihom).mul hrest_b).mul hF_bihom
        have hdx : k_seg + (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat +
            ea * (q_idx * k_seg) + (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat =
            ((C.p + (m + 1) * (C.K : ℤ) * C.α) + (((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat := by
          have hZ : ((k_seg + (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat +
              ea * (q_idx * k_seg) + (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat : ℕ) : ℤ) =
              (C.p + (m + 1) * (C.K : ℤ) * C.α) + (((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
            push_cast
            rw [Int.toNat_of_nonneg hnna.1, Int.toNat_of_nonneg hnn.1]
            dsimp only [pm]; ring
          omega
        have hdy : 1 + (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat +
            ea * q_idx + (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat =
            ((C.q + (m + 1) * (C.K : ℤ) * C.β) + ((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
          have hZ : ((1 + (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat +
              ea * q_idx + (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat : ℕ) : ℤ) =
              (C.q + (m + 1) * (C.K : ℤ) * C.β) + ((d + ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
            push_cast
            rw [Int.toNat_of_nonneg hnna.2, Int.toNat_of_nonneg hnn.2]
            dsimp only [qm]; ring
          omega
        rwa [hdx, hdy] at hmul
      have hmem := C.mem_S_sigma_of_bihom (m + 1) σ hu (d + ea) num hnnx' hnny' hnum_bihom
      have heq_val : C.xi idx * (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P) mx.1 /
          (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) =
          fracPMap C.P num / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ (d + ea) := by
        dsimp only [xi, num]
        rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a) ν₀ huν₀, ← hF_mk]
        change fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) *
            (fracPMap C.P (cartierRepPoly (C.w a) ν₀) /
              (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ ea) *
            (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) = _
        have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
          fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
        have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
          fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
        have hprod_f : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) =
            fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
              fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) := by
          rw [hprod_split, map_mul, map_mul]
        simp only [map_mul, map_pow, pow_add]
        rw [hprod_f, mul_pow]
        have hrest_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) ≠ 0 := by
          intro h; apply hu_ne; rw [hprod_f, h, mul_zero]
        field_simp [pow_ne_zero d (mul_ne_zero huν₀_ne hrest_ne), pow_ne_zero ea huν₀_ne, pow_ne_zero ea hrest_ne]; ring
      rwa [heq_val]
    · -- Otherwise `cartierRepPoly (C.w a) ν₀ ∈ C.P`, so `C.xi idx = 0`!
      have hPa0 : fracPMap C.P (cartierRepPoly (C.w a) ν₀) = 0 := by
        rw [fracPMap_eq_zero_iff]
        have hmk : Ideal.Quotient.mk C.P (cartierRepPoly (C.w a) ν₀) = 0 := by
          rw [cartierRepPoly_mk]
          have hmem := ((C.w a).1 (vertexSimplex ν₀)).prop.choose_spec.choose_spec.1
          have hproj : (bihomSliceModule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1)).proj
              ((ea : ℤ) * ((0 : ℕ) + 1)) (cartierRepMod (C.w a) ν₀) = cartierRepMod (C.w a) ν₀ := by
            have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg _ _)
              (d' := (ea : ℤ) * ((0 : ℕ) + 1)) hmem
            simpa only [ea, cartierRepExp, cartierRepMod, ↓reduceIte] using h1
          let m' : bihomSliceSubmodule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1) :=
            cartierRepMod (C.w a) ν₀
          have hval : m'.1 = (bihomSliceProjFun C.P C.hP k_seg _ _ ((ea : ℤ) * ((0 : ℕ) + 1)) m').1 :=
            congrArg Subtype.val hproj.symm
          rw [bihomSliceProjFun_val] at hval
          have hnot : ¬ (0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + ((ea : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ) ∧
              0 ≤ ((C.K : ℤ) * C.β - 1) + ((ea : ℤ) * ((0 : ℕ) + 1))) := by simpa [ea] using hnna
          rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot)] at hval
          exact hval
        exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
      have hxi0 : C.xi idx = 0 := by
        dsimp only [xi]
        rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a) ν₀ huν₀, hPa0, zero_div, mul_zero]
      rw [hxi0, zero_mul]
      exact (C.S_sigma (m + 1) σ).zero_mem
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnn)] at hmx_val
    have hmx0 : mx.1 = 0 := hmx_val
    rw [hmx0, map_zero, zero_div, mul_zero]
    exact (C.S_sigma (m + 1) σ).zero_mem

lemma S_sigma_mul_xiProd_pow (m : ℤ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (k : ℕ) {v : FracP C.P} (hv : v ∈ C.S_sigma m σ) :
    (C.xiProd τ) ^ k * v ∈ C.S_sigma (m + (k : ℤ) * ((p_idx : ℤ) + 1)) σ := by
  have h1 : ∀ (m' : ℤ) (v' : FracP C.P), v' ∈ C.S_sigma m' σ →
      C.xiProd τ * v' ∈ C.S_sigma (m' + ((p_idx : ℤ) + 1)) σ := by
    intro m' v' hv'
    have hfin : ∀ (S : Finset (Fin (p_idx + 1))),
        (∏ l ∈ S, C.xi (τ l)) * v' ∈ C.S_sigma (m' + (S.card : ℤ)) σ := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using hv'
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_assoc]
        have hstep := C.S_sigma_mul_xi (m' + (S.card : ℤ)) σ hu (τ a) ih
        have heq : m' + (S.card : ℤ) + 1 = m' + ((S.card + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at hstep
    simpa [xiProd] using hfin Finset.univ
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hstep := h1 (m + (k : ℤ) * ((p_idx : ℤ) + 1)) _ ih
    have heq : m + (k : ℤ) * ((p_idx : ℤ) + 1) + ((p_idx : ℤ) + 1) =
        m + ((k + 1 : ℕ) : ℤ) * ((p_idx : ℤ) + 1) := by push_cast; ring
    rwa [heq] at hstep

/-- Every homogeneous element `x ∈ C.N_mod.piece m` has coefficient `C.nCoeff m x ∈ C.S_sigma m σ`. -/
lemma nGen_mem_S_sigma {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (idx : Fin (C.R_idx + 1)) :
    (C.nGen idx).coeff (C.d₀ : ℤ) ∈ C.S_sigma (C.d₀ : ℤ) σ := by
  dsimp only [nGen]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  let ν := (C.eIdx idx).1
  let a := (C.eIdx idx).2
  by_cases huν : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν) ∉ C.P
  · have htriv := C.trivH_spec ν huν
    -- First show `fracPMap P (trivH ν) / 1`... wait: `trivH ν` has bidegree `(p + d₀ k_seg, q + d₀)`,
    -- and multiplying by `(w a)^d₀` (which has bidegree `d₀*(K α - k_seg, K β - 1)`) gives bidegree `(p + d₀ K α, q + d₀ K β)`!
    -- Even easier: `trivH ν * (w a)^d₀` on `ν₀ = σ 0` is `(trivH ν * (P_{ν₀, a})^d₀ * (rest_σ)^(d₀ * e_a)) / u_σ^(d₀ * e_a)`!
    have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
    let ν₀ := σ 0
    have hprod_split : simplexProd ℂ σ =
        (MvPolynomial.X ν₀ : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) *
          (∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)) := by
      unfold simplexProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
    let rest_σ : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
      ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)
    have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
      intro hmem; apply hu; rw [hprod_split, map_mul]; exact C.P.mul_mem_right _ hmem
    have hrest_hom : rest_σ.IsHomogeneous q_idx := by
      have hcard : (Finset.univ.erase (0 : Fin (q_idx + 1))).card = q_idx := by simp
      rw [← hcard]
      have hprod_hom : ∀ S : Finset (Fin (q_idx + 1)),
          (∏ l ∈ S, (MvPolynomial.X (σ l) : PolyRing ℂ (weightedSegreDim N M_gen k_seg))).IsHomogeneous S.card := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | insert b S hb ih =>
          rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_comm S.card 1]
          exact (MvPolynomial.isHomogeneous_X ℂ (σ b)).mul ih
      exact hprod_hom _
    let ea := cartierRepExp (C.w a) ν₀
    by_cases hnna : 0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ) ∧
                    0 ≤ ((C.K : ℤ) * C.β - 1) + (ea : ℤ)
    · have hPa_bihom : IsBihomogeneous (cartierRepPoly (C.w a) ν₀)
          (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat
          (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat := by
        dsimp only [cartierRepPoly]
        rw [ite_eq_left_iff.mpr (fun hnot => absurd hnna hnot)]
        exact bihomComponent_isBihomogeneous _ _ _
      let num : BihomRing N M_gen :=
        C.trivH ν * (cartierRepPoly (C.w a) ν₀) ^ C.d₀ *
          (weightedSegreEmb N M_gen k_seg rest_σ) ^ (C.d₀ * ea)
      have hnnx' : 0 ≤ (C.p + (C.d₀ : ℤ) * (C.K : ℤ) * C.α) +
          (((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
        have h1 := htriv.2.1; have h2 := hnna.1
        have h3 : (0 : ℤ) ≤ (C.d₀ : ℤ) * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg _) h2
        have h4 : (0 : ℤ) ≤ (C.d₀ : ℤ) * (ea : ℤ) * (q_idx : ℤ) * (k_seg : ℤ) := by positivity
        push_cast; linarith
      have hnny' : 0 ≤ (C.q + (C.d₀ : ℤ) * (C.K : ℤ) * C.β) +
          ((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
        have h1 := htriv.2.2.1; have h2 := hnna.2
        have h3 : (0 : ℤ) ≤ (C.d₀ : ℤ) * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg _) h2
        have h4 : (0 : ℤ) ≤ (C.d₀ : ℤ) * (ea : ℤ) * (q_idx : ℤ) := by positivity
        push_cast; linarith
      have hnum_bihom : IsBihomogeneous num
          ((C.p + (C.d₀ : ℤ) * (C.K : ℤ) * C.α) + (((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
          ((C.q + (C.d₀ : ℤ) * (C.K : ℤ) * C.β) + ((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
        have hPa_pow : IsBihomogeneous ((cartierRepPoly (C.w a) ν₀) ^ C.d₀)
            (C.d₀ * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat)
            (C.d₀ * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat) := by
          simpa [Nat.mul_comm] using hPa_bihom.pow C.d₀
        have hrest_b : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg rest_σ) ^ (C.d₀ * ea))
            ((C.d₀ * ea) * (q_idx * k_seg)) ((C.d₀ * ea) * q_idx) := by
          have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hrest_hom
          simpa [Nat.mul_comm] using h1.pow (C.d₀ * ea)
        have hmul := (htriv.1.mul hPa_pow).mul hrest_b
        have hdx : (C.p + (C.d₀ : ℤ) * (k_seg : ℤ)).toNat +
            C.d₀ * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat +
            C.d₀ * ea * (q_idx * k_seg) =
            ((C.p + (C.d₀ : ℤ) * (C.K : ℤ) * C.α) + (((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat := by
          have hZ : (((C.p + (C.d₀ : ℤ) * (k_seg : ℤ)).toNat +
              C.d₀ * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat +
              C.d₀ * ea * (q_idx * k_seg) : ℕ) : ℤ) =
              (C.p + (C.d₀ : ℤ) * (C.K : ℤ) * C.α) + (((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
            push_cast
            rw [Int.toNat_of_nonneg htriv.2.1, Int.toNat_of_nonneg hnna.1]; ring
          omega
        have hdy : (C.q + (C.d₀ : ℤ)).toNat +
            C.d₀ * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat + C.d₀ * ea * q_idx =
            ((C.q + (C.d₀ : ℤ) * (C.K : ℤ) * C.β) + ((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
          have hZ : (((C.q + (C.d₀ : ℤ)).toNat +
              C.d₀ * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat + C.d₀ * ea * q_idx : ℕ) : ℤ) =
              (C.q + (C.d₀ : ℤ) * (C.K : ℤ) * C.β) + ((C.d₀ * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
            push_cast
            rw [Int.toNat_of_nonneg htriv.2.2.1, Int.toNat_of_nonneg hnna.2]; ring
          omega
        rwa [hdx, hdy] at hmul
      have hmem := C.mem_S_sigma_of_bihom (C.d₀ : ℤ) σ hu (C.d₀ * ea) num hnnx' hnny' hnum_bihom
      have heq_val : fracPMap C.P (C.trivH ν) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a)) ^ C.d₀ =
          fracPMap C.P num / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ (C.d₀ * ea) := by
        rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a) ν₀ huν₀]
        dsimp only [num]
        have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
          fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
        have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
          fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
        have hprod_f : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) =
            fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
              fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) := by
          rw [hprod_split, map_mul, map_mul]
        simp only [map_mul, map_pow, div_pow, ← pow_mul]
        rw [hprod_f, mul_pow, Nat.mul_comm ea C.d₀]
        have hrest_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) ≠ 0 := by
          intro h; apply hu_ne; rw [hprod_f, h, mul_zero]
        field_simp [pow_ne_zero (C.d₀ * ea) huν₀_ne, pow_ne_zero (C.d₀ * ea) hrest_ne]
      rwa [heq_val]
    · -- Otherwise `cartierRepPoly (C.w a) ν₀ ∈ C.P`, so if `d₀ = 0` then `trivH ν` has bidegree `(p, q)` directly!
      rcases Nat.eq_zero_or_pos C.d₀ with hd₀ | hd₀
      · rw [hd₀, pow_zero, mul_one]
        have hmem := C.mem_S_sigma_of_bihom 0 σ hu 0 (C.trivH ν)
          (by simpa [hd₀] using htriv.2.1) (by simpa [hd₀] using htriv.2.2.1)
          (by simpa [hd₀] using htriv.1)
        simpa [hd₀] using hmem
      · have hPa0 : fracPMap C.P (cartierRepPoly (C.w a) ν₀) = 0 := by
          rw [fracPMap_eq_zero_iff]
          have hmk : Ideal.Quotient.mk C.P (cartierRepPoly (C.w a) ν₀) = 0 := by
            rw [cartierRepPoly_mk]
            have hmem := ((C.w a).1 (vertexSimplex ν₀)).prop.choose_spec.choose_spec.1
            have hproj : (bihomSliceModule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1)).proj
                ((ea : ℤ) * ((0 : ℕ) + 1)) (cartierRepMod (C.w a) ν₀) = cartierRepMod (C.w a) ν₀ := by
              have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg _ _)
                (d' := (ea : ℤ) * ((0 : ℕ) + 1)) hmem
              simpa only [ea, cartierRepExp, cartierRepMod, ↓reduceIte] using h1
            let m' : bihomSliceSubmodule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1) :=
              cartierRepMod (C.w a) ν₀
            have hval : m'.1 = (bihomSliceProjFun C.P C.hP k_seg _ _ ((ea : ℤ) * ((0 : ℕ) + 1)) m').1 :=
              congrArg Subtype.val hproj.symm
            rw [bihomSliceProjFun_val] at hval
            have hnot : ¬ (0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + ((ea : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ) ∧
                0 ≤ ((C.K : ℤ) * C.β - 1) + ((ea : ℤ) * ((0 : ℕ) + 1))) := by simpa [ea] using hnna
            rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot)] at hval
            exact hval
          exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
        rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a) ν₀ huν₀, hPa0, zero_div,
          zero_pow (Nat.pos_iff_ne_zero.mp hd₀), mul_zero]
        exact (C.S_sigma (C.d₀ : ℤ) σ).zero_mem
  · dsimp only [trivH]
    rw [dite_eq_right_iff.mpr (fun h => absurd h huν), map_zero, zero_mul]
    exact (C.S_sigma (C.d₀ : ℤ) σ).zero_mem

lemma nSubmodule_coeff_mem_S_sigma {q_idx : ℕ} (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    {x : C.ambientGraded.carrier} (hx : x ∈ C.nSubmodule) (m : ℤ) :
    (x : AddMonoidAlgebra (FracP C.P) ℤ).coeff m ∈ C.S_sigma m σ := by
  induction hx using Submodule.span_induction generalizing m with
  | mem y hy =>
    rcases hy with ⟨idx, rfl⟩
    by_cases hm : m = (C.d₀ : ℤ)
    · subst hm; exact C.nGen_mem_S_sigma σ hu idx
    · rw [C.nGen_mem_piece idx m hm]; exact (C.S_sigma m σ).zero_mem
  | zero =>
    change (0 : AddMonoidAlgebra (FracP C.P) ℤ).coeff m ∈ C.S_sigma m σ
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact (C.S_sigma m σ).zero_mem
  | add x y _ _ ihx ihy =>
    let x' : AddMonoidAlgebra (FracP C.P) ℤ := x
    let y' : AddMonoidAlgebra (FracP C.P) ℤ := y
    change (x' + y').coeff m ∈ C.S_sigma m σ
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (C.S_sigma m σ).add_mem (ihx m) (ihy m)
  | smul f x hx ih =>
    let x' : AddMonoidAlgebra (FracP C.P) ℤ := x
    have hf : f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) := f.as_sum
    have hcoeff_smul : ∀ (e : Fin (C.R_idx + 1) →₀ ℕ) (c : ℂ),
        (C.phiXi (MvPolynomial.monomial e c) * x').coeff m ∈ C.S_sigma m σ := by
      intro e c
      rw [C.phiXi_monomial]
      have hx_sum : x' = ∑ j ∈ x'.coeff.support, AddMonoidAlgebra.single j (x'.coeff j) := by
        apply AddMonoidAlgebra.ext; ext k
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [Finset.sum_ite_eq']
        by_cases hk : k ∈ x'.coeff.support
        · simp [hk]
        · simp only [hk, ↓reduceIte, Finsupp.notMem_support_iff.mp hk]
      rw [hx_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine (C.S_sigma m σ).sum_mem fun j _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hjm
      · subst hjm
        rw [smul_mul_assoc]
        refine (C.S_sigma _ σ).smul_mem c ?_
        -- Product `∏ idx ∈ e.support, (C.xi idx)^(e idx) * x.coeff j` lies in `S_sigma (e.degree + j) σ`!
        have hprod : ∀ (S : Finset (Fin (C.R_idx + 1))),
            (∏ idx ∈ S, (C.xi idx) ^ (e idx)) * x'.coeff j ∈
              C.S_sigma (j + ((∑ idx ∈ S, e idx : ℕ) : ℤ)) σ := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using ih j
          | insert idx S hidx ihS =>
            rw [Finset.prod_insert hidx, Finset.sum_insert hidx, mul_assoc]
            have hpow : ∀ (k : ℕ) (d' : ℤ) (v' : FracP C.P), v' ∈ C.S_sigma d' σ →
                (C.xi idx) ^ k * v' ∈ C.S_sigma (d' + (k : ℤ)) σ := by
              intro k; induction k with
              | zero => intro d' v' hv'; simpa using hv'
              | succ k ihk =>
                intro d' v' hv'
                rw [pow_succ', mul_assoc]
                have hstep := C.S_sigma_mul_xi (d' + (k : ℤ)) σ hu idx (ihk d' v' hv')
                have heq : d' + (k : ℤ) + 1 = d' + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
                rwa [heq] at hstep
            have hstep := hpow (e idx) _ _ ihS
            have heq : j + ((∑ i ∈ S, e i : ℕ) : ℤ) + (e idx : ℤ) =
                j + ((e idx + ∑ i ∈ S, e i : ℕ) : ℤ) := by push_cast; ring
            rwa [heq] at hstep
        have hres := hprod e.support
        have hdeg : (e.degree : ℤ) + j = j + ((∑ idx ∈ e.support, e idx : ℕ) : ℤ) := by
          have : e.degree = ∑ idx ∈ e.support, e idx := rfl
          rw [this, add_comm]
        rwa [hdeg]
      · exact (C.S_sigma m σ).zero_mem
    change (C.phiXi f * x').coeff m ∈ C.S_sigma m σ
    rw [hf, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact (C.S_sigma m σ).sum_mem fun e _ => hcoeff_smul e (f.coeff e)

/-- The common-refinement localization subspace `BiLoc n τ σ ⊆ FracP P` for `(τ, σ)`. -/
noncomputable def BiLoc (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx) :
    Submodule ℂ (FracP C.P) :=
  if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0 then ⊥
  else
    let hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    { carrier := {v : FracP C.P | ∃ a : ℕ, (C.xiProd τ) ^ a * v ∈ C.S_sigma ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) σ}
      add_mem' := by
        intro v₁ v₂ ⟨a₁, hv₁⟩ ⟨a₂, hv₂⟩
        refine ⟨a₁ + a₂, ?_⟩
        rw [mul_add (C.xiProd τ ^ (a₁ + a₂))]
        have h1 : (C.xiProd τ) ^ (a₁ + a₂) * v₁ = (C.xiProd τ) ^ a₂ * ((C.xiProd τ) ^ a₁ * v₁) := by
            rw [pow_add]; ring
        have h2 : (C.xiProd τ) ^ (a₁ + a₂) * v₂ = (C.xiProd τ) ^ a₁ * ((C.xiProd τ) ^ a₂ * v₂) := by
            rw [pow_add]; ring
        rw [h1, h2]
        have hm1 := C.S_sigma_mul_xiProd_pow ((n : ℤ) + (a₁ : ℤ) * ((p_idx : ℤ) + 1)) τ σ hu a₂ hv₁
        have hm2 := C.S_sigma_mul_xiProd_pow ((n : ℤ) + (a₂ : ℤ) * ((p_idx : ℤ) + 1)) τ σ hu a₁ hv₂
        have heq1 : (n : ℤ) + (a₁ : ℤ) * ((p_idx : ℤ) + 1) + (a₂ : ℤ) * ((p_idx : ℤ) + 1) =
              (n : ℤ) + ((a₁ + a₂ : ℕ) : ℤ) * ((p_idx : ℤ) + 1) := by push_cast; ring
        have heq2 : (n : ℤ) + (a₂ : ℤ) * ((p_idx : ℤ) + 1) + (a₁ : ℤ) * ((p_idx : ℤ) + 1) =
              (n : ℤ) + ((a₁ + a₂ : ℕ) : ℤ) * ((p_idx : ℤ) + 1) := by push_cast; ring
        rw [heq1] at hm1; rw [heq2] at hm2
        exact (C.S_sigma _ σ).add_mem hm1 hm2
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c v ⟨a, hv⟩ => ⟨a, by
        rw [mul_smul_comm]
        exact (C.S_sigma _ σ).smul_mem c hv⟩ }

lemma mem_BiLoc_iff (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0)
    (v : FracP C.P) :
    v ∈ C.BiLoc n τ σ ↔
      ∃ a : ℕ, (C.xiProd τ) ^ a * v ∈ C.S_sigma ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) σ := by
  unfold BiLoc
  simp only [hu, hxi, or_self, ↓reduceDIte]
  rfl

lemma BiLoc_eq_bot_of_mem_or_zero (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0) :
    C.BiLoc n τ σ = ⊥ := by
  unfold BiLoc
  exact dite_eq_left_iff.mpr (fun hnot => absurd h hnot)

lemma S_sigma_le_BiLoc (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0) :
    C.S_sigma (n : ℤ) σ ≤ C.BiLoc n τ σ := by
  intro v hv
  rw [C.mem_BiLoc_iff n τ σ hu hxi]
  exact ⟨0, by simpa using hv⟩

lemma range_nLocToFrac_le_BiLoc (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0) :
    LinearMap.range (C.nLocToFrac (n : ℤ) τ) ≤ C.BiLoc n τ σ := by
  rintro _ ⟨x, rfl⟩
  rw [C.mem_BiLoc_iff n τ σ hu hxi]
  rcases x.prop with ⟨a, mx, hmx, hx⟩
  let mx₀ : C.N_mod.carrier := mx
  have hmx₀ : mx₀ ∈ C.N_mod.piece ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) := by
    have h1 : mx₀ ∈ C.N_mod.piece ((a : ℤ) * ((p_idx : ℤ) + 1) + (n : ℤ)) := hmx
    rwa [add_comm] at h1
  rw [C.nLocToFrac_mk (n : ℤ) τ hxi x a mx₀ hmx₀ hx]
  refine ⟨a, ?_⟩
  rw [mul_div_cancel₀ _ (pow_ne_zero a hxi)]
  exact C.nSubmodule_coeff_mem_S_sigma σ hu mx₀.2 _

lemma BiLoc_mono_face_tau (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx (p_idx + 1)) (j : Fin (p_idx + 2))
    (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0) :
    C.BiLoc n (face τ j) σ ≤ C.BiLoc n τ σ := by
  have hprod := C.xiProd_eq_mul_face τ j
  have hface : C.xiProd (face τ j) ≠ 0 := fun h => hxi (by rw [hprod, h, mul_zero])
  intro v hv
  rw [C.mem_BiLoc_iff n (face τ j) σ hu hface] at hv
  rw [C.mem_BiLoc_iff n τ σ hu hxi]
  rcases hv with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [hprod, mul_pow, mul_assoc]
  have hpow : ∀ (k : ℕ) (m : ℤ) (u : FracP C.P), u ∈ C.S_sigma m σ →
      (C.xi (τ j)) ^ k * u ∈ C.S_sigma (m + (k : ℤ)) σ := by
    intro k; induction k with
    | zero => intro m u hu'; simpa using hu'
    | succ k ih =>
      intro m u hu'
      rw [pow_succ', mul_assoc]
      have hstep := C.S_sigma_mul_xi (m + (k : ℤ)) σ hu (τ j) (ih m u hu')
      have heq : m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hstep
  have hstep := hpow a _ _ ha
  have heq : (n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1) + (a : ℤ) =
      (n : ℤ) + (a : ℤ) * (((p_idx + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
  rwa [heq] at hstep

lemma BiLoc_mono_face_sigma (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) (q_idx + 1))
    (j : Fin (q_idx + 2))
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0) :
    C.BiLoc n τ (face σ j) ≤ C.BiLoc n τ σ := by
  have hu_face : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j)) ∉ C.P := by
    intro hm; apply hu
    rw [simplexProd_eq_X_mul_face ℂ σ j, map_mul]
    exact C.P.mul_mem_left _ hm
  intro v hv
  rw [C.mem_BiLoc_iff n τ (face σ j) hu_face hxi] at hv
  rw [C.mem_BiLoc_iff n τ σ hu hxi]
  rcases hv with ⟨a, ha⟩
  exact ⟨a, C.S_sigma_mono_face _ σ j hu ha⟩

/-- **Column Contraction Invariance (`BiLoc_insertEmb_le`):**
Since `u_{ν₀}` divides `ξ_{(ν₀, a₀)}` which divides `ξ_τ`, inserting `ν₀ = (τ 0).1` into `σ`
does not enlarge `BiLoc n τ σ`! -/
lemma BiLoc_insertEmb_le (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0)
    (hnot : (C.eIdx (τ 0)).1 ∉ Set.range σ) :
    C.BiLoc n τ (insertEmb (C.eIdx (τ 0)).1 σ hnot) ≤ C.BiLoc n τ σ := by
  have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
  let ν₀ := (C.eIdx (τ 0)).1
  let a₀ := (C.eIdx (τ 0)).2
  let σ' := insertEmb ν₀ σ hnot
  let k := insertPos ν₀ σ hnot
  have hσ'_k : σ' k = ν₀ := insertEmb_insertPos ν₀ σ hnot
  have hface_k : face σ' k = σ := face_insertEmb_insertPos ν₀ σ hnot
  have hprod_σ' : simplexProd ℂ σ' = (MvPolynomial.X ν₀ : PolyRing ℂ _) * simplexProd ℂ σ := by
    rw [simplexProd_eq_X_mul_face ℂ σ' k, hσ'_k, hface_k]
  have hxi_split : C.xiProd τ = C.xi (τ 0) * ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
    unfold xiProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (p_idx + 1)))]
  have hxi0_ne : C.xi (τ 0) ≠ 0 := fun h => hxi (by rw [hxi_split, h, zero_mul])
  have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
    intro hm; apply hxi0_ne
    dsimp only [xi, ν₀]
    rw [(fracPMap_eq_zero_iff C.P _).mpr hm, zero_mul]
  have huσ' : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ') ∉ C.P := by
    intro hm; rw [hprod_σ', map_mul] at hm
    exact (C.hPrime.mem_or_mem hm).elim huν₀ hu
  intro v hv
  rw [C.mem_BiLoc_iff n τ σ' huσ' hxi] at hv
  rw [C.mem_BiLoc_iff n τ σ hu hxi]
  rcases hv with ⟨a, ⟨x, hx_eq⟩⟩
  rcases x.prop with ⟨d, mx, hmx, hxx⟩
  rw [locToFrac_mk C.P C.hP _ _ σ' huσ' x d mx hxx] at hx_eq
  -- `xiProd τ ^ a * v = mx.1 / (u_{ν₀}^d * u_σ^d)`!
  -- Multiply by `xiProd τ ^ d = (u_{ν₀} * w_{a₀})^d * rest_τ^d`!
  -- The `u_{ν₀}^d` cancels, leaving `(mx.1 / u_σ^d) * (w_{a₀})^d * rest_τ^d`!
  let m : ℤ := (n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)
  let pm := C.p + m * (C.K : ℤ) * C.α
  let qm := C.q + m * (C.K : ℤ) * C.β
  have hmx_proj : (bihomSliceModule C.P C.hP k_seg pm qm).proj ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) mx = mx := by
    have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg pm qm)
      (d' := (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) hmx
    simpa only [↓reduceIte] using h1
  let mx' : bihomSliceSubmodule C.P C.hP k_seg pm qm := mx
  have hmx_val : mx'.1 =
      (bihomSliceProjFun C.P C.hP k_seg pm qm ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) mx').1 :=
    congrArg Subtype.val hmx_proj.symm
  rw [bihomSliceProjFun_val] at hmx_val
  by_cases hnn : 0 ≤ pm + ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) * (k_seg : ℤ) ∧
                 0 ≤ qm + (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)
  · rw [ite_eq_left_iff.mpr (fun hnot' => absurd hnn hnot')] at hmx_val
    rcases Ideal.Quotient.mk_surjective mx'.1 with ⟨G, hG⟩
    let F := bihomComponent (pm + ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) * (k_seg : ℤ)).toNat
      (qm + (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)).toNat G
    have hF_mk : Ideal.Quotient.mk C.P F = mx.1 := by rw [hmx_val, ← hG, bihomQuotProj_mk]
    have hF_bihom : IsBihomogeneous F
        (pm + ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) * (k_seg : ℤ)).toNat
        (qm + (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)).toNat := bihomComponent_isBihomogeneous _ _ _
    -- Represent `w a₀` on `μ₀ := σ 0` (`u_{μ₀} ∉ P` since `u_σ ∉ P`).
    let μ₀ := σ 0
    have hprod_σ : simplexProd ℂ σ =
        (MvPolynomial.X μ₀ : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) *
          (∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)) := by
      unfold simplexProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
    let rest_σ : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
      ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)
    have huμ₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ₀) ∉ C.P := by
      intro hm; apply hu; rw [hprod_σ, map_mul]; exact C.P.mul_mem_right _ hm
    have hrest_hom : rest_σ.IsHomogeneous q_idx := by
      have hcard : (Finset.univ.erase (0 : Fin (q_idx + 1))).card = q_idx := by simp
      rw [← hcard]
      have hprod_hom : ∀ S : Finset (Fin (q_idx + 1)),
          (∏ l ∈ S, (MvPolynomial.X (σ l) : PolyRing ℂ (weightedSegreDim N M_gen k_seg))).IsHomogeneous S.card := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | insert b S hb ih =>
          rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_comm S.card 1]
          exact (MvPolynomial.isHomogeneous_X ℂ (σ b)).mul ih
      exact hprod_hom _
    let ea := cartierRepExp (C.w a₀) μ₀
    -- Show `(F / u_σ^d) * (w a₀)^d ∈ S_sigma (m + d) σ`, then multiply by `rest_τ^d`!
    have hbase : (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) *
        (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ d ∈ C.S_sigma (m + (d : ℤ)) σ := by
      by_cases hnna : 0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ) ∧
                      0 ≤ ((C.K : ℤ) * C.β - 1) + (ea : ℤ)
      · have hPa_bihom : IsBihomogeneous (cartierRepPoly (C.w a₀) μ₀)
            (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat
            (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat := by
          dsimp only [cartierRepPoly]
          rw [ite_eq_left_iff.mpr (fun hnot' => absurd hnna hnot')]
          exact bihomComponent_isBihomogeneous _ _ _
        let num : BihomRing N M_gen :=
          F * (cartierRepPoly (C.w a₀) μ₀) ^ d * (weightedSegreEmb N M_gen k_seg rest_σ) ^ (d * ea)
        have hnnx' : 0 ≤ (C.p + (m + (d : ℤ)) * (C.K : ℤ) * C.α) +
            (((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
          have h1 := hnn.1
          have h2 : (0 : ℤ) ≤ (d : ℤ) * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg _) hnna.1
          have h3 : (0 : ℤ) ≤ (d : ℤ) * (ea : ℤ) * (q_idx : ℤ) * (k_seg : ℤ) := by positivity
          dsimp only [pm] at h1; push_cast at h1 ⊢; linarith
        have hnny' : 0 ≤ (C.q + (m + (d : ℤ)) * (C.K : ℤ) * C.β) +
            ((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
          have h1 := hnn.2
          have h2 : (0 : ℤ) ≤ (d : ℤ) * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg _) hnna.2
          have h3 : (0 : ℤ) ≤ (d : ℤ) * (ea : ℤ) * (q_idx : ℤ) := by positivity
          dsimp only [qm] at h1; push_cast at h1 ⊢; linarith
        have hnum_bihom : IsBihomogeneous num
            ((C.p + (m + (d : ℤ)) * (C.K : ℤ) * C.α) + (((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
            ((C.q + (m + (d : ℤ)) * (C.K : ℤ) * C.β) + ((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
          have hPa_pow : IsBihomogeneous ((cartierRepPoly (C.w a₀) μ₀) ^ d)
              (d * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat)
              (d * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat) := by
            simpa [Nat.mul_comm] using hPa_bihom.pow d
          have hrest_b : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg rest_σ) ^ (d * ea))
              ((d * ea) * (q_idx * k_seg)) ((d * ea) * q_idx) := by
            have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hrest_hom
            simpa [Nat.mul_comm] using h1.pow (d * ea)
          have hmul := (hF_bihom.mul hPa_pow).mul hrest_b
          have hdx : (pm + ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) * (k_seg : ℤ)).toNat +
              d * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat + d * ea * (q_idx * k_seg) =
              ((C.p + (m + (d : ℤ)) * (C.K : ℤ) * C.α) + (((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat := by
            have hZ : (((pm + ((d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)) * (k_seg : ℤ)).toNat +
                d * (((C.K : ℤ) * C.α - (k_seg : ℤ)) + (ea : ℤ) * (k_seg : ℤ)).toNat + d * ea * (q_idx * k_seg) : ℕ) : ℤ) =
                (C.p + (m + (d : ℤ)) * (C.K : ℤ) * C.α) + (((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
              have hnn1 : 0 ≤ pm + (d : ℤ) * ((q_idx : ℤ) + 1 + 1) * (k_seg : ℤ) := by push_cast at hnn; exact hnn.1
              push_cast; rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnna.1]
              dsimp only [pm]; ring
            omega
          have hdy : (qm + (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)).toNat +
              d * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat + d * ea * q_idx =
              ((C.q + (m + (d : ℤ)) * (C.K : ℤ) * C.β) + ((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
            have hZ : (((qm + (d : ℤ) * (((q_idx + 1 : ℕ) : ℤ) + 1)).toNat +
                d * (((C.K : ℤ) * C.β - 1) + (ea : ℤ)).toNat + d * ea * q_idx : ℕ) : ℤ) =
                (C.q + (m + (d : ℤ)) * (C.K : ℤ) * C.β) + ((d + d * ea : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
              have hnn2 : 0 ≤ qm + (d : ℤ) * ((q_idx : ℤ) + 1 + 1) := by push_cast at hnn; exact hnn.2
              push_cast; rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnna.2]
              dsimp only [qm]; ring
            omega
          rwa [hdx, hdy] at hmul
        have hmem := C.mem_S_sigma_of_bihom (m + (d : ℤ)) σ hu (d + d * ea) num hnnx' hnny' hnum_bihom
        have heq_val : (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) *
            (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ d =
            fracPMap C.P num / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ (d + d * ea) := by
          rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a₀) μ₀ huμ₀]
          dsimp only [num]
          have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
            fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
          have huμ₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ₀)) ≠ 0 :=
            fun h => huμ₀ ((fracPMap_eq_zero_iff C.P _).mp h)
          have hprod_f : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) =
              fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ₀)) *
                fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) := by
            rw [hprod_σ, map_mul, map_mul]
          have hrest_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) ≠ 0 := by
            intro h; apply hu_ne; rw [hprod_f, h, mul_zero]
          simp only [map_mul, map_pow, div_pow, ← pow_mul, pow_add]
          rw [hprod_f, mul_pow, Nat.mul_comm ea d]
          field_simp [pow_ne_zero d (mul_ne_zero huμ₀_ne hrest_ne),
            pow_ne_zero (d * ea) huμ₀_ne, pow_ne_zero (d * ea) hrest_ne]
          ring
        rwa [heq_val]
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp only [pow_zero, div_one, mul_one, Nat.cast_zero, add_zero]
          have hmem := C.mem_S_sigma_of_bihom m σ hu 0 F (by simpa [pm] using hnn.1)
            (by simpa [qm] using hnn.2) (by simpa [pm, qm] using hF_bihom)
          simpa using hmem
        · have hPa0 : fracPMap C.P (cartierRepPoly (C.w a₀) μ₀) = 0 := by
            rw [fracPMap_eq_zero_iff]
            have hmk : Ideal.Quotient.mk C.P (cartierRepPoly (C.w a₀) μ₀) = 0 := by
              rw [cartierRepPoly_mk]
              have hmem := ((C.w a₀).1 (vertexSimplex μ₀)).prop.choose_spec.choose_spec.1
              have hproj : (bihomSliceModule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1)).proj
                  ((ea : ℤ) * ((0 : ℕ) + 1)) (cartierRepMod (C.w a₀) μ₀) = cartierRepMod (C.w a₀) μ₀ := by
                have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg _ _)
                  (d' := (ea : ℤ) * ((0 : ℕ) + 1)) hmem
                simpa only [ea, cartierRepExp, cartierRepMod, ↓reduceIte] using h1
              let m' : bihomSliceSubmodule C.P C.hP k_seg ((C.K : ℤ) * C.α - (k_seg : ℤ)) ((C.K : ℤ) * C.β - 1) :=
                cartierRepMod (C.w a₀) μ₀
              have hval : m'.1 = (bihomSliceProjFun C.P C.hP k_seg _ _ ((ea : ℤ) * ((0 : ℕ) + 1)) m').1 :=
                congrArg Subtype.val hproj.symm
              rw [bihomSliceProjFun_val] at hval
              have hnot' : ¬ (0 ≤ ((C.K : ℤ) * C.α - (k_seg : ℤ)) + ((ea : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ) ∧
                  0 ≤ ((C.K : ℤ) * C.β - 1) + ((ea : ℤ) * ((0 : ℕ) + 1))) := by simpa [ea] using hnna
              rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot')] at hval
              exact hval
            exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
          rw [cechH0ToFrac_eq_at C.P C.hP C.hSat C.hProper (C.w a₀) μ₀ huμ₀, hPa0, zero_div,
            zero_pow (Nat.pos_iff_ne_zero.mp hd), mul_zero]
          exact (C.S_sigma _ σ).zero_mem
    -- Now multiply `hbase` by `(∏ l ∈ univ.erase 0, C.xi (τ l)) ^ d`!
    refine ⟨a + d, ?_⟩
    have hprod_rest : ∀ (S : Finset (Fin (p_idx + 1))) (m' : ℤ) (u : FracP C.P),
        u ∈ C.S_sigma m' σ →
        (∏ l ∈ S, C.xi (τ l)) ^ d * u ∈ C.S_sigma (m' + (d : ℤ) * (S.card : ℤ)) σ := by
      intro S; induction S using Finset.induction_on with
      | empty => intro m' u hu'; simpa using hu'
      | insert l S hl ih =>
        intro m' u hu'
        rw [Finset.prod_insert hl, mul_pow, mul_assoc, Finset.card_insert_of_notMem hl]
        have hpow_xi : ∀ (k' : ℕ) (m'' : ℤ) (u' : FracP C.P), u' ∈ C.S_sigma m'' σ →
            (C.xi (τ l)) ^ k' * u' ∈ C.S_sigma (m'' + (k' : ℤ)) σ := by
          intro k'; induction k' with
          | zero => intro m'' u' hu''; simpa using hu''
          | succ k' ihk =>
            intro m'' u' hu''
            rw [pow_succ', mul_assoc]
            have hstep := C.S_sigma_mul_xi (m'' + (k' : ℤ)) σ hu (τ l) (ihk m'' u' hu'')
            have heq : m'' + (k' : ℤ) + 1 = m'' + ((k' + 1 : ℕ) : ℤ) := by push_cast; ring
            rwa [heq] at hstep
        have hstep := hpow_xi d _ _ (ih m' u hu')
        have heq : m' + (d : ℤ) * (S.card : ℤ) + (d : ℤ) =
            m' + (d : ℤ) * ((S.card + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at hstep
    have hmem_final := hprod_rest (Finset.univ.erase (0 : Fin (p_idx + 1))) (m + (d : ℤ)) _ hbase
    have hcard : (Finset.univ.erase (0 : Fin (p_idx + 1))).card = p_idx := by simp
    rw [hcard] at hmem_final
    have hdeg_eq : m + (d : ℤ) + (d : ℤ) * (p_idx : ℤ) =
        (n : ℤ) + ((a + d : ℕ) : ℤ) * ((p_idx : ℤ) + 1) := by dsimp only [m]; push_cast; ring
    rw [hdeg_eq] at hmem_final
    have heq_v : (C.xiProd τ) ^ (a + d) * v =
        (∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l)) ^ d *
          ((fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) *
            (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ d) := by
      rw [pow_add, mul_comm ((C.xiProd τ) ^ a), mul_assoc, ← hx_eq, ← hF_mk]
      change (C.xiProd τ) ^ d * (fracPMap C.P F /
          (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ'))) ^ d) = _
      rw [hxi_split, mul_pow, hprod_σ', map_mul, map_mul, mul_pow]
      dsimp only [xi]
      rw [mul_pow]
      have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
        fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
      have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
        fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
      field_simp [pow_ne_zero d huν₀_ne, pow_ne_zero d hu_ne]; ring
    rwa [heq_v]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnn)] at hmx_val
    have hmx0 : mx.1 = 0 := hmx_val
    rw [hmx0, map_zero, zero_div] at hx_eq
    have hv0 : v = 0 := (mul_eq_zero.mp hx_eq.symm).resolve_left (pow_ne_zero a hxi)
    rw [hv0]; exact ⟨0, by simp⟩

set_option maxHeartbeats 400000 in
/-- **Inclusion 2 (`BiLoc_vertex_le_range_nLocToFrac`):**
On the vertex chart `ν₀ = (τ 0).1`, every element of `BiLoc n τ (vertexSimplex ν₀)` lies in the
image of `nLocToFrac n τ : LocDegZero (N_mod.twist n) τ →ₗ[ℂ] FracP P`! -/
lemma BiLoc_vertex_le_range_nLocToFrac (n : ℕ) {p_idx : ℕ}
    (τ : Simplex C.R_idx p_idx) (hxi : C.xiProd τ ≠ 0) :
    C.BiLoc n τ (vertexSimplex (C.eIdx (τ 0)).1) ≤ LinearMap.range (C.nLocToFrac (n : ℤ) τ) := by
  have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
  let ν₀ := (C.eIdx (τ 0)).1
  let a₀ := (C.eIdx (τ 0)).2
  have hxi_split : C.xiProd τ = C.xi (τ 0) * ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
    unfold xiProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (p_idx + 1)))]
  have hxi0_ne : C.xi (τ 0) ≠ 0 := fun h => hxi (by rw [hxi_split, h, zero_mul])
  have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
    intro hm; apply hxi0_ne
    dsimp only [xi, ν₀]
    rw [(fracPMap_eq_zero_iff C.P _).mpr hm, zero_mul]
  have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
    fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
  have hw₀_ne : cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀) ≠ 0 := by
    intro h0; apply hxi0_ne; dsimp only [xi, a₀]; rw [h0, mul_zero]
  have hu_vtx : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex ν₀)) ∉ C.P := by
    rwa [simplexProd_vertexSimplex]
  intro v hv
  rw [C.mem_BiLoc_iff n τ (vertexSimplex ν₀) hu_vtx hxi] at hv
  rcases hv with ⟨a, ⟨x, hx_eq⟩⟩
  rcases x.prop with ⟨d, mx, hmx, hxx⟩
  rw [locToFrac_mk C.P C.hP _ _ (vertexSimplex ν₀) hu_vtx x d mx hxx, simplexProd_vertexSimplex] at hx_eq
  let m : ℕ := n + a * (p_idx + 1)
  have hmZ : (m : ℤ) = (n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1) := by dsimp only [m]; push_cast; ring
  let pm := C.p + ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) * (C.K : ℤ) * C.α
  let qm := C.q + ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) * (C.K : ℤ) * C.β
  have hmx_proj : (bihomSliceModule C.P C.hP k_seg pm qm).proj ((d : ℤ) * ((0 : ℕ) + 1)) mx = mx := by
    have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg pm qm)
      (d' := (d : ℤ) * ((0 : ℕ) + 1)) hmx
    simpa only [↓reduceIte] using h1
  let mx' : bihomSliceSubmodule C.P C.hP k_seg pm qm := mx
  have hmx_val : mx'.1 = (bihomSliceProjFun C.P C.hP k_seg pm qm ((d : ℤ) * ((0 : ℕ) + 1)) mx').1 :=
    congrArg Subtype.val hmx_proj.symm
  rw [bihomSliceProjFun_val] at hmx_val
  by_cases hnn : 0 ≤ pm + ((d : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ) ∧
                 0 ≤ qm + (d : ℤ) * ((0 : ℕ) + 1)
  · rw [ite_eq_left_iff.mpr (fun hnot' => absurd hnn hnot')] at hmx_val
    rcases Ideal.Quotient.mk_surjective mx'.1 with ⟨G, hG⟩
    let F := bihomComponent (pm + ((d : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ)).toNat
      (qm + (d : ℤ) * ((0 : ℕ) + 1)).toNat G
    have hF_mk : Ideal.Quotient.mk C.P F = mx.1 := by rw [hmx_val, ← hG, bihomQuotProj_mk]
    have hF_bihom : IsBihomogeneous F
        (pm + ((d : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ)).toNat
        (qm + (d : ℤ) * ((0 : ℕ) + 1)).toNat := bihomComponent_isBihomogeneous _ _ _
    -- Apply Nullstellensatz partition of unity at `ν₀` with exponent `M = m`!
    rcases bihom_bpf_partition_of_unity_frac C.hk_seg C.P C.hP C.hSat C.hProper C.K C.α C.β C.w C.hncz ν₀ huν₀ m with
      ⟨e, Q, hnn_ex, hnn_ey, hQ_bihom, hpart⟩
    have htriv := C.trivH_spec ν₀ huν₀
    let D : ℕ := d + e + C.trivDInv ν₀
    -- For each `b : Fin (C.s + 1)`, `F * Q b * trivHInv ν₀` has bidegree `(D * k_seg, D)`!
    have hlift : ∀ b : Fin (C.s + 1), ∃ g : PolyRing ℂ (weightedSegreDim N M_gen k_seg),
        g.IsHomogeneous D ∧ weightedSegreEmb N M_gen k_seg g = F * Q b * C.trivHInv ν₀ := by
      intro b
      have hmul := (hF_bihom.mul (hQ_bihom b)).mul htriv.2.2.2.1
      have hdx : (pm + ((d : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ)).toNat +
          ((e : ℤ) * (k_seg : ℤ) - (m : ℤ) * ((C.K : ℤ) * C.α)).toNat +
          (-C.p + (C.trivDInv ν₀ : ℤ) * (k_seg : ℤ)).toNat = D * k_seg := by
        have hZ : (((pm + ((d : ℤ) * ((0 : ℕ) + 1)) * (k_seg : ℤ)).toNat +
            ((e : ℤ) * (k_seg : ℤ) - (m : ℤ) * ((C.K : ℤ) * C.α)).toNat +
            (-C.p + (C.trivDInv ν₀ : ℤ) * (k_seg : ℤ)).toNat : ℕ) : ℤ) = ((D * k_seg : ℕ) : ℤ) := by
          have hnn1 : 0 ≤ pm + (d : ℤ) * 1 * (k_seg : ℤ) := by simpa using hnn.1
          push_cast
          rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn_ex, Int.toNat_of_nonneg htriv.2.2.2.2.1]
          dsimp only [pm, D, m]; push_cast; ring
        exact_mod_cast hZ
      have hdy : (qm + (d : ℤ) * ((0 : ℕ) + 1)).toNat +
          ((e : ℤ) - (m : ℤ) * ((C.K : ℤ) * C.β)).toNat +
          (-C.q + (C.trivDInv ν₀ : ℤ)).toNat = D := by
        have hZ : (((qm + (d : ℤ) * ((0 : ℕ) + 1)).toNat +
            ((e : ℤ) - (m : ℤ) * ((C.K : ℤ) * C.β)).toNat +
            (-C.q + (C.trivDInv ν₀ : ℤ)).toNat : ℕ) : ℤ) = (D : ℤ) := by
          have hnn2 : 0 ≤ qm + (d : ℤ) * 1 := by simpa using hnn.2
          push_cast
          rw [Int.toNat_of_nonneg hnn2, Int.toNat_of_nonneg hnn_ey, Int.toNat_of_nonneg htriv.2.2.2.2.2.1]
          dsimp only [qm, D, m]; push_cast; ring
        exact_mod_cast hZ
      rw [hdx, hdy] at hmul
      exact exists_weightedSegreEmb_eq_of_isBihomogeneous C.hk_seg hmul
    choose g hg_hom hg_eq using hlift
    -- Lift each `g b : PolyRing ℂ N'` to `PolyRing ℂ C.R_idx` via `μ ↦ eIdx.symm (μ, a₀)`.
    let liftMap : Fin (weightedSegreDim N M_gen k_seg + 1) → Fin (C.R_idx + 1) :=
      fun μ => C.eIdx.symm (μ, a₀)
    have hliftMap_inj : Function.Injective liftMap := fun μ₁ μ₂ h => by
      have := congrArg (fun idx => (C.eIdx idx).1) h
      simpa [liftMap] using this
    let g_tilde : Fin (C.s + 1) → PolyRing ℂ C.R_idx := fun b => MvPolynomial.rename liftMap (g b)
    have hg_tilde_hom : ∀ b, (g_tilde b).IsHomogeneous D := by
      intro b d_exp hd
      -- `coeff d_exp (rename liftMap (g b)) ≠ 0` implies `d_exp = mapDomain liftMap d'` with `(g b).coeff d' ≠ 0`
      rcases MvPolynomial.coeff_rename_ne_zero _ _ _ hd with ⟨d', hd'_eq, hd'_ne⟩
      subst hd'_eq
      have hdeg := hg_hom b hd'_ne
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hliftMap_inj]
      simpa [Finsupp.weight_apply] using hdeg
    have hg_tilde_eval : ∀ b, MvPolynomial.aeval C.xi (g_tilde b) =
        fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D := by
      intro b
      dsimp only [g_tilde]
      rw [MvPolynomial.aeval_rename]
      have hcomp : C.xi ∘ liftMap = fun μ =>
          cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀) *
            fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ)) := by
        funext μ; dsimp only [Function.comp_apply, xi, liftMap]; simp [mul_comm]
      rw [hcomp]
      -- Since `g b` is homogeneous of degree `D`, `aeval (c * f) (g b) = c^D * aeval f (g b)`!
      have hscale : MvPolynomial.aeval
          (fun μ => cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀) *
            fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ))) (g b) =
          (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D *
            MvPolynomial.aeval (fun μ => fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ))) (g b) := by
        rw [(g b).as_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e_m he_m => ?_
        have hdeg : ∑ i ∈ e_m.support, e_m i = D := by
          have h1 := hg_hom b (MvPolynomial.mem_support_iff.mp he_m)
          rw [Finsupp.weight_apply] at h1
          simpa [Finsupp.sum] using h1
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          Finsupp.prod, map_prod, map_prod]
        simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        ring
      rw [hscale, mul_comm]
      congr 1
      have hφ : MvPolynomial.aeval (fun μ => fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ))) (g b) =
          fracPMap C.P (weightedSegreEmb N M_gen k_seg (g b)) := by
        have h1 : ((fracPMap C.P).comp (weightedSegreEmb N M_gen k_seg).toRingHom) (g b) =
            MvPolynomial.aeval (fun μ => fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X μ))) (g b) := by
          induction g b using MvPolynomial.induction_on with
          | C c =>
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
            have hC : weightedSegreEmb N M_gen k_seg (MvPolynomial.C c) = MvPolynomial.C c := by
              simp [weightedSegreEmb, weightedSegreHom]
            rw [hC]; rfl
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
          | mul_X p₁ μ ih =>
            rw [map_mul, map_mul, ih, MvPolynomial.aeval_X]; rfl
        exact h1.symm
      rw [hφ, hg_eq b]
    -- Build the homogeneous polynomial `P_num : PolyRing ℂ C.R_idx` of degree `D + m + (D + C.d₀) * p_idx`!
    let rest_τ_poly : PolyRing ℂ C.R_idx :=
      ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), (MvPolynomial.X (τ l) : PolyRing ℂ C.R_idx)
    have hrest_τ_hom : rest_τ_poly.IsHomogeneous p_idx := by
      have hcard : (Finset.univ.erase (0 : Fin (p_idx + 1))).card = p_idx := by simp
      rw [← hcard]
      have hprod_hom : ∀ S : Finset (Fin (p_idx + 1)),
          (∏ l ∈ S, (MvPolynomial.X (τ l) : PolyRing ℂ C.R_idx)).IsHomogeneous S.card := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.isHomogeneous_one]
        | insert l S hl ih =>
          rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl, add_comm S.card 1]
          exact (MvPolynomial.isHomogeneous_X ℂ (τ l)).mul ih
      exact hprod_hom _
    let P_num : PolyRing ℂ C.R_idx :=
      (∑ b : Fin (C.s + 1), g_tilde b * (MvPolynomial.X (C.eIdx.symm (ν₀, b)) : PolyRing ℂ C.R_idx) ^ m) *
        rest_τ_poly ^ (D + C.d₀)
    have hP_num_hom : P_num.IsHomogeneous (D + m + (D + C.d₀) * p_idx) := by
      have hsum_hom : (∑ b : Fin (C.s + 1), g_tilde b *
          (MvPolynomial.X (C.eIdx.symm (ν₀, b)) : PolyRing ℂ C.R_idx) ^ m).IsHomogeneous (D + m) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_
        have hXm : ((MvPolynomial.X (C.eIdx.symm (ν₀, b)) : PolyRing ℂ C.R_idx) ^ m).IsHomogeneous m := by
          simpa [Nat.mul_one] using (MvPolynomial.isHomogeneous_X ℂ (C.eIdx.symm (ν₀, b))).pow m
        exact (hg_tilde_hom b).mul hXm
      have hrp : (rest_τ_poly ^ (D + C.d₀)).IsHomogeneous ((D + C.d₀) * p_idx) := by
        simpa [Nat.mul_comm] using hrest_τ_hom.pow (D + C.d₀)
      exact hsum_hom.mul hrp
    let gen0 : C.N_mod.carrier := ⟨C.nGen (τ 0), Submodule.subset_span ⟨τ 0, rfl⟩⟩
    have hgen0_piece : gen0 ∈ C.N_mod.piece (C.d₀ : ℤ) := C.nGen_mem_piece (τ 0)
    let m_elt : C.N_mod.carrier := P_num • gen0
    let a_tot : ℕ := a + D + C.d₀
    have hdeg_tot : (C.d₀ : ℤ) + ((D + m + (D + C.d₀) * p_idx : ℕ) : ℤ) =
        (n : ℤ) + (a_tot : ℤ) * ((p_idx : ℤ) + 1) := by
      dsimp only [m, a_tot]; push_cast; ring
    have hm_elt_piece : m_elt ∈ C.N_mod.piece ((n : ℤ) + (a_tot : ℤ) * ((p_idx : ℤ) + 1)) := by
      rw [← hdeg_tot]
      exact C.nMod_smul_homog_piece hP_num_hom hgen0_piece
    let x_N : LocDegZero (C.N_mod.twist (n : ℤ)) τ :=
      ⟨LocalizedModule.mk (M := (C.N_mod.twist (n : ℤ)).carrier) m_elt (simplexPow ℂ τ a_tot),
        ⟨a_tot, m_elt, by rwa [add_comm] at hm_elt_piece, rfl⟩⟩
    refine ⟨x_N, ?_⟩
    rw [C.nLocToFrac_mk (n : ℤ) τ hxi x_N a_tot m_elt hm_elt_piece rfl, ← hdeg_tot,
      C.nCoeff_smul_homog hP_num_hom hgen0_piece]
    -- Compute `MvPolynomial.aeval C.xi P_num * C.nCoeff d₀ gen0 / (C.xiProd τ) ^ a_tot = v`!
    have hgen0_coeff : C.nCoeff (C.d₀ : ℤ) gen0 =
        fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀ := by
      change (C.nGen (τ 0)).coeff (C.d₀ : ℤ) = _
      dsimp only [nGen, ν₀, a₀]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hrest_eval : MvPolynomial.aeval C.xi rest_τ_poly =
        ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
      dsimp only [rest_τ_poly]; rw [map_prod]
      exact Finset.prod_congr rfl fun l _ => by simp
    have hP_eval : MvPolynomial.aeval C.xi P_num =
        (∑ b : Fin (C.s + 1),
          (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
            (C.xi (C.eIdx.symm (ν₀, b))) ^ m) *
          (∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l)) ^ (D + C.d₀) := by
      dsimp only [P_num]
      rw [map_mul, map_sum, map_pow, hrest_eval]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_pow, MvPolynomial.aeval_X, hg_tilde_eval b]
    rw [hP_eval, hgen0_coeff]
    -- Simplify `∑ b, (F * Q b * trivHInv ν₀ * w₀^D) * ξ_{(ν₀, b)}^m * (trivH ν₀ * w₀^{d₀})`:
    -- Note `trivHInv ν₀ * trivH ν₀ = u_{ν₀}^{d₀ + trivDInv ν₀}`!
    have hHH : fracPMap C.P (C.trivHInv ν₀) * fracPMap C.P (C.trivH ν₀) =
        (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ (C.d₀ + C.trivDInv ν₀) := by
      rw [← map_mul, mul_comm, htriv.2.2.2.2.2.2, map_pow]
    -- Use `hpart : ∑ b, (Q b / u_{ν₀}^e) * (u_{ν₀} * w b)^m = 1`!
    have hxi_symm : ∀ b : Fin (C.s + 1), C.xi (C.eIdx.symm (ν₀, b)) =
        fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
          cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b) := fun b => by
      dsimp only [xi]; simp
    have hsum_simp : (∑ b : Fin (C.s + 1),
        (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
          (C.xi (C.eIdx.symm (ν₀, b))) ^ m) *
        (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀) =
        (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ d) *
          (C.xi (τ 0)) ^ (D + C.d₀) := by
      rw [Finset.sum_mul]
      have hterm : ∀ b : Fin (C.s + 1),
          (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
            (C.xi (C.eIdx.symm (ν₀, b))) ^ m *
            (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀) =
          (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ d) *
            (C.xi (τ 0)) ^ (D + C.d₀) *
            ((fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
              (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
                cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b)) ^ m) := by
        intro b
        rw [hxi_symm b]
        have hxi0_eq : C.xi (τ 0) = fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
            cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀) := rfl
        simp only [map_mul]
        have hstep : fracPMap C.P F * fracPMap C.P (Q b) * fracPMap C.P (C.trivHInv ν₀) *
            (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D *
            (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
              cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b)) ^ m *
            (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀) =
            fracPMap C.P F * fracPMap C.P (Q b) *
            (fracPMap C.P (C.trivHInv ν₀) * fracPMap C.P (C.trivH ν₀)) *
            ((cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ (D + C.d₀)) *
            (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
              cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b)) ^ m := by
          rw [pow_add]; ring
        rw [hstep, hHH, hxi0_eq, mul_pow _ _ (D + C.d₀)]
        have hpow_D : (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ (D + C.d₀) =
            (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ d *
            (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e *
            (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ (C.d₀ + C.trivDInv ν₀) := by
          have hexp : D + C.d₀ = d + e + (C.d₀ + C.trivDInv ν₀) := by dsimp only [D]; omega
          rw [hexp, pow_add, pow_add]
        rw [hpow_D]
        field_simp [pow_ne_zero d huν₀_ne, pow_ne_zero e huν₀_ne]
      rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum, hpart, mul_one]
    have hnum_eq :
        (∑ b : Fin (C.s + 1),
          (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
            (C.xi (C.eIdx.symm (ν₀, b))) ^ m) *
          (∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l)) ^ (D + C.d₀) *
          (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀) =
        (C.xiProd τ) ^ a_tot * v := by
      have hrearr :
          (∑ b : Fin (C.s + 1),
            (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
              (C.xi (C.eIdx.symm (ν₀, b))) ^ m) *
            (∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l)) ^ (D + C.d₀) *
            (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀) =
          ((∑ b : Fin (C.s + 1),
            (fracPMap C.P (F * Q b * C.trivHInv ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ D) *
              (C.xi (C.eIdx.symm (ν₀, b))) ^ m) *
            (fracPMap C.P (C.trivH ν₀) * (cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w a₀)) ^ C.d₀)) *
            (∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l)) ^ (D + C.d₀) := by ring
      rw [hrearr, hsum_simp, mul_assoc, ← mul_pow, ← hxi_split]
      change (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P) (Ideal.Quotient.mk C.P F) /
          (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ d) *
          (C.xiProd τ) ^ (D + C.d₀) = (C.xiProd τ) ^ a_tot * v
      rw [hF_mk]
      rw [hx_eq]
      have ha_eq : a_tot = a + (D + C.d₀) := by dsimp only [a_tot]; omega
      rw [ha_eq, pow_add]; ring
    rw [hnum_eq, mul_div_cancel_left₀ _ (pow_ne_zero a_tot hxi)]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnn)] at hmx_val
    have hmx0 : mx.1 = 0 := hmx_val
    rw [hmx0, map_zero, zero_div] at hx_eq
    have hv0 : v = 0 := (mul_eq_zero.mp hx_eq.symm).resolve_left (pow_ne_zero a hxi)
    rw [hv0]; exact ⟨0, map_zero _⟩

/-- Multiplying an element of `BiLoc n (insertEmb (ν₀, b) ρ hnot) σ` by `(Q b / u_{ν₀}^e) * ξ_{(ν₀, b)}^M`
(where `M` is at least the exponent `a` of `v` and `ν₀ = σ 0`) lands in `BiLoc n ρ σ`! -/
lemma BiLoc_mul_partition_term (n : ℕ) {p_idx q_idx : ℕ}
    (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (M e : ℕ) (Qb : BihomRing N M_gen)
    (hnn_ex : 0 ≤ (e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α))
    (hnn_ey : 0 ≤ (e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β))
    (hQb : IsBihomogeneous Qb
      ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat
      ((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat)
    (b : Fin (C.s + 1)) (a : ℕ) (haM : a ≤ M)
    (ρ : Simplex C.R_idx p_idx) (hxi_ρ : C.xiProd ρ ≠ 0)
    (v : FracP C.P)
    (hv : (C.xi (C.eIdx.symm (σ 0, b)) * C.xiProd ρ) ^ a * v ∈
      C.S_sigma ((n : ℤ) + (a : ℤ) * (((p_idx + 1 : ℕ) : ℤ) + 1)) σ) :
    (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ 0)))) ^ e) *
      (C.xi (C.eIdx.symm (σ 0, b))) ^ M * v ∈ C.BiLoc n ρ σ := by
  have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
  let ν₀ := σ 0
  let idx_b := C.eIdx.symm (ν₀, b)
  rw [C.mem_BiLoc_iff n ρ σ hu hxi_ρ]
  refine ⟨a, ?_⟩
  -- `(xiProd ρ)^a * ((Qb / u_{ν₀}^e) * ξ_b^M * v) = (Qb / u_{ν₀}^e) * (ξ_b^(M - a) * ((ξ_b * xiProd ρ)^a * v))`!
  have hrearr : (C.xiProd ρ) ^ a *
      ((fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
        (C.xi idx_b) ^ M * v) =
      (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
        ((C.xi idx_b) ^ (M - a) * ((C.xi idx_b * C.xiProd ρ) ^ a * v)) := by
    rw [mul_pow]
    have hM : (C.xi idx_b) ^ M = (C.xi idx_b) ^ (M - a) * (C.xi idx_b) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel haM]
    rw [hM]; ring
  rw [hrearr]
  -- First `ξ_b^(M - a) * ((ξ_b * xiProd ρ)^a * v) ∈ S_sigma (n + a*(p_idx+2) + (M - a)) σ = S_sigma (n + a*(p_idx+1) + M) σ`!
  have hpow_xi : ∀ (k : ℕ) (m : ℤ) (u : FracP C.P), u ∈ C.S_sigma m σ →
      (C.xi idx_b) ^ k * u ∈ C.S_sigma (m + (k : ℤ)) σ := by
    intro k; induction k with
    | zero => intro m u hu'; simpa using hu'
    | succ k ih =>
      intro m u hu'
      rw [pow_succ', mul_assoc]
      have hstep := C.S_sigma_mul_xi (m + (k : ℤ)) σ hu idx_b (ih m u hu')
      have heq : m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hstep
  have hmid := hpow_xi (M - a) _ _ hv
  have hdeg_mid : (n : ℤ) + (a : ℤ) * (((p_idx + 1 : ℕ) : ℤ) + 1) + ((M - a : ℕ) : ℤ) =
      ((n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)) + (M : ℤ) := by
    rw [Int.ofNat_sub haM]; push_cast; ring
  rw [hdeg_mid] at hmid
  -- Now multiply an element of `S_sigma (m₀ + M) σ` by `Qb / u_{ν₀}^e` to land in `S_sigma m₀ σ`!
  let m₀ : ℤ := (n : ℤ) + (a : ℤ) * ((p_idx : ℤ) + 1)
  rcases hmid with ⟨x, hx_eq⟩
  rcases x.prop with ⟨d, mx, hmx, hxx⟩
  rw [locToFrac_mk C.P C.hP _ _ σ hu x d mx hxx] at hx_eq
  rw [← hx_eq]
  have hprod_σ : simplexProd ℂ σ =
      (MvPolynomial.X ν₀ : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) *
        (∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)) := by
    unfold simplexProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
  let rest_σ : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)
  have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
    intro hm; apply hu; rw [hprod_σ, map_mul]; exact C.P.mul_mem_right _ hm
  have hrest_hom : rest_σ.IsHomogeneous q_idx := by
    have hcard : (Finset.univ.erase (0 : Fin (q_idx + 1))).card = q_idx := by simp
    rw [← hcard]
    have hprod_hom : ∀ S : Finset (Fin (q_idx + 1)),
        (∏ l ∈ S, (MvPolynomial.X (σ l) : PolyRing ℂ (weightedSegreDim N M_gen k_seg))).IsHomogeneous S.card := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert l S hl ih =>
        rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl, add_comm S.card 1]
        exact (MvPolynomial.isHomogeneous_X ℂ (σ l)).mul ih
    exact hprod_hom _
  let pm := C.p + (m₀ + (M : ℤ)) * (C.K : ℤ) * C.α
  let qm := C.q + (m₀ + (M : ℤ)) * (C.K : ℤ) * C.β
  have hmx_proj : (bihomSliceModule C.P C.hP k_seg pm qm).proj ((d : ℤ) * ((q_idx : ℤ) + 1)) mx = mx := by
    have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg pm qm)
      (d' := (d : ℤ) * ((q_idx : ℤ) + 1)) hmx
    simpa only [↓reduceIte] using h1
  let mx' : bihomSliceSubmodule C.P C.hP k_seg pm qm := mx
  have hmx_val : mx'.1 = (bihomSliceProjFun C.P C.hP k_seg pm qm ((d : ℤ) * ((q_idx : ℤ) + 1)) mx').1 :=
    congrArg Subtype.val hmx_proj.symm
  rw [bihomSliceProjFun_val] at hmx_val
  by_cases hnn : 0 ≤ pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) ∧
                 0 ≤ qm + (d : ℤ) * ((q_idx : ℤ) + 1)
  · rw [ite_eq_left_iff.mpr (fun hnot' => absurd hnn hnot')] at hmx_val
    rcases Ideal.Quotient.mk_surjective mx'.1 with ⟨G, hG⟩
    let F := bihomComponent (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
      (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat G
    have hF_mk : Ideal.Quotient.mk C.P F = mx.1 := by rw [hmx_val, ← hG, bihomQuotProj_mk]
    have hF_bihom : IsBihomogeneous F
        (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
        (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat := bihomComponent_isBihomogeneous _ _ _
    let num : BihomRing N M_gen := Qb * (weightedSegreEmb N M_gen k_seg rest_σ) ^ e * F
    have hnnx' : 0 ≤ (C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
      have h1 := hnn.1; have hq : (0 : ℤ) ≤ (e : ℤ) * (q_idx : ℤ) * (k_seg : ℤ) := by positivity
      dsimp only [pm] at h1; push_cast; linarith
    have hnny' : 0 ≤ (C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
      have h1 := hnn.2; have hq : (0 : ℤ) ≤ (e : ℤ) * (q_idx : ℤ) := by positivity
      dsimp only [qm] at h1; push_cast; linarith
    have hnum_bihom : IsBihomogeneous num
        ((C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
        ((C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
      have hrest_b : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg rest_σ) ^ e)
          (e * (q_idx * k_seg)) (e * q_idx) := by
        have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hrest_hom
        simpa [Nat.mul_comm] using h1.pow e
      have hmul := (hQb.mul hrest_b).mul hF_bihom
      have hdx : ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat + e * (q_idx * k_seg) +
          (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat =
          ((C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat := by
        have hZ : ((((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat + e * (q_idx * k_seg) +
            (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat : ℕ) : ℤ) =
            (C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hnn_ex, Int.toNat_of_nonneg hnn.1]
          dsimp only [pm]; ring
        omega
      have hdy : ((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat + e * q_idx +
          (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat =
          ((C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
        have hZ : ((((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat + e * q_idx +
            (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat : ℕ) : ℤ) =
            (C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
          push_cast; rw [Int.toNat_of_nonneg hnn_ey, Int.toNat_of_nonneg hnn.2]
          dsimp only [qm]; ring
        omega
      rwa [hdx, hdy] at hmul
    have hmem := C.mem_S_sigma_of_bihom m₀ σ hu (d + e) num hnnx' hnny' hnum_bihom
    have heq_val : (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
        (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P) mx.1 /
          (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) =
        fracPMap C.P num / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ (d + e) := by
      rw [← hF_mk]
      change (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
          (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) = _
      dsimp only [num]
      have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
        fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
      have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
        fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
      have hprod_f : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) =
          fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
            fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) := by
        rw [hprod_σ, map_mul, map_mul]
      have hrest_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) ≠ 0 := by
        intro h; apply hu_ne; rw [hprod_f, h, mul_zero]
      simp only [map_mul, map_pow, pow_add]
      rw [hprod_f, mul_pow]
      field_simp [pow_ne_zero d (mul_ne_zero huν₀_ne hrest_ne), pow_ne_zero e huν₀_ne, pow_ne_zero e hrest_ne]
      ring
    rwa [heq_val]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnn)] at hmx_val
    have hmx0 : mx.1 = 0 := hmx_val
    rw [hmx0, map_zero (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P)), zero_div, mul_zero]
    exact (C.S_sigma m₀ σ).zero_mem

/-- Multiplying an element of `S_sigma (m₀ + M) σ` by `Qb / u_{σ 0}^e` (where `Qb` has bidegree
`(e * k_seg - M * K * α, e - M * K * β)`) lands in `S_sigma m₀ σ`. -/
lemma S_sigma_mul_Q_div_u {q_idx : ℕ}
    (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P)
    (M e : ℕ) (Qb : BihomRing N M_gen)
    (hnn_ex : 0 ≤ (e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α))
    (hnn_ey : 0 ≤ (e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β))
    (hQb : IsBihomogeneous Qb
      ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat
      ((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat)
    (m₀ : ℤ) (v : FracP C.P) (hv : v ∈ C.S_sigma (m₀ + (M : ℤ)) σ) :
    (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ 0)))) ^ e) * v ∈
      C.S_sigma m₀ σ := by
  have : IsDomain (BihomRing N M_gen ⧸ C.P) := Ideal.Quotient.isDomain C.P
  let ν₀ := σ 0
  rcases hv with ⟨x, rfl⟩
  rcases x.prop with ⟨d, mx, hmx, hxx⟩
  rw [locToFrac_mk C.P C.hP _ _ σ hu x d mx hxx]
  have hprod_σ : simplexProd ℂ σ =
      (MvPolynomial.X ν₀ : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) *
        (∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)) := by
    unfold simplexProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
  let rest_σ : PolyRing ℂ (weightedSegreDim N M_gen k_seg) :=
    ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _)
  have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
    intro hm; apply hu; rw [hprod_σ, map_mul]; exact C.P.mul_mem_right _ hm
  have hrest_hom : rest_σ.IsHomogeneous q_idx := by
    have hcard : (Finset.univ.erase (0 : Fin (q_idx + 1))).card = q_idx := by simp
    rw [← hcard]
    have hprod_hom : ∀ S : Finset (Fin (q_idx + 1)),
        (∏ l ∈ S, (MvPolynomial.X (σ l) : PolyRing ℂ (weightedSegreDim N M_gen k_seg))).IsHomogeneous S.card := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert l S hl ih =>
        rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl, add_comm S.card 1]
        exact (MvPolynomial.isHomogeneous_X ℂ (σ l)).mul ih
    exact hprod_hom _
  let pm := C.p + (m₀ + (M : ℤ)) * (C.K : ℤ) * C.α
  let qm := C.q + (m₀ + (M : ℤ)) * (C.K : ℤ) * C.β
  have hmx_proj : (bihomSliceModule C.P C.hP k_seg pm qm).proj ((d : ℤ) * ((q_idx : ℤ) + 1)) mx = mx := by
    have h1 := GradedSModule.proj_of_mem (bihomSliceModule C.P C.hP k_seg pm qm)
      (d' := (d : ℤ) * ((q_idx : ℤ) + 1)) hmx
    simpa only [↓reduceIte] using h1
  let mx' : bihomSliceSubmodule C.P C.hP k_seg pm qm := mx
  have hmx_val : mx'.1 = (bihomSliceProjFun C.P C.hP k_seg pm qm ((d : ℤ) * ((q_idx : ℤ) + 1)) mx').1 :=
    congrArg Subtype.val hmx_proj.symm
  rw [bihomSliceProjFun_val] at hmx_val
  by_cases hnn : 0 ≤ pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) ∧
                 0 ≤ qm + (d : ℤ) * ((q_idx : ℤ) + 1)
  · rw [ite_eq_left_iff.mpr (fun hnot' => absurd hnn hnot')] at hmx_val
    rcases Ideal.Quotient.mk_surjective mx'.1 with ⟨G, hG⟩
    let F := bihomComponent (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
      (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat G
    have hF_mk : Ideal.Quotient.mk C.P F = mx.1 := by rw [hmx_val, ← hG, bihomQuotProj_mk]
    have hF_bihom : IsBihomogeneous F
        (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
        (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat := bihomComponent_isBihomogeneous _ _ _
    let num : BihomRing N M_gen := Qb * (weightedSegreEmb N M_gen k_seg rest_σ) ^ e * F
    have hnnx' : 0 ≤ (C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
      have h1 := hnn.1; have hq : (0 : ℤ) ≤ (e : ℤ) * (q_idx : ℤ) * (k_seg : ℤ) := by positivity
      dsimp only [pm] at h1; push_cast; linarith
    have hnny' : 0 ≤ (C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
      have h1 := hnn.2; have hq : (0 : ℤ) ≤ (e : ℤ) * (q_idx : ℤ) := by positivity
      dsimp only [qm] at h1; push_cast; linarith
    have hnum_bihom : IsBihomogeneous num
        ((C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat
        ((C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
      have hrest_b : IsBihomogeneous ((weightedSegreEmb N M_gen k_seg rest_σ) ^ e)
          (e * (q_idx * k_seg)) (e * q_idx) := by
        have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg) hrest_hom
        simpa [Nat.mul_comm] using h1.pow e
      have hmul := (hQb.mul hrest_b).mul hF_bihom
      have hdx : ((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat + e * (q_idx * k_seg) +
          (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat =
          ((C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat := by
        have hZ : ((((e : ℤ) * (k_seg : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.α)).toNat + e * (q_idx * k_seg) +
            (pm + ((d : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ)).toNat : ℕ) : ℤ) =
            (C.p + m₀ * (C.K : ℤ) * C.α) + (((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)) * (k_seg : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hnn_ex, Int.toNat_of_nonneg hnn.1]
          dsimp only [pm]; ring
        omega
      have hdy : ((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat + e * q_idx +
          (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat =
          ((C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1)).toNat := by
        have hZ : ((((e : ℤ) - (M : ℤ) * ((C.K : ℤ) * C.β)).toNat + e * q_idx +
            (qm + (d : ℤ) * ((q_idx : ℤ) + 1)).toNat : ℕ) : ℤ) =
            (C.q + m₀ * (C.K : ℤ) * C.β) + ((d + e : ℕ) : ℤ) * ((q_idx : ℤ) + 1) := by
          push_cast; rw [Int.toNat_of_nonneg hnn_ey, Int.toNat_of_nonneg hnn.2]
          dsimp only [qm]; ring
        omega
      rwa [hdx, hdy] at hmul
    have hmem := C.mem_S_sigma_of_bihom m₀ σ hu (d + e) num hnnx' hnny' hnum_bihom
    have heq_val : (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
        (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P) mx.1 /
          (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) =
        fracPMap C.P num / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ (d + e) := by
      rw [← hF_mk]
      change (fracPMap C.P Qb / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
          (fracPMap C.P F / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ))) ^ d) = _
      dsimp only [num]
      have hu_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) ≠ 0 :=
        fun h => hu ((fracPMap_eq_zero_iff C.P _).mp h)
      have huν₀_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 :=
        fun h => huν₀ ((fracPMap_eq_zero_iff C.P _).mp h)
      have hprod_f : fracPMap C.P (weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ)) =
          fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
            fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) := by
        rw [hprod_σ, map_mul, map_mul]
      have hrest_ne : fracPMap C.P (weightedSegreEmb N M_gen k_seg rest_σ) ≠ 0 := by
        intro h; apply hu_ne; rw [hprod_f, h, mul_zero]
      simp only [map_mul, map_pow, pow_add]
      rw [hprod_f, mul_pow]
      field_simp [pow_ne_zero d (mul_ne_zero huν₀_ne hrest_ne), pow_ne_zero e huν₀_ne, pow_ne_zero e hrest_ne]
      ring
    rwa [heq_val]
  · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnn)] at hmx_val
    have hmx0 : mx.1 = 0 := hmx_val
    rw [hmx0, map_zero (algebraMap (BihomRing N M_gen ⧸ C.P) (FracP C.P)), zero_div, mul_zero]
    exact (C.S_sigma m₀ σ).zero_mem

/-- Restriction map in the `τ`-direction for `BiLoc n`. -/
noncomputable def resTau (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx (p_idx + 1)) (j : Fin (p_idx + 2))
    (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx) :
    C.BiLoc n (face τ j) σ →ₗ[ℂ] C.BiLoc n τ σ where
  toFun v :=
    if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0 then 0
    else ⟨v.1, C.BiLoc_mono_face_tau n τ j σ (fun hm => h (Or.inl hm)) (fun hm => h (Or.inr hm)) v.2⟩
  map_add' x y := by split_ifs <;> [simp; rfl]
  map_smul' c x := by split_ifs <;> [simp; rfl]

/-- Restriction map in the `σ`-direction for `BiLoc n`. -/
noncomputable def resSigma (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx)
    (σ : Simplex (weightedSegreDim N M_gen k_seg) (q_idx + 1)) (j : Fin (q_idx + 2)) :
    C.BiLoc n τ (face σ j) →ₗ[ℂ] C.BiLoc n τ σ where
  toFun v :=
    if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0 then 0
    else ⟨v.1, C.BiLoc_mono_face_sigma n τ σ j (fun hm => h (Or.inl hm)) (fun hm => h (Or.inr hm)) v.2⟩
  map_add' x y := by split_ifs <;> [simp; rfl]
  map_smul' c x := by split_ifs <;> [simp; rfl]

lemma resTau_val (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx (p_idx + 1)) (j : Fin (p_idx + 2))
    (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx)
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0)
    (v : C.BiLoc n (face τ j) σ) :
    (C.resTau n τ j σ v).1 = v.1 := by
  unfold resTau; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hu, hxi, or_self, ↓reduceDIte]

lemma resSigma_val (n : ℕ) {p_idx q_idx : ℕ}
    (τ : Simplex C.R_idx p_idx)
    (σ : Simplex (weightedSegreDim N M_gen k_seg) (q_idx + 1)) (j : Fin (q_idx + 2))
    (hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P) (hxi : C.xiProd τ ≠ 0)
    (v : C.BiLoc n τ (face σ j)) :
    (C.resSigma n τ σ j v).1 = v.1 := by
  unfold resSigma; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hu, hxi, or_self, ↓reduceDIte]

@[simp] lemma xiProd_vertexSimplex (idx : Fin (C.R_idx + 1)) :
    C.xiProd (vertexSimplex idx) = C.xi idx := by
  unfold xiProd; rw [Fin.prod_univ_one]; rfl

/-- Standard alternating sum cancellation for simplicial `face (face τ i) j`. -/
private lemma alternating_double_sum_zero {M_idx d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Simplex M_idx (d + 2)) (f : Simplex M_idx d → V) :
    ∑ i : Fin (d + 3), ((-1 : ℂ) ^ (i : ℕ)) •
      (∑ j : Fin (d + 2), ((-1 : ℂ) ^ (j : ℕ)) • f (face (face τ i) j)) = 0 := by
  simp_rw [Finset.smul_sum, smul_smul]
  have hsplit : ∀ i : Fin (d + 3),
      (∑ j : Fin (d + 2), ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) • f (face (face τ i) j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => (j : ℕ) < (i : ℕ)),
        ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) • f (face (face τ i) j)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => (i : ℕ) ≤ (j : ℕ)),
        ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) • f (face (face τ i) j)) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (d + 2) => (j : ℕ) < (i : ℕ))]
    congr 1
    refine Finset.sum_congr (by ext j; simp [not_lt]) fun _ _ => rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hneg :
      (∑ x ∈ Finset.univ.sigma (fun i : Fin (d + 3) => Finset.univ.filter (fun j : Fin (d + 2) => (j : ℕ) < (i : ℕ))),
        ((-1 : ℂ) ^ (x.1 : ℕ) * (-1 : ℂ) ^ (x.2 : ℕ)) • f (face (face τ x.1) x.2)) =
      -(∑ y ∈ Finset.univ.sigma (fun i : Fin (d + 3) => Finset.univ.filter (fun j : Fin (d + 2) => (i : ℕ) ≤ (j : ℕ))),
        ((-1 : ℂ) ^ (y.1 : ℕ) * (-1 : ℂ) ^ (y.2 : ℕ)) • f (face (face τ y.1) y.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun x => ⟨x.2.castSucc, ⟨x.1.val - 1, by omega⟩⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_castSucc] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx₁ hx₂
      have h1 : x₁.2.castSucc = x₂.2.castSucc := congrArg Sigma.fst heq
      have h2' : x₁.1.val - 1 = x₂.1.val - 1 := by
        have h2 : (⟨x₁.1.val - 1, by omega⟩ : Fin (d + 2)) = ⟨x₂.1.val - 1, by omega⟩ :=
          eq_of_heq (Sigma.ext_iff.mp heq).2
        exact congrArg Fin.val h2
      exact Sigma.ext (Fin.ext (by omega)) (heq_of_eq (Fin.castSucc_injective _ h1))
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
      have hy1_lt : y.1.val < d + 2 := by omega
      refine ⟨⟨y.2.succ, ⟨y.1.val, hy1_lt⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_succ]; omega
      · refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
        · change (y.1 : ℕ) = (y.1 : ℕ); rfl
        · change (y.2.val + 1) - 1 = y.2.val; omega
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      have hface : face (face τ x.1) x.2 = face (face τ x.2.castSucc) ⟨x.1.val - 1, by omega⟩ := by
        ext l
        apply congrArg (fun a => (τ a).val)
        change x.1.succAbove (x.2.succAbove l) =
          x.2.castSucc.succAbove ((⟨x.1.val - 1, by omega⟩ : Fin (d + 2)).succAbove l)
        apply Fin.ext
        simp only [Fin.succAbove]
        split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
      rw [hface, ← neg_smul]
      congr 1
      have hi : (x.1 : ℕ) = (x.1.val - 1) + 1 := by omega
      conv_lhs => rw [hi, pow_succ]
      simp only [Fin.val_castSucc]
      ring
  rw [hneg, neg_add_cancel]

/-- **Ordered Čech Cone Contraction Identity (`ordered_cech_cone_identity`):** -/
private lemma ordered_cech_cone_identity {M_idx d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (i₀ : Fin (M_idx + 1)) (τ : Simplex M_idx (d + 1)) (f : Simplex M_idx (d + 1) → V)
    (hcoc : ∀ (hnot : i₀ ∉ Set.range τ),
      ∑ l : Fin (d + 3), ((-1 : ℂ) ^ (l : ℕ)) • f (face (insertEmb i₀ τ hnot) l) = 0) :
    (∑ j : Fin (d + 2), ((-1 : ℂ) ^ (j : ℕ)) •
      (if h : i₀ ∈ Set.range (face τ j) then (0 : V)
       else ((-1 : ℂ) ^ (insertPos i₀ (face τ j) h : ℕ)) • f (insertEmb i₀ (face τ j) h))) = f τ := by
  by_cases hmem : i₀ ∈ Set.range τ
  · rcases hmem with ⟨k, hk⟩
    rw [Finset.sum_eq_single k]
    · have hnot : i₀ ∉ Set.range (face τ k) := by
        rintro ⟨l, hl⟩
        have hinj := τ.injective (hl.trans hk.symm)
        exact Fin.succAbove_ne k l hinj
      simp only [hnot, ↓reduceDIte]; rw [smul_smul, ← pow_add]
      have hpos : insertPos i₀ (face τ k) hnot = k := by
        subst hk; exact insertPos_face_of_eq τ k hnot
      have hemb : insertEmb i₀ (face τ k) hnot = τ := by
        subst hk; exact insertEmb_face_of_eq τ k hnot
      rw [hpos, hemb]
      have hsign : (-1 : ℂ) ^ ((k : ℕ) + (k : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_smul]
    · intro j _ hjk
      have hin : i₀ ∈ Set.range (face τ j) := by
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hjk.symm
        exact ⟨l, by change τ (j.succAbove l) = i₀; rw [hl, hk]⟩
      simp only [hin, ↓reduceDIte, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  · let τ' := insertEmb i₀ τ hmem
    let p := insertPos i₀ τ hmem
    have hface_p : face τ' p = τ := face_insertEmb_insertPos i₀ τ hmem
    have hterm : ∀ j : Fin (d + 2),
        ((-1 : ℂ) ^ (j : ℕ)) •
          (if h : i₀ ∈ Set.range (face τ j) then (0 : V)
           else ((-1 : ℂ) ^ (insertPos i₀ (face τ j) h : ℕ)) • f (insertEmb i₀ (face τ j) h)) =
        - (((-1 : ℂ) ^ (p : ℕ)) • (((-1 : ℂ) ^ ((p.succAbove j : Fin (d + 3)) : ℕ)) • f (face τ' (p.succAbove j)))) := by
      intro j
      have hnot : i₀ ∉ Set.range (face τ j) := by
        rintro ⟨l, hl⟩; exact hmem ⟨j.succAbove l, hl⟩
      simp only [hnot, ↓reduceDIte]; rw [smul_smul, smul_smul, ← neg_smul]
      have hemb : insertEmb i₀ (face τ j) hnot = face τ' (p.succAbove j) :=
        insertEmb_face_of_notMem i₀ τ hmem j hnot
      have hsign : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (insertPos i₀ (face τ j) hnot : ℕ) =
          - ((-1 : ℂ) ^ (p : ℕ) * (-1 : ℂ) ^ ((p.succAbove j : Fin (d + 3)) : ℕ)) := by
        simpa [p] using (sign_insertPos_face (K := ℂ) i₀ τ hmem j hnot)
      rw [hemb, hsign]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_neg_distrib, ← Finset.smul_sum]
    have hcoc' := hcoc hmem
    rw [Fin.sum_univ_succAbove _ p, hface_p] at hcoc'
    have hsum_eq : (∑ j : Fin (d + 2), ((-1 : ℂ) ^ ((p.succAbove j : Fin (d + 3)) : ℕ)) • f (face τ' (p.succAbove j))) =
        - (((-1 : ℂ) ^ (p : ℕ)) • f τ) := eq_neg_of_add_eq_zero_right hcoc'
    rw [hsum_eq, smul_neg, neg_neg, smul_smul, ← pow_add]
    have hsign : (-1 : ℂ) ^ ((p : ℕ) + (p : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_smul]

/-- Double complex object `E p q = (τ, σ) ↦ BiLoc n τ σ`. -/
abbrev dcObj (n p_idx q_idx : ℕ) : Type :=
  (τ : Simplex C.R_idx p_idx) → (σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx) → C.BiLoc n τ σ

/-- Horizontal differential `dh : dcObj n p q →ₗ[ℂ] dcObj n (p + 1) q`. -/
noncomputable def dcDh (n p_idx q_idx : ℕ) : C.dcObj n p_idx q_idx →ₗ[ℂ] C.dcObj n (p_idx + 1) q_idx where
  toFun x τ σ := ∑ j : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resTau n τ j σ (x (face τ j) σ)
  map_add' x y := by
    funext τ σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext τ σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Vertical differential `dv : dcObj n p q →ₗ[ℂ] dcObj n p (q + 1)`. -/
noncomputable def dcDv (n p_idx q_idx : ℕ) : C.dcObj n p_idx q_idx →ₗ[ℂ] C.dcObj n p_idx (q_idx + 1) where
  toFun x τ σ := ∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j (x τ (face σ j))
  map_add' x y := by
    funext τ σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext τ σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Augmentation `εA : CechCochain M_n q →ₗ[ℂ] dcObj n 0 q`. -/
noncomputable def dcEpsA (n q_idx : ℕ) :
    CechCochain (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
      (C.q + (n : ℤ) * (C.K : ℤ) * C.β)) q_idx →ₗ[ℂ] C.dcObj n 0 q_idx where
  toFun c τ σ :=
    if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0 then 0
    else ⟨locToFrac C.P C.hP _ _ σ (c σ),
      C.S_sigma_le_BiLoc n τ σ (fun hm => h (Or.inl hm)) (fun hm => h (Or.inr hm)) ⟨c σ, rfl⟩⟩
  map_add' x y := by
    funext τ σ; apply Subtype.ext
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · simp only [h, ↓reduceDIte, Pi.add_apply, ZeroMemClass.coe_zero, add_zero]
    · simp only [h, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, map_add]
  map_smul' c x := by
    funext τ σ; apply Subtype.ext
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, ZeroMemClass.coe_zero, smul_zero]
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, map_smul]

/-- Augmentation `εB : CechCochain (N_mod.twist n) p →ₗ[ℂ] dcObj n p 0`. -/
noncomputable def dcEpsB (n p_idx : ℕ) :
    CechCochain (C.N_mod.twist (n : ℤ)) p_idx →ₗ[ℂ] C.dcObj n p_idx 0 where
  toFun c τ σ :=
    if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0 then 0
    else ⟨C.nLocToFrac (n : ℤ) τ (c τ),
      C.range_nLocToFrac_le_BiLoc n τ σ (fun hm => h (Or.inl hm)) (fun hm => h (Or.inr hm)) ⟨c τ, rfl⟩⟩
  map_add' x y := by
    funext τ σ; apply Subtype.ext
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · simp only [h, ↓reduceDIte, Pi.add_apply, ZeroMemClass.coe_zero, add_zero]
    · simp only [h, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, map_add]
  map_smul' c x := by
    funext τ σ; apply Subtype.ext
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, ZeroMemClass.coe_zero, smul_zero]
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, SetLike.val_smul, map_smul]

lemma dcDh_comp (n p_idx q_idx : ℕ) :
    (C.dcDh n (p_idx + 1) q_idx).comp (C.dcDh n p_idx q_idx) = 0 := by
  refine LinearMap.ext fun x => funext fun τ => funext fun σ => ?_
  by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
  · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
    exact Subsingleton.elim _ _
  · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
    apply Subtype.ext
    change (∑ i : Fin (p_idx + 3), ((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i σ
      (∑ j : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resTau n (face τ i) j σ (x (face (face τ i) j) σ))).1 = 0
    rw [AddSubmonoidClass.coe_finsetSum]
    have hterm : ∀ i : Fin (p_idx + 3),
        (((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i σ
          (∑ j : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resTau n (face τ i) j σ (x (face (face τ i) j) σ))).1 =
        ((-1 : ℂ) ^ (i : ℕ)) • ∑ j : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • (x (face (face τ i) j) σ).1 := by
      intro i
      have hxi_i : C.xiProd (face τ i) ≠ 0 := fun hm => hxi (by rw [C.xiProd_eq_mul_face τ i, hm, mul_zero])
      rw [SetLike.val_smul, C.resTau_val n τ i σ hu hxi, AddSubmonoidClass.coe_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [SetLike.val_smul, C.resTau_val n (face τ i) j σ hu hxi_i]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact alternating_double_sum_zero τ (fun ρ => (x ρ σ).1)

lemma dcDv_comp (n p_idx q_idx : ℕ) :
    (C.dcDv n p_idx (q_idx + 1)).comp (C.dcDv n p_idx q_idx) = 0 := by
  refine LinearMap.ext fun x => funext fun τ => funext fun σ => ?_
  by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
  · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
    exact Subsingleton.elim _ _
  · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
    apply Subtype.ext
    change (∑ i : Fin (q_idx + 3), ((-1 : ℂ) ^ (i : ℕ)) • C.resSigma n τ σ i
      (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ (face σ i) j (x τ (face (face σ i) j)))).1 = 0
    rw [AddSubmonoidClass.coe_finsetSum]
    have hterm : ∀ i : Fin (q_idx + 3),
        (((-1 : ℂ) ^ (i : ℕ)) • C.resSigma n τ σ i
          (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ (face σ i) j (x τ (face (face σ i) j)))).1 =
        ((-1 : ℂ) ^ (i : ℕ)) • ∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • (x τ (face (face σ i) j)).1 := by
      intro i
      have hu_i : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ i)) ∉ C.P := by
        intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ i, map_mul]; exact C.P.mul_mem_left _ hm
      rw [SetLike.val_smul, C.resSigma_val n τ σ i hu hxi, AddSubmonoidClass.coe_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [SetLike.val_smul, C.resSigma_val n τ (face σ i) j hu_i hxi]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact alternating_double_sum_zero σ (fun ρ => (x τ ρ).1)

lemma dcComm (n p_idx q_idx : ℕ) :
    (C.dcDv n (p_idx + 1) q_idx).comp (C.dcDh n p_idx q_idx) =
      (C.dcDh n p_idx (q_idx + 1)).comp (C.dcDv n p_idx q_idx) := by
  refine LinearMap.ext fun x => funext fun τ => funext fun σ => ?_
  by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
  · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
    exact Subsingleton.elim _ _
  · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
    apply Subtype.ext
    change (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j
      (∑ i : Fin (p_idx + 2), ((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i (face σ j) (x (face τ i) (face σ j)))).1 =
      (∑ i : Fin (p_idx + 2), ((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i σ
      (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n (face τ i) σ j (x (face τ i) (face σ j)))).1
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    have hL : ∀ j : Fin (q_idx + 2),
        (((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j
          (∑ i : Fin (p_idx + 2), ((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i (face σ j) (x (face τ i) (face σ j)))).1 =
        ∑ i : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • ((-1 : ℂ) ^ (i : ℕ)) • (x (face τ i) (face σ j)).1 := by
      intro j
      have hu_j : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j)) ∉ C.P := by
        intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ j, map_mul]; exact C.P.mul_mem_left _ hm
      rw [SetLike.val_smul, C.resSigma_val n τ σ j hu hxi, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, C.resTau_val n τ i (face σ j) hu_j hxi]
    have hR : ∀ i : Fin (p_idx + 2),
        (((-1 : ℂ) ^ (i : ℕ)) • C.resTau n τ i σ
          (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n (face τ i) σ j (x (face τ i) (face σ j)))).1 =
        ∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (i : ℕ)) • ((-1 : ℂ) ^ (j : ℕ)) • (x (face τ i) (face σ j)).1 := by
      intro i
      have hxi_i : C.xiProd (face τ i) ≠ 0 := fun hm => hxi (by rw [C.xiProd_eq_mul_face τ i, hm, mul_zero])
      rw [SetLike.val_smul, C.resTau_val n τ i σ hu hxi, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SetLike.val_smul, C.resSigma_val n (face τ i) σ j hu hxi_i]
    rw [Finset.sum_congr rfl (fun j _ => hL j), Finset.sum_congr rfl (fun i _ => hR i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma dcEpsA_inj (n q_idx : ℕ) : Function.Injective (C.dcEpsA n q_idx) := by
  intro c₁ c₂ heq
  funext σ
  apply locToFrac_injective C.P C.hP _ _ σ
  by_cases hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P
  · unfold locToFrac; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp [hu]
  · let ν₀ := σ 0
    have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
      intro hm; apply hu
      have hsp : simplexProd ℂ σ = (MvPolynomial.X ν₀ : PolyRing ℂ _) *
          ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _) := by
        unfold simplexProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
      rw [hsp, map_mul]; exact C.P.mul_mem_right _ hm
    rcases bihom_bpf_partition_of_unity_frac C.hk_seg C.P C.hP C.hSat C.hProper C.K C.α C.β C.w C.hncz ν₀ huν₀ 1 with
      ⟨e, Q, _, _, _, hpart⟩
    have hex_b : ∃ b : Fin (C.s + 1), C.xi (C.eIdx.symm (ν₀, b)) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (1 : FracP C.P) = 0 := by
        rw [← hpart]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hb : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
            cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b) = 0 := by
          have h1 := hall b; dsimp only [xi] at h1; simpa using h1
        rw [pow_one, hb, mul_zero]
      exact one_ne_zero h0
    rcases hex_b with ⟨b, hb⟩
    let τ₀ := vertexSimplex (C.eIdx.symm (ν₀, b))
    have hxi₀ : C.xiProd τ₀ ≠ 0 := by dsimp only [τ₀]; rwa [C.xiProd_vertexSimplex]
    have hval := congrArg (fun f : C.dcObj n 0 q_idx => (f τ₀ σ).1) heq
    dsimp only [dcEpsA, LinearMap.coe_mk, AddHom.coe_mk] at hval
    simpa only [hu, hxi₀, or_self, ↓reduceDIte] using hval

lemma dcEpsA_comm (n q_idx : ℕ) :
    (C.dcDv n 0 q_idx).comp (C.dcEpsA n q_idx) =
      (C.dcEpsA n (q_idx + 1)).comp (cechDiff _ q_idx) := by
  refine LinearMap.ext fun c => funext fun τ => funext fun σ => ?_
  by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
  · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
    exact Subsingleton.elim _ _
  · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
    apply Subtype.ext
    dsimp only [LinearMap.comp_apply, dcDv, dcEpsA, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hu, hxi, or_self, ↓reduceDIte, AddSubmonoidClass.coe_finsetSum]
    change ∑ j : Fin (q_idx + 2), _ = locToFrac C.P C.hP _ _ σ (cechDiff _ q_idx c σ)
    unfold cechDiff
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu_j : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j)) ∉ C.P := by
      intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ j, map_mul]; exact C.P.mul_mem_left _ hm
    rw [SetLike.val_smul, C.resSigma_val n τ σ j hu hxi]
    simp only [hu_j, or_self, ↓reduceDIte, locToFrac_resMap C.P C.hP _ _ σ j hu]

lemma dcEpsB_inj (n p_idx : ℕ) : Function.Injective (C.dcEpsB n p_idx) := by
  intro c₁ c₂ heq
  funext τ
  apply C.nLocToFrac_injective (n : ℤ) τ
  by_cases hxi : C.xiProd τ = 0
  · unfold nLocToFrac; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; simp [hxi]
  · let ν₀ := (C.eIdx (τ 0)).1
    have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
      intro hm; apply hxi
      have hsp : C.xiProd τ = C.xi (τ 0) * ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
        unfold xiProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (p_idx + 1)))]
      rw [hsp]; dsimp only [xi, ν₀]
      rw [(fracPMap_eq_zero_iff C.P _).mpr hm, zero_mul, zero_mul]
    have hu_vtx : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (vertexSimplex ν₀)) ∉ C.P := by
      rwa [simplexProd_vertexSimplex]
    have hval := congrArg (fun f : C.dcObj n p_idx 0 => (f τ (vertexSimplex ν₀)).1) heq
    dsimp only [dcEpsB, LinearMap.coe_mk, AddHom.coe_mk] at hval
    simpa only [hu_vtx, hxi, or_self, ↓reduceDIte] using hval

lemma dcEpsB_comm (n p_idx : ℕ) :
    (C.dcDh n p_idx 0).comp (C.dcEpsB n p_idx) =
      (C.dcEpsB n (p_idx + 1)).comp (cechDiff (C.N_mod.twist (n : ℤ)) p_idx) := by
  refine LinearMap.ext fun c => funext fun τ => funext fun σ => ?_
  by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
  · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
    exact Subsingleton.elim _ _
  · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
    have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
    apply Subtype.ext
    dsimp only [LinearMap.comp_apply, dcDh, dcEpsB, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hu, hxi, or_self, ↓reduceDIte, AddSubmonoidClass.coe_finsetSum]
    change ∑ j : Fin (p_idx + 2), _ = C.nLocToFrac (n : ℤ) τ (cechDiff (C.N_mod.twist (n : ℤ)) p_idx c τ)
    unfold cechDiff
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxi_j : C.xiProd (face τ j) ≠ 0 := fun hm => hxi (by rw [C.xiProd_eq_mul_face τ j, hm, mul_zero])
    rw [SetLike.val_smul, C.resTau_val n τ j σ hu hxi]
    simp only [hxi_j, or_self, ↓reduceDIte, C.nLocToFrac_resMap (n : ℤ) τ j hxi]

lemma dcRowExact0 (n q_idx : ℕ) :
    LinearMap.range (C.dcEpsA n q_idx) = LinearMap.ker (C.dcDh n 0 q_idx) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c, rfl⟩
    funext τ σ
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
      exact Subsingleton.elim _ _
    · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
      have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
      apply Subtype.ext
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) • C.resTau n τ j σ (C.dcEpsA n q_idx c (face τ j) σ)).1 = 0
      rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two]
      have hxi0 : C.xiProd (face τ 0) ≠ 0 := fun hm => hxi (by rw [C.xiProd_eq_mul_face τ 0, hm, mul_zero])
      have hxi1 : C.xiProd (face τ 1) ≠ 0 := fun hm => hxi (by rw [C.xiProd_eq_mul_face τ 1, hm, mul_zero])
      rw [SetLike.val_smul, SetLike.val_smul, C.resTau_val n τ 0 σ hu hxi, C.resTau_val n τ 1 σ hu hxi]
      dsimp only [dcEpsA, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [hu, hxi0, hxi1, or_self, ↓reduceDIte]; simp
  · intro hx
    have hex_σ : ∀ σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx,
        ∃ u : LocDegZero (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
          (C.q + (n : ℤ) * (C.K : ℤ) * C.β)) σ,
          ∀ τ : Simplex C.R_idx 0,
            weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P → C.xiProd τ ≠ 0 →
            locToFrac C.P C.hP _ _ σ u = (x τ σ).1 := by
      intro σ
      by_cases hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P
      · exact ⟨0, fun _ hnot => absurd hu hnot⟩
      · let ν₀ := σ 0
        have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
          intro hm; apply hu
          have hsp : simplexProd ℂ σ = (MvPolynomial.X ν₀ : PolyRing ℂ _) *
              ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _) := by
            unfold simplexProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
          rw [hsp, map_mul]; exact C.P.mul_mem_right _ hm
        have hconst : ∀ τ₁ τ₂ : Simplex C.R_idx 0, C.xiProd τ₁ ≠ 0 → C.xiProd τ₂ ≠ 0 →
            (x τ₁ σ).1 = (x τ₂ σ).1 := by
          intro τ₁ τ₂ h1 h2
          by_cases heq_v : τ₁ 0 = τ₂ 0
          · have hτ : τ₁ = τ₂ := by ext l; fin_cases l; exact congrArg Fin.val heq_v
            rw [hτ]
          · have hpair : ∀ (i j : Fin (C.R_idx + 1)), i < j → C.xi i ≠ 0 → C.xi j ≠ 0 →
                (x (vertexSimplex i) σ).1 = (x (vertexSimplex j) σ).1 := by
              intro i j hij hi hj
              let τ12 : Simplex C.R_idx 1 :=
                OrderEmbedding.ofStrictMono ![i, j] (Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; exact hij)
              have hxi12 : C.xiProd τ12 ≠ 0 := by
                unfold xiProd; rw [Fin.prod_univ_two]; exact mul_ne_zero hi hj
              have h0 := congrArg (fun f : C.dcObj n 1 q_idx => (f τ12 σ).1) hx
              change (∑ l : Fin 2, ((-1 : ℂ) ^ (l : ℕ)) • C.resTau n τ12 l σ (x (face τ12 l) σ)).1 = 0 at h0
              rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two, SetLike.val_smul, SetLike.val_smul,
                C.resTau_val n τ12 0 σ hu hxi12, C.resTau_val n τ12 1 σ hu hxi12] at h0
              have hf0 : face τ12 0 = vertexSimplex j := by ext l; fin_cases l; rfl
              have hf1 : face τ12 1 = vertexSimplex i := by ext l; fin_cases l; rfl
              rw [hf0, hf1] at h0
              simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
              exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)).symm
            have hτ1 : τ₁ = vertexSimplex (τ₁ 0) := by ext l; fin_cases l; rfl
            have hτ2 : τ₂ = vertexSimplex (τ₂ 0) := by ext l; fin_cases l; rfl
            have hi1 : C.xi (τ₁ 0) ≠ 0 := by rw [hτ1, C.xiProd_vertexSimplex] at h1; exact h1
            have hi2 : C.xi (τ₂ 0) ≠ 0 := by rw [hτ2, C.xiProd_vertexSimplex] at h2; exact h2
            rw [hτ1, hτ2]
            rcases lt_or_gt_of_ne heq_v with hlt | hgt
            · exact hpair (τ₁ 0) (τ₂ 0) hlt hi1 hi2
            · exact (hpair (τ₂ 0) (τ₁ 0) hgt hi2 hi1).symm
        have hex_a : ∀ b : Fin (C.s + 1), ∃ a : ℕ,
            C.xi (C.eIdx.symm (ν₀, b)) ≠ 0 →
            (C.xi (C.eIdx.symm (ν₀, b))) ^ a * (x (vertexSimplex (C.eIdx.symm (ν₀, b))) σ).1 ∈
              C.S_sigma ((n : ℤ) + (a : ℤ) * ((0 : ℕ) + 1)) σ := by
          intro b
          by_cases hxi_b : C.xi (C.eIdx.symm (ν₀, b)) = 0
          · exact ⟨0, fun h => absurd hxi_b h⟩
          · have hxi_v : C.xiProd (vertexSimplex (C.eIdx.symm (ν₀, b))) ≠ 0 := by
              rwa [C.xiProd_vertexSimplex]
            have hmem := (x (vertexSimplex (C.eIdx.symm (ν₀, b))) σ).2
            rw [C.mem_BiLoc_iff n _ σ hu hxi_v] at hmem
            rcases hmem with ⟨a, ha⟩
            rw [C.xiProd_vertexSimplex] at ha
            exact ⟨a, fun _ => ha⟩
        choose a_fn ha_fn using hex_a
        let M : ℕ := Finset.univ.sup a_fn + 1
        rcases bihom_bpf_partition_of_unity_frac C.hk_seg C.P C.hP C.hSat C.hProper C.K C.α C.β C.w C.hncz ν₀ huν₀ M with
          ⟨e, Q, hnn_ex, hnn_ey, hQ_bihom, hpart⟩
        have hex_b0 : ∃ b₀ : Fin (C.s + 1), C.xi (C.eIdx.symm (ν₀, b₀)) ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : (1 : FracP C.P) = 0 := by
            rw [← hpart]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hb : fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀)) *
                cechH0ToFrac C.P C.hP C.hSat C.hProper (C.w b) = 0 := by
              have h1 := hall b; dsimp only [xi] at h1; simpa using h1
            rw [hb, zero_pow (by dsimp only [M]; omega), mul_zero]
          exact one_ne_zero h0
        rcases hex_b0 with ⟨b₀, hb₀⟩
        let v₀ : FracP C.P := (x (vertexSimplex (C.eIdx.symm (ν₀, b₀))) σ).1
        have hv0_mem : v₀ ∈ C.S_sigma (n : ℤ) σ := by
          have h1 : v₀ = ∑ b : Fin (C.s + 1),
              (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                (C.xi (C.eIdx.symm (ν₀, b))) ^ M * v₀ := by
            rw [← Finset.sum_mul]
            have hpart' : (∑ b : Fin (C.s + 1),
                (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                  (C.xi (C.eIdx.symm (ν₀, b))) ^ M) = 1 := by
              simpa [xi] using hpart
            rw [hpart', one_mul]
          rw [h1]
          refine (C.S_sigma (n : ℤ) σ).sum_mem fun b _ => ?_
          by_cases hxi_b : C.xi (C.eIdx.symm (ν₀, b)) = 0
          · rw [hxi_b, zero_pow (by dsimp only [M]; omega), mul_zero, zero_mul]
            exact (C.S_sigma _ σ).zero_mem
          · have hb₀_v : C.xiProd (vertexSimplex (C.eIdx.symm (ν₀, b₀))) ≠ 0 := by
              rw [C.xiProd_vertexSimplex]; exact hb₀
            have hxi_bv : C.xiProd (vertexSimplex (C.eIdx.symm (ν₀, b))) ≠ 0 := by
              rw [C.xiProd_vertexSimplex]; exact hxi_b
            have hv_eq : v₀ = (x (vertexSimplex (C.eIdx.symm (ν₀, b))) σ).1 := hconst _ _ hb₀_v hxi_bv
            rw [hv_eq]
            have haM : a_fn b ≤ M := le_trans (Finset.le_sup (Finset.mem_univ b)) (Nat.le_succ _)
            have hbase := ha_fn b hxi_b
            have hrearr : (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                (C.xi (C.eIdx.symm (ν₀, b))) ^ M * (x (vertexSimplex (C.eIdx.symm (ν₀, b))) σ).1 =
                (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                ((C.xi (C.eIdx.symm (ν₀, b))) ^ (M - a_fn b) *
                  ((C.xi (C.eIdx.symm (ν₀, b))) ^ (a_fn b) * (x (vertexSimplex (C.eIdx.symm (ν₀, b))) σ).1)) := by
              have hM : (C.xi (C.eIdx.symm (ν₀, b))) ^ M =
                  (C.xi (C.eIdx.symm (ν₀, b))) ^ (M - a_fn b) * (C.xi (C.eIdx.symm (ν₀, b))) ^ (a_fn b) := by
                rw [← pow_add, Nat.sub_add_cancel haM]
              rw [hM]; ring
            rw [hrearr]
            have hpow_xi : ∀ (k : ℕ) (m : ℤ) (u : FracP C.P), u ∈ C.S_sigma m σ →
                (C.xi (C.eIdx.symm (ν₀, b))) ^ k * u ∈ C.S_sigma (m + (k : ℤ)) σ := by
              intro k; induction k with
              | zero => intro m u hu'; simpa using hu'
              | succ k ih =>
                intro m u hu'
                rw [pow_succ', mul_assoc]
                have hstep := C.S_sigma_mul_xi (m + (k : ℤ)) σ hu (C.eIdx.symm (ν₀, b)) (ih m u hu')
                have heq : m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
                rwa [heq] at hstep
            have hmid := hpow_xi (M - a_fn b) _ _ hbase
            have hdeg_mid : (n : ℤ) + (a_fn b : ℤ) * ((0 : ℕ) + 1) + ((M - a_fn b : ℕ) : ℤ) = (n : ℤ) + (M : ℤ) := by
              rw [Int.ofNat_sub haM]; push_cast; ring
            rw [hdeg_mid] at hmid
            exact C.S_sigma_mul_Q_div_u σ hu M e (Q b) hnn_ex hnn_ey (hQ_bihom b) (n : ℤ) _ hmid
        rcases hv0_mem with ⟨u, hu_eq⟩
        refine ⟨u, fun τ _ hxi_τ => ?_⟩
        rw [hu_eq]
        exact hconst _ τ (by rw [C.xiProd_vertexSimplex]; exact hb₀) hxi_τ
    choose c hc using hex_σ
    refine ⟨c, ?_⟩
    funext τ σ
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
      exact Subsingleton.elim _ _
    · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
      have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
      apply Subtype.ext
      dsimp only [dcEpsA, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [hu, hxi, or_self, ↓reduceDIte]
      exact hc σ τ hu hxi

lemma dcRowExact (n p_idx q_idx : ℕ) :
    LinearMap.range (C.dcDh n p_idx q_idx) = LinearMap.ker (C.dcDh n (p_idx + 1) q_idx) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f => f y) (C.dcDh_comp n p_idx q_idx)
  · intro hx
    have hex_σ : ∀ σ : Simplex (weightedSegreDim N M_gen k_seg) q_idx,
        ∃ yσ : (ρ : Simplex C.R_idx p_idx) → C.BiLoc n ρ σ,
          ∀ τ : Simplex C.R_idx (p_idx + 1),
            (∑ j : Fin (p_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resTau n τ j σ (yσ (face τ j))) = x τ σ := by
      intro σ
      by_cases hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P
      · refine ⟨fun _ => 0, fun τ => ?_⟩
        have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ (Or.inl hu)]; infer_instance
        exact Subsingleton.elim _ _
      · let ν₀ := σ 0
        have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
          intro hm; apply hu
          have hsp : simplexProd ℂ σ = (MvPolynomial.X ν₀ : PolyRing ℂ _) *
              ∏ l ∈ Finset.univ.erase (0 : Fin (q_idx + 1)), (MvPolynomial.X (σ l) : PolyRing ℂ _) := by
            unfold simplexProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_idx + 1)))]
          rw [hsp, map_mul]; exact C.P.mul_mem_right _ hm
        have hex_a : ∀ τ : Simplex C.R_idx (p_idx + 1), ∃ a : ℕ,
            C.xiProd τ ≠ 0 →
            (C.xiProd τ) ^ a * (x τ σ).1 ∈ C.S_sigma ((n : ℤ) + (a : ℤ) * (((p_idx + 1 : ℕ) : ℤ) + 1)) σ := by
          intro τ
          by_cases hxi_τ : C.xiProd τ = 0
          · exact ⟨0, fun h => absurd hxi_τ h⟩
          · have hmem := (x τ σ).2
            rw [C.mem_BiLoc_iff n τ σ hu hxi_τ] at hmem
            rcases hmem with ⟨a, ha⟩
            exact ⟨a, fun _ => ha⟩
        choose a_fn ha_fn using hex_a
        let M : ℕ := Finset.univ.sup a_fn + 1
        rcases bihom_bpf_partition_of_unity_frac C.hk_seg C.P C.hP C.hSat C.hProper C.K C.α C.β C.w C.hncz ν₀ huν₀ M with
          ⟨e, Q, hnn_ex, hnn_ey, hQ_bihom, hpart⟩
        let yσ : (ρ : Simplex C.R_idx p_idx) → C.BiLoc n ρ σ := fun ρ =>
          if hxi_ρ : C.xiProd ρ = 0 then 0
          else
            ∑ b : Fin (C.s + 1),
              if hb : C.eIdx.symm (ν₀, b) ∈ Set.range ρ then 0
              else
                let τ_b := insertEmb (C.eIdx.symm (ν₀, b)) ρ hb
                let pos_b := insertPos (C.eIdx.symm (ν₀, b)) ρ hb
                ((-1 : ℂ) ^ (pos_b : ℕ)) •
                  if hxi_b : C.xi (C.eIdx.symm (ν₀, b)) = 0 then 0
                  else
                    have hxi_τb : C.xiProd τ_b ≠ 0 := by
                      rw [C.xiProd_eq_mul_face τ_b pos_b, insertEmb_insertPos, face_insertEmb_insertPos]
                      exact mul_ne_zero hxi_b hxi_ρ
                    have hprod_τb : C.xiProd τ_b = C.xi (C.eIdx.symm (ν₀, b)) * C.xiProd ρ := by
                      rw [C.xiProd_eq_mul_face τ_b pos_b, insertEmb_insertPos, face_insertEmb_insertPos]
                    ⟨(fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                        (C.xi (C.eIdx.symm (ν₀, b))) ^ M * (x τ_b σ).1,
                      C.BiLoc_mul_partition_term n σ hu M e (Q b) hnn_ex hnn_ey (hQ_bihom b) b
                        (a_fn τ_b) (le_trans (Finset.le_sup (Finset.mem_univ τ_b)) (Nat.le_succ _))
                        ρ hxi_ρ (x τ_b σ).1 (by rw [← hprod_τb]; exact ha_fn τ_b hxi_τb)⟩
        refine ⟨yσ, fun τ => ?_⟩
        by_cases hxi_τ : C.xiProd τ = 0
        · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ (Or.inr hxi_τ)]; infer_instance
          exact Subsingleton.elim _ _
        · apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          have hval_j : ∀ j : Fin (p_idx + 2),
              (((-1 : ℂ) ^ (j : ℕ)) • C.resTau n τ j σ (yσ (face τ j))).1 =
              ∑ b : Fin (C.s + 1),
                (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                  (C.xi (C.eIdx.symm (ν₀, b))) ^ M *
                (((-1 : ℂ) ^ (j : ℕ)) •
                  (if hb : C.eIdx.symm (ν₀, b) ∈ Set.range (face τ j) then (0 : FracP C.P)
                   else ((-1 : ℂ) ^ (insertPos (C.eIdx.symm (ν₀, b)) (face τ j) hb : ℕ)) •
                     (x (insertEmb (C.eIdx.symm (ν₀, b)) (face τ j) hb) σ).1)) := by
            intro j
            have hxi_fj : C.xiProd (face τ j) ≠ 0 := fun hm =>
              hxi_τ (by rw [C.xiProd_eq_mul_face τ j, hm, mul_zero])
            rw [SetLike.val_smul, C.resTau_val n τ j σ hu hxi_τ]
            dsimp only [yσ]
            simp only [hxi_fj, ↓reduceDIte, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : C.eIdx.symm (ν₀, b) ∈ Set.range (face τ j)
            · simp only [hb, ↓reduceDIte, ZeroMemClass.coe_zero, smul_zero, mul_zero]
            · simp only [hb, ↓reduceDIte]
              by_cases hxi_b : C.xi (C.eIdx.symm (ν₀, b)) = 0
              · have hM0 : M ≠ 0 := by dsimp only [M]; omega
                simp only [hxi_b, ↓reduceDIte, smul_zero, ZeroMemClass.coe_zero, zero_pow hM0, mul_zero, zero_mul]
              · simp only [hxi_b, ↓reduceDIte, SetLike.val_smul, Algebra.smul_def]; ring
          rw [Finset.sum_congr rfl (fun j _ => hval_j j), Finset.sum_comm]
          have hcone_b : ∀ b : Fin (C.s + 1),
              (∑ j : Fin (p_idx + 2),
                (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                  (C.xi (C.eIdx.symm (ν₀, b))) ^ M *
                (((-1 : ℂ) ^ (j : ℕ)) •
                  (if hb : C.eIdx.symm (ν₀, b) ∈ Set.range (face τ j) then (0 : FracP C.P)
                   else ((-1 : ℂ) ^ (insertPos (C.eIdx.symm (ν₀, b)) (face τ j) hb : ℕ)) •
                     (x (insertEmb (C.eIdx.symm (ν₀, b)) (face τ j) hb) σ).1))) =
              (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                (C.xi (C.eIdx.symm (ν₀, b))) ^ M * (x τ σ).1 := by
            intro b
            rw [← Finset.mul_sum]
            by_cases hxi_b : C.xi (C.eIdx.symm (ν₀, b)) = 0
            · rw [hxi_b, zero_pow (by dsimp only [M]; omega), mul_zero, zero_mul, zero_mul]
            · congr 1
              refine ordered_cech_cone_identity (C.eIdx.symm (ν₀, b)) τ (fun ρ => (x ρ σ).1) fun hnot => ?_
              let τ' := insertEmb (C.eIdx.symm (ν₀, b)) τ hnot
              have hxi_τ' : C.xiProd τ' ≠ 0 := by
                rw [C.xiProd_eq_mul_face τ' (insertPos (C.eIdx.symm (ν₀, b)) τ hnot),
                  insertEmb_insertPos, face_insertEmb_insertPos]
                exact mul_ne_zero hxi_b hxi_τ
              have h0 := congrArg (fun f : C.dcObj n (p_idx + 2) q_idx => (f τ' σ).1) hx
              change (∑ l : Fin (p_idx + 3), ((-1 : ℂ) ^ (l : ℕ)) • C.resTau n τ' l σ (x (face τ' l) σ)).1 = 0 at h0
              rw [AddSubmonoidClass.coe_finsetSum] at h0
              refine (Finset.sum_congr rfl fun l _ => ?_).symm.trans h0
              rw [SetLike.val_smul, C.resTau_val n τ' l σ hu hxi_τ']
          rw [Finset.sum_congr rfl (fun b _ => hcone_b b), ← Finset.sum_mul]
          have hpart' : (∑ b : Fin (C.s + 1),
              (fracPMap C.P (Q b) / (fracPMap C.P (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀))) ^ e) *
                (C.xi (C.eIdx.symm (ν₀, b))) ^ M) = 1 := by
            simpa [xi] using hpart
          rw [hpart', one_mul]
    choose y hy using hex_σ
    refine ⟨fun ρ σ => y σ ρ, ?_⟩
    funext τ σ
    exact hy σ τ

lemma dcColExact0 (n p_idx : ℕ) :
    LinearMap.range (C.dcEpsB n p_idx) = LinearMap.ker (C.dcDv n p_idx 0) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨c, rfl⟩
    funext τ σ
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
      exact Subsingleton.elim _ _
    · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
      have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
      apply Subtype.ext
      change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j (C.dcEpsB n p_idx c τ (face σ j))).1 = 0
      rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two]
      have hu0 : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ 0)) ∉ C.P := by
        intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ 0, map_mul]; exact C.P.mul_mem_left _ hm
      have hu1 : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ 1)) ∉ C.P := by
        intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ 1, map_mul]; exact C.P.mul_mem_left _ hm
      rw [SetLike.val_smul, SetLike.val_smul, C.resSigma_val n τ σ 0 hu hxi, C.resSigma_val n τ σ 1 hu hxi]
      dsimp only [dcEpsB, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [hu0, hu1, hxi, or_self, ↓reduceDIte]; simp
  · intro hx
    have hex_τ : ∀ τ : Simplex C.R_idx p_idx,
        ∃ u : LocDegZero (C.N_mod.twist (n : ℤ)) τ, ∀ σ : Simplex (weightedSegreDim N M_gen k_seg) 0,
          weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P → C.xiProd τ ≠ 0 →
          C.nLocToFrac (n : ℤ) τ u = (x τ σ).1 := by
      intro τ
      by_cases hxi : C.xiProd τ = 0
      · exact ⟨0, fun _ _ hnot => absurd hxi hnot⟩
      · let ν₀ := (C.eIdx (τ 0)).1
        have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
          intro hm; apply hxi
          have hsp : C.xiProd τ = C.xi (τ 0) * ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
            unfold xiProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (p_idx + 1)))]
          rw [hsp]; dsimp only [xi, ν₀]
          rw [(fracPMap_eq_zero_iff C.P _).mpr hm, zero_mul, zero_mul]
        rcases C.BiLoc_vertex_le_range_nLocToFrac n τ hxi (x τ (vertexSimplex ν₀)).2 with ⟨u, hu_eq⟩
        refine ⟨u, fun σ hu_σ _ => ?_⟩
        rw [hu_eq]
        have hσ_eq : σ = vertexSimplex (σ 0) := by ext l; fin_cases l; rfl
        have huσ0 : weightedSegreEmb N M_gen k_seg (MvPolynomial.X (σ 0)) ∉ C.P := by
          rw [hσ_eq, simplexProd_vertexSimplex] at hu_σ; exact hu_σ
        rw [hσ_eq]
        by_cases heq_v : ν₀ = σ 0
        · rw [heq_v]
        · have hpair : ∀ (i j : Fin (weightedSegreDim N M_gen k_seg + 1)), i < j →
              weightedSegreEmb N M_gen k_seg (MvPolynomial.X i) ∉ C.P →
              weightedSegreEmb N M_gen k_seg (MvPolynomial.X j) ∉ C.P →
              (x τ (vertexSimplex i)).1 = (x τ (vertexSimplex j)).1 := by
            intro i j hij hi hj
            let σ12 : Simplex (weightedSegreDim N M_gen k_seg) 1 :=
              OrderEmbedding.ofStrictMono ![i, j] (Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; exact hij)
            have hu12 : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ12) ∉ C.P := by
              intro hm; unfold simplexProd at hm; rw [Fin.prod_univ_two, map_mul] at hm
              exact (C.hPrime.mem_or_mem hm).elim hi hj
            have h0 := congrArg (fun f : C.dcObj n p_idx 1 => (f τ σ12).1) hx
            change (∑ l : Fin 2, ((-1 : ℂ) ^ (l : ℕ)) • C.resSigma n τ σ12 l (x τ (face σ12 l))).1 = 0 at h0
            rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two, SetLike.val_smul, SetLike.val_smul,
              C.resSigma_val n τ σ12 0 hu12 hxi, C.resSigma_val n τ σ12 1 hu12 hxi] at h0
            have hf0 : face σ12 0 = vertexSimplex j := by ext l; fin_cases l; rfl
            have hf1 : face σ12 1 = vertexSimplex i := by ext l; fin_cases l; rfl
            rw [hf0, hf1] at h0
            simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
            exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)).symm
          rcases lt_or_gt_of_ne heq_v with hlt | hgt
          · exact hpair ν₀ (σ 0) hlt huν₀ huσ0
          · exact (hpair (σ 0) ν₀ hgt huσ0 huν₀).symm
    choose c hc using hex_τ
    refine ⟨c, ?_⟩
    funext τ σ
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
      exact Subsingleton.elim _ _
    · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
      have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
      apply Subtype.ext
      dsimp only [dcEpsB, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [hu, hxi, or_self, ↓reduceDIte]
      exact hc τ σ hu hxi

lemma dcColExact (n p_idx q_idx : ℕ) :
    LinearMap.range (C.dcDv n p_idx q_idx) = LinearMap.ker (C.dcDv n p_idx (q_idx + 1)) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f => f y) (C.dcDv_comp n p_idx q_idx)
  · intro hx
    let y : C.dcObj n p_idx q_idx := fun τ ρ =>
      if h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ ρ) ∈ C.P ∨ C.xiProd τ = 0 then 0
      else
        let ν₀ := (C.eIdx (τ 0)).1
        if hmem : ν₀ ∈ Set.range ρ then 0
        else
          ((-1 : ℂ) ^ (insertPos ν₀ ρ hmem : ℕ)) •
            ⟨(x τ (insertEmb ν₀ ρ hmem)).1,
              C.BiLoc_insertEmb_le n τ ρ (fun hm => h (Or.inl hm)) (fun hm => h (Or.inr hm)) hmem
                (x τ (insertEmb ν₀ ρ hmem)).2⟩
    refine ⟨y, ?_⟩
    funext τ σ
    by_cases h : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∈ C.P ∨ C.xiProd τ = 0
    · have : Subsingleton (C.BiLoc n τ σ) := by rw [C.BiLoc_eq_bot_of_mem_or_zero n τ σ h]; infer_instance
      exact Subsingleton.elim _ _
    · have hu : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ) ∉ C.P := fun hm => h (Or.inl hm)
      have hxi : C.xiProd τ ≠ 0 := fun hm => h (Or.inr hm)
      let ν₀ := (C.eIdx (τ 0)).1
      have huν₀ : weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν₀) ∉ C.P := by
        intro hm; apply hxi
        have hsp : C.xiProd τ = C.xi (τ 0) * ∏ l ∈ Finset.univ.erase (0 : Fin (p_idx + 1)), C.xi (τ l) := by
          unfold xiProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (p_idx + 1)))]
        rw [hsp]; dsimp only [xi, ν₀]
        rw [(fracPMap_eq_zero_iff C.P _).mpr hm, zero_mul, zero_mul]
      apply Subtype.ext
      change (∑ j : Fin (q_idx + 2), ((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j (y τ (face σ j))).1 = (x τ σ).1
      rw [AddSubmonoidClass.coe_finsetSum]
      have hval_j : ∀ j : Fin (q_idx + 2),
          (((-1 : ℂ) ^ (j : ℕ)) • C.resSigma n τ σ j (y τ (face σ j))).1 =
          ((-1 : ℂ) ^ (j : ℕ)) •
            (if hmem : ν₀ ∈ Set.range (face σ j) then (0 : FracP C.P)
             else ((-1 : ℂ) ^ (insertPos ν₀ (face σ j) hmem : ℕ)) • (x τ (insertEmb ν₀ (face σ j) hmem)).1) := by
        intro j
        have hu_j : weightedSegreEmb N M_gen k_seg (simplexProd ℂ (face σ j)) ∉ C.P := by
          intro hm; apply hu; rw [simplexProd_eq_X_mul_face ℂ σ j, map_mul]; exact C.P.mul_mem_left _ hm
        rw [SetLike.val_smul, C.resSigma_val n τ σ j hu hxi]
        dsimp only [y]
        simp only [hu_j, hxi, or_self, ↓reduceDIte]
        dsimp only [ν₀]
        by_cases hmem : (C.eIdx (τ 0)).1 ∈ Set.range (face σ j)
        · simp only [hmem, ↓reduceDIte, ZeroMemClass.coe_zero]
        · simp only [hmem, ↓reduceDIte, SetLike.val_smul]
      rw [Finset.sum_congr rfl (fun j _ => hval_j j)]
      refine ordered_cech_cone_identity ν₀ σ (fun ρ => (x τ ρ).1) fun hnot => ?_
      let σ' := insertEmb ν₀ σ hnot
      have huσ' : weightedSegreEmb N M_gen k_seg (simplexProd ℂ σ') ∉ C.P := by
        intro hm
        rw [simplexProd_eq_X_mul_face ℂ σ' (insertPos ν₀ σ hnot), insertEmb_insertPos,
          face_insertEmb_insertPos, map_mul] at hm
        exact (C.hPrime.mem_or_mem hm).elim huν₀ hu
      have h0 := congrArg (fun f : C.dcObj n p_idx (q_idx + 2) => (f τ σ').1) hx
      change (∑ l : Fin (q_idx + 3), ((-1 : ℂ) ^ (l : ℕ)) • C.resSigma n τ σ' l (x τ (face σ' l))).1 = 0 at h0
      rw [AddSubmonoidClass.coe_finsetSum] at h0
      refine (Finset.sum_congr rfl fun l _ => ?_).symm.trans h0
      rw [SetLike.val_smul, C.resSigma_val n τ σ' l huσ' hxi]

/-- **The Bivariate–Projective Double Complex (`doubleComplexOfBpfSubSegre`):**
Compares `CechCochain (bihomSliceModule P hP k_seg (p + n K α) (q + n K β))` (columns `A`)
with `CechCochain (C.N_mod.twist n)` (rows `B`) via `E p q = (τ, σ) ↦ BiLoc n τ σ`! -/
noncomputable def doubleComplexOfBpfSubSegre (n : ℕ) : AugmentedDoubleComplex ℂ where
  E := C.dcObj n
  dh := C.dcDh n
  dv := C.dcDv n
  dh_comp := C.dcDh_comp n
  dv_comp := C.dcDv_comp n
  comm := C.dcComm n
  A := CechCochain (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
    (C.q + (n : ℤ) * (C.K : ℤ) * C.β))
  dA := cechDiff _
  dA_comp := cechDiff_comp_cechDiff _
  εA := C.dcEpsA n
  εA_inj := C.dcEpsA_inj n
  εA_comm := C.dcEpsA_comm n
  row_exact_0 := C.dcRowExact0 n
  row_exact := C.dcRowExact n
  B := CechCochain (C.N_mod.twist (n : ℤ))
  dB := cechDiff (C.N_mod.twist (n : ℤ))
  dB_comp := cechDiff_comp_cechDiff (C.N_mod.twist (n : ℤ))
  εB := C.dcEpsB n
  εB_inj := C.dcEpsB_inj n
  εB_comm := C.dcEpsB_comm n
  col_exact_0 := C.dcColExact0 n
  col_exact := C.dcColExact n

/-- **Cohomology Comparison (`cechH_equiv_N_mod`):**
For every `n : ℕ` and every `r : ℕ`,
`CechH r (bihomSliceModule P hP k_seg (p + n K α) (q + n K β)) ≃ₗ[ℂ] CechH r (C.N_mod.twist n)`! -/
noncomputable def cechH_equiv_N_mod (n r : ℕ) :
    CechH r (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
      (C.q + (n : ℤ) * (C.K : ℤ) * C.β)) ≃ₗ[ℂ]
      CechH r (C.N_mod.twist (n : ℤ)) :=
  let D := C.doubleComplexOfBpfSubSegre n
  match r with
  | 0 =>
    let eA : CechH 0 (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
        (C.q + (n : ℤ) * (C.K : ℤ) * C.β)) ≃ₗ[ℂ] natCohom D.A D.dA 0 :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eB : natCohom D.B D.dB 0 ≃ₗ[ℂ] CechH 0 (C.N_mod.twist (n : ℤ)) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (eA.trans (doubleComplex_cohom_equiv D 0)).trans eB
  | r' + 1 =>
    let eA : CechH (r' + 1) (bihomSliceModule C.P C.hP k_seg (C.p + (n : ℤ) * (C.K : ℤ) * C.α)
        (C.q + (n : ℤ) * (C.K : ℤ) * C.β)) ≃ₗ[ℂ] natCohom D.A D.dA (r' + 1) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eB : natCohom D.B D.dB (r' + 1) ≃ₗ[ℂ] CechH (r' + 1) (C.N_mod.twist (n : ℤ)) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (eA.trans (doubleComplex_cohom_equiv D (r' + 1))).trans eB

end BpfSegreCtx

/-- **Serre Vanishing from Basepoint-Free `K L - H` (Obstruction 2 Fix — Main Theorem of Section 4):**
For any prime saturated bihomogeneous ideal `P` (`comap P ≠ ⊤`), if `(K α - k_seg, K β - 1)` is
basepoint-free on `BihomPoint P` (with `1 ≤ K`), then for ANY fixed shift `(p, q) : ℤ × ℤ`,
there exists `n₀ : ℕ` such that for all `n ≥ n₀` and all `r ≥ 1`,
`Subsingleton (CechH r (bihomSliceModule P hP k_seg (p + n * α) (q + n * β)))`! -/
theorem bihom_serre_vanishing_of_bpf_sub_segre {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P) [P.IsPrime]
    (hSat : bihomSatIdeal k_seg P = P)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤)
    (K : ℕ) (hK : 1 ≤ K) (α β : ℤ)
    (hbpf_sub : ∀ xy : BihomPoint P,
      ∃ c : CechH 0 (bihomSliceModule P hP k_seg ((K : ℤ) * α - (k_seg : ℤ)) ((K : ℤ) * β - 1)),
        bihomCechH0Eval P hP k_seg _ _ c xy ≠ 0)
    (p q : ℤ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r ≥ 1,
      Subsingleton (CechH r (bihomSliceModule P hP k_seg (p + (n : ℤ) * α) (q + (n : ℤ) * β))) := by
  have hne : Nonempty (BihomPoint P) := nonempty_bihomPoint_of_sat_ne_top hk_seg P hSat hProper
  rcases bihom_bpf_finite_basis_general hk_seg P hP hne _ _ hbpf_sub with ⟨s, w, hncz⟩
  -- For each residue `j : Fin K`, build `C_j : BpfSegreCtx` with shift `(p + j * α, q + j * β)`
  -- and apply `serre_vanishing` to `C_j.N_mod`!
  have hres : ∀ j : Fin K, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ r ≥ 1,
      Subsingleton (CechH r (bihomSliceModule P hP k_seg
        ((p + (j : ℤ) * α) + (m : ℤ) * (K : ℤ) * α)
        ((q + (j : ℤ) * β) + (m : ℤ) * (K : ℤ) * β))) := by
    intro j
    let Cj : BpfSegreCtx N M_gen k_seg :=
      { hk_seg := hk_seg, P := P, hP := hP, hPrime := inferInstance, hSat := hSat, hProper := hProper,
        K := K, hK := hK, α := α, β := β, s := s, w := w, hncz := hncz,
        p := p + (j : ℤ) * α, q := q + (j : ℤ) * β }
    have : Module.Finite (PolyRing ℂ Cj.R_idx) Cj.N_mod.carrier := Cj.N_mod_finite
    rcases serre_vanishing Cj.N_mod with ⟨m₀, hm₀⟩
    refine ⟨m₀.toNat, fun m hm r hr => ?_⟩
    have hsub : Subsingleton (CechH r (Cj.N_mod.twist (m : ℤ))) := hm₀ (m : ℤ) (by omega) r hr
    exact (Cj.cechH_equiv_N_mod m r).toEquiv.subsingleton
  choose m_fn hm_fn using hres
  let M₀ : ℕ := Finset.univ.sup m_fn
  refine ⟨K * M₀, fun n hn r hr => ?_⟩
  let q_div : ℕ := n / K
  let j_rem : Fin K := ⟨n % K, Nat.mod_lt n (by omega)⟩
  have hq_ge : M₀ ≤ q_div := by
    have := Nat.div_le_div_right (c := K) hn
    rwa [Nat.mul_div_cancel_left M₀ (by omega)] at this
  have hsub := hm_fn j_rem q_div (le_trans (Finset.le_sup (Finset.mem_univ j_rem)) hq_ge) r hr
  have hn_eq : (n : ℤ) = (j_rem : ℤ) + (q_div : ℤ) * (K : ℤ) := by
    have h1 : n % K + K * (n / K) = n := Nat.mod_add_div n K
    have hZ : ((n % K : ℕ) : ℤ) + (K : ℤ) * ((n / K : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h1
    dsimp only [j_rem, q_div]; linarith
  have hpx : (p + (j_rem : ℤ) * α) + (q_div : ℤ) * (K : ℤ) * α = p + (n : ℤ) * α := by
    rw [hn_eq]; ring
  have hqy : (q + (j_rem : ℤ) * β) + (q_div : ℤ) * (K : ℤ) * β = q + (n : ℤ) * β := by
    rw [hn_eq]; ring
  rwa [hpx, hqy] at hsub

end BpfSubSegreSerreVanishing

end EllipticLog.BivariateAmplenessClosure
