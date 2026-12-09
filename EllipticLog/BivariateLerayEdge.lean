import EllipticLog.BivariateBlowupEuler
import EllipticLog.LerayEdgeInjection
import EllipticLog.RatliffRushAndBlowupIdeal
import EllipticLog.JetParameterBridge
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.RelativeBlowupVanishing
import EllipticLog.CurveBaseBlowup

/-!
# Bivariate Leray Edge Injection at Exact Twist `n` and Zero-Circularity Transfer

This module establishes the exact-twist bivariate Leray edge injection and zero-circularity
transfer from bivariate Čech `H¹` vanishing on the saturated Rees blow-up to jet surjectivity at
exact scale `n * R` (with NO `k_seg + k₀_gen` multiplication, NO `hrr`, and NO `hJpow`):

1. **Bihomogeneous Quotient Evaluation & Exact Bidegree Cancellation (`bivBlowupEval`,
   `liftToBivBlowup`, `exists_poly_of_bivBlowup_piece`):**
   - On `bivBlowupModule gens hgens k_seg n := bihomSliceModule (reesBlowupIdeal gens) _ k_seg (n * (1 - k₀)) n`,
     a degree-`d` homogeneous element has bidegree `(n * (1 - k₀) + d * k_seg, n + d)`.
   - Under `reesEvalHom gens`, its `X`-degree is
     `(n * (1 - k₀) + d * k_seg) + (n + d) * k₀ = d * (k_seg + k₀) + n`,
     and its `t`-degree is `d + n`, matching `J ^ (d + n)` at exact twist `n`!

2. **Bivariate Leray Edge Map & Injection (`bivLerayEdge1`, `bivariate_leray_edge1_injective`):**
   - Constructs the weighted Segre affine-chart pullback `bivPullLoc` and 2-step Čech refinement
     cochain morphism `(bivLerayPull0, bivLerayPull1, bivLerayPull2)`, inducing the `ℂ`-linear map
     ```lean
     bivLerayEdge1 :
       CechH 1 (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) →ₗ[ℂ]
         CechH 1 (bihomSliceModule (reesBlowupIdeal gens) _ k_seg ((n : ℤ) * (1 - (k₀ : ℤ))) (n : ℤ))
     ```
   - Proves `bivariate_leray_edge1_injective` via UFD integral-closure descent
     (`LerayEdgeInjection.exists_poly_div_of_compat_pow`) whenever `J ^ n` is Ratliff–Rush closed.

3. **Saturation Invariance of Čech Cohomology (`bihomSliceModule_sat_cechH_equiv`):**
   - Proves that replacing any bihomogeneous ideal `I_bihom` by `bihomSatIdeal k_seg I_bihom`
     induces a `ℂ`-linear isomorphism on `CechH i` for every `i : ℕ`.

4. **Zero-Circularity Transfer Theorem (`jet_surjectivity_of_bivariate_H1_zero`,
   `canonical_jet_surjectivity_of_bivariate_H1_zero`):**
   - Composes `bivariate_leray_edge1_injective`, `bihomSliceModule_sat_cechH_equiv`,
     `RatliffRushAndBlowupIdeal.exists_ratliff_rush_threshold`,
     `LerayEdgeInjection.blowup_cech_H1_subsingleton_twist`,
     `CurveBaseBlowup.cechH1_subsingleton_of_idealTrunc_pow`, and
     `LerayEdgeInjection.concrete_jet_surjectivity_of_H1_J1_pow_zero_twist` to transfer eventual
     vanishing of `CechH 1 (bihomSliceModule (bihomSatIdeal k_seg (reesBlowupIdeal gens)) _ k_seg (n * (1 - k₀_gen)) n)`
     directly to eventual surjectivity of `ev_formal n` at exact scale `n * R`.
-/

noncomputable section

open scoped BigOperators Classical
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
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.BivariateBlowupEuler
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.LerayEdgeInjection
open EllipticLog.JetParameterBridge
open EllipticLog.CurveBaseBlowup

namespace EllipticLog.BivariateLerayEdge

/-! ### Section 1: Bihomogeneous Quotient Evaluation & Exact-Twist Lifting -/

section BivBlowupEval

/-- Lift of `reesEvalHom gens` to the quotient `BihomRing N M_gen ⧸ reesBlowupIdeal gens`. -/
def bivBlowupEval {N M_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ N) :
    (BihomRing N M_gen ⧸ reesBlowupIdeal gens) →ₐ[ℂ] Polynomial (PolyRing ℂ N) :=
  Ideal.Quotient.liftₐ (reesBlowupIdeal gens) (reesEvalHom gens) (fun _ hF => hF)

lemma bivBlowupEval_mk {N M_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (F : BihomRing N M_gen) :
    bivBlowupEval gens (Ideal.Quotient.mk (reesBlowupIdeal gens) F) = reesEvalHom gens F :=
  rfl

lemma bivBlowupEval_injective {N M_gen : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ N) :
    Function.Injective (bivBlowupEval gens) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  induction u using Submodule.Quotient.induction_on with
  | H F =>
    change Ideal.Quotient.mk (reesBlowupIdeal gens) F = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hu

/-- Shorthand for the exact-twist bivariate slice module
`bihomSliceModule (reesBlowupIdeal gens) _ k_seg (n * (1 - k₀)) n`. -/
abbrev bivBlowupModule {N M_gen k₀ : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (k_seg n : ℕ) :
    GradedSModule ℂ (weightedSegreDim N M_gen k_seg) :=
  bihomSliceModule (reesBlowupIdeal gens) (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
    k_seg ((n : ℤ) * (1 - (k₀ : ℤ))) (n : ℤ)

lemma bivBlowupEval_smul {N M_gen k₀ k_seg n : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (P : PolyRing ℂ (weightedSegreDim N M_gen k_seg))
    (u : (bivBlowupModule gens hgens k_seg n).carrier) :
    bivBlowupEval gens (P • u).1 =
      blowupProjEvalHom gens k_seg P * bivBlowupEval gens u.1 := by
  change bivBlowupEval gens
      (Ideal.Quotient.mk (reesBlowupIdeal gens) (weightedSegreEmb N M_gen k_seg P) * u.1) = _
  rw [map_mul, bivBlowupEval_mk]
  rfl

lemma bivBlowupEval_add {N M_gen k₀ k_seg n : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (u v : (bivBlowupModule gens hgens k_seg n).carrier) :
    bivBlowupEval gens (u + v).1 = bivBlowupEval gens u.1 + bivBlowupEval gens v.1 :=
  map_add (bivBlowupEval gens) u.1 v.1

private lemma bideg_cancel_nat {n k₀ k_seg d : ℕ}
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)) :
    ((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat + (d + n) * k₀ =
      d * (k_seg + k₀) + n := by
  have h1 : (((((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat : ℕ) : ℤ)) =
      (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ) :=
    Int.toNat_of_nonneg hnn
  have h2 : ((((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat + (d + n) * k₀ : ℕ) : ℤ) =
      ((d * (k_seg + k₀) + n : ℕ) : ℤ) := by
    push_cast
    rw [h1]
    ring
  exact_mod_cast h2

/-- Lift a homogeneous polynomial `a ∈ J ^ (d + n)` of degree `d * (k_seg + k₀) + n`
(with `0 ≤ n * (1 - k₀) + d * k_seg`) into `(bivBlowupModule gens hgens k_seg n).carrier`. -/
def liftToBivBlowup {N M_gen k₀ k_seg : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hspan : Ideal.span (Set.range gens) = J)
    (n d : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ))
    (a : PolyRing ℂ N) (ha_mem : a ∈ J ^ (d + n))
    (ha_hom : a.IsHomogeneous (d * (k_seg + k₀) + n)) :
    (bivBlowupModule gens hgens k_seg n).carrier :=
  let d₁ : ℕ := ((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat
  let ha_hom' : a.IsHomogeneous (d₁ + (d + n) * k₀) := by
    rwa [bideg_cancel_nat hnn]
  let hex := exists_bihomogeneous_reesEvalHom gens hgens hspan ha_mem ha_hom'
  ⟨Ideal.Quotient.mk (reesBlowupIdeal gens) hex.choose, fun e₁ e₂ hne => by
    rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hex.choose_spec.1] at hne
    split_ifs at hne with heq
    · refine ⟨(d : ℤ), ?_, ?_⟩
      · have h1 : (d₁ : ℤ) = (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ) :=
          Int.toNat_of_nonneg hnn
        rw [heq.1, h1]
      · rw [heq.2]; push_cast; ring
    · exact absurd (map_zero _) hne⟩

lemma liftToBivBlowup_mem_piece {N M_gen k₀ k_seg : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hspan : Ideal.span (Set.range gens) = J)
    (n d : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ))
    (a : PolyRing ℂ N) (ha_mem : a ∈ J ^ (d + n))
    (ha_hom : a.IsHomogeneous (d * (k_seg + k₀) + n)) :
    liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n d hnn a ha_mem ha_hom ∈
      (bivBlowupModule gens hgens k_seg n).piece (d : ℤ) := by
  let d₁ : ℕ := ((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat
  have hd₁ : (d₁ : ℤ) = (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ) :=
    Int.toNat_of_nonneg hnn
  have hd₂ : ((d + n : ℕ) : ℤ) = (n : ℤ) + (d : ℤ) := by push_cast; ring
  change (liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n d hnn a ha_mem ha_hom).1 ∈
    bihomQuotPiece (reesBlowupIdeal gens) (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
      ((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)) ((n : ℤ) + (d : ℤ))
  rw [← hd₁, ← hd₂]
  exact mk_mem_bihomQuotPiece
    (exists_bihomogeneous_reesEvalHom gens hgens hspan ha_mem
      (by rwa [bideg_cancel_nat hnn] : a.IsHomogeneous (d₁ + (d + n) * k₀))).choose_spec.1

lemma bivBlowupEval_liftToBivBlowup {N M_gen k₀ k_seg : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hspan : Ideal.span (Set.range gens) = J)
    (n d : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ))
    (a : PolyRing ℂ N) (ha_mem : a ∈ J ^ (d + n))
    (ha_hom : a.IsHomogeneous (d * (k_seg + k₀) + n)) :
    bivBlowupEval gens
      (liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n d hnn a ha_mem ha_hom).1 =
      Polynomial.C a * Polynomial.X ^ (d + n) :=
  (exists_bihomogeneous_reesEvalHom gens hgens hspan ha_mem
    (by rwa [bideg_cancel_nat hnn])).choose_spec.2

/-- Extract the underlying homogeneous polynomial `a ∈ J ^ (d + n)` of degree
`d * (k_seg + k₀) + n` from any `u ∈ (bivBlowupModule gens hgens k_seg n).piece d`
whenever `0 ≤ n * (1 - k₀) + d * k_seg`. -/
lemma exists_poly_of_bivBlowup_piece {N M_gen k₀ k_seg : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hspan : Ideal.span (Set.range gens) = J)
    (n d : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ))
    (u : (bivBlowupModule gens hgens k_seg n).carrier)
    (hu : u ∈ (bivBlowupModule gens hgens k_seg n).piece (d : ℤ)) :
    ∃ a : PolyRing ℂ N, a ∈ J ^ (d + n) ∧ a.IsHomogeneous (d * (k_seg + k₀) + n) ∧
      bivBlowupEval gens u.1 = Polynomial.C a * Polynomial.X ^ (d + n) := by
  let d₁ : ℕ := ((n : ℤ) * (1 - (k₀ : ℤ)) + (d : ℤ) * (k_seg : ℤ)).toNat
  have hnn2 : 0 ≤ (n : ℤ) + (d : ℤ) := by omega
  have hproj : bihomQuotProj (reesBlowupIdeal gens) (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
      d₁ ((n : ℤ) + (d : ℤ)).toNat u.1 = u.1 := hu.1 ⟨hnn, hnn2⟩
  have htoNat2 : ((n : ℤ) + (d : ℤ)).toNat = d + n := by omega
  rw [htoNat2] at hproj
  rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
  have hu_eq : u.1 = Ideal.Quotient.mk (reesBlowupIdeal gens) (bihomComponent d₁ (d + n) G) := by
    rw [← hproj, ← hG, bihomQuotProj_mk]
  rcases reesEvalHom_isBihomogeneous gens hgens hspan (bihomComponent_isBihomogeneous d₁ (d + n) G) with
    ⟨a, ha_mem, ha_hom, ha_eval⟩
  refine ⟨a, ha_mem, ?_, ?_⟩
  · rwa [bideg_cancel_nat hnn] at ha_hom
  · rw [hu_eq, bivBlowupEval_mk, ha_eval]

/-- Helper: `LocalizedModule.mk` equality for `bivBlowupModule` via `bivBlowupEval`. -/
lemma bivLocMk_eq {N M_gen k₀ k_seg q : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (n : ℕ) (τ : Simplex (weightedSegreDim N M_gen k_seg) q)
    {a₁ a₂ : ℕ}
    (u₁ u₂ : (bivBlowupModule gens hgens k_seg n).carrier)
    (ht : ∃ t : ℕ,
      bivBlowupEval gens ((simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a₂) • u₁)).1 =
      bivBlowupEval gens ((simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a₁) • u₂)).1) :
    (LocalizedModule.mk u₁ (simplexPow ℂ τ a₁) :
      LocalizedModule (Submonoid.powers (simplexProd ℂ τ))
        (bivBlowupModule gens hgens k_seg n).carrier) =
    LocalizedModule.mk u₂ (simplexPow ℂ τ a₂) := by
  rcases ht with ⟨t, ht⟩
  let M_biv := bivBlowupModule gens hgens k_seg n
  refine (@LocalizedModule.mk_eq (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) _
    (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier
    M_biv.addCommGroup.toAddCommMonoid M_biv.moduleS u₁ u₂
    (simplexPow ℂ τ a₁) (simplexPow ℂ τ a₂)).mpr ?_
  refine ⟨simplexPow ℂ τ t, ?_⟩
  exact Subtype.ext (bivBlowupEval_injective gens ht)

private lemma C_mul_X_pow_mul' {R : Type*} [CommRing R] (a b : R) (k l : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k) * (Polynomial.C b * Polynomial.X ^ l) =
      Polynomial.C (a * b) * Polynomial.X ^ (k + l) := by
  rw [map_mul, pow_add]; ring

private lemma C_mul_X_pow_pow' {R : Type*} [CommRing R] (a : R) (k m : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k) ^ m = Polynomial.C (a ^ m) * Polynomial.X ^ (k * m) := by
  rw [mul_pow, ← map_pow, ← pow_mul]

private lemma reesAlgebraPieceEquiv_smul' {N : ℕ} (J : Ideal (PolyRing ℂ N)) (n : ℕ)
    (p : PolyRing ℂ N) (m : reesAlgebraPiece J n) :
    (reesAlgebraPieceEquiv J n (p • m)).1 = p * (reesAlgebraPieceEquiv J n m).1 :=
  rfl

end BivBlowupEval

/-! ### Section 2: Affine-Chart Pullback `bivPullLoc` at Exact Twist `n` -/

section BivAffineChartPullback

private lemma hnn_of_ge_mul {n k₀ k_seg q a : ℕ} (hk_seg : 1 ≤ k_seg) (ha : n * k₀ ≤ a) :
    0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
  have h1 : n * k₀ ≤ a * (q + 1) * k_seg := by
    calc n * k₀ ≤ a := ha
      _ = a * 1 * 1 := by ring
      _ ≤ a * (q + 1) * k_seg :=
        Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.succ_pos q)) hk_seg
  have h2 : ((n * k₀ : ℕ) : ℤ) ≤ ((a * (q + 1) * k_seg : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2 ⊢
  linarith [Int.natCast_nonneg n]

/-- Shift any representative of `x : LocDegZero M_base σ` by `b = n * k₀` so that the bidegree
x-coordinate `n * (1 - k₀) + a' * (q + 1) * k_seg` is guaranteed nonnegative. -/
private lemma biv_shift_rep {N k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (n : ℕ) (σ : Simplex N q)
    (x : LocDegZero (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) σ) :
    ∃ (a : ℕ) (m : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier),
      0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) ∧
      m ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a : ℤ) * (q + 1)) ∧
      x.val = LocalizedModule.mk m (simplexPow ℂ σ a) := by
  let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
  rcases x.prop with ⟨a, m, hm, hx⟩
  let b : ℕ := n * k₀
  refine ⟨a + b, (simplexProd ℂ σ ^ b) • m,
    hnn_of_ge_mul hk_seg (Nat.le_add_left b a), ?_, ?_⟩
  · have hhom : (simplexProd ℂ σ ^ b).IsHomogeneous (b * (q + 1)) := by
      simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ σ).pow b
    have hsm := M_base.smul_homogeneous hhom ((a : ℤ) * (q + 1)) hm
    have hdeg : (a : ℤ) * (q + 1) + ((b * (q + 1) : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) * (q + 1) := by
      push_cast; ring
    rwa [hdeg] at hsm
  · rw [hx, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
    rw [pow_add, mul_smul]

private lemma bivPullLoc_mem {N M_gen k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (a : ℕ)
    (m : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier) :
    (reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a ∈ J ^ (a * (q + 1) + n) := by
  have hfac_mem : simplexFactor hk_seg gens τ ∈ J ^ (q + 1) :=
    simplexFactor_mem hk_seg gens hspan τ
  have hpow : (simplexFactor hk_seg gens τ) ^ a ∈ J ^ (a * (q + 1)) := by
    have h1 : (simplexFactor hk_seg gens τ) ^ a ∈ (J ^ (q + 1)) ^ a :=
      Ideal.pow_mem_pow hfac_mem a
    rwa [← pow_mul, Nat.mul_comm (q + 1) a] at h1
  rw [Nat.add_comm (a * (q + 1)) n, pow_add]
  exact Ideal.mul_mem_mul (reesAlgebraPieceEquiv J n m).2 hpow

private lemma bivPullLoc_hom {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (a : ℕ)
    (m : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier)
    (hm : m ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a : ℤ) * (q + 1))) :
    ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a).IsHomogeneous
      ((a * (q + 1)) * (k_seg + k₀) + n) := by
  have hmp_hom : (reesAlgebraPieceEquiv J n m).1.IsHomogeneous (a * (q + 1) + n) := by
    have h1 : (reesAlgebraPieceEquiv J n m).1 ∈ (GradedSModule.polyModule ℂ N).piece
        ((a : ℤ) * (q + 1) + (n : ℤ)) := hm
    have hcast : (a : ℤ) * (q + 1) + (n : ℤ) = ((a * (q + 1) + n : ℕ) : ℤ) := by push_cast; ring
    rw [hcast] at h1
    change (reesAlgebraPieceEquiv J n m).1 ∈ if (0 : ℤ) ≤ ((a * (q + 1) + n : ℕ) : ℤ)
      then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
        ((a * (q + 1) + n : ℕ) : ℤ).toNat
      else ⊥ at h1
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h1
    exact h1
  have hfac_hom := simplexFactor_isHomogeneous hk_seg gens hgens τ
  have hpow_hom : ((simplexFactor hk_seg gens τ) ^ a).IsHomogeneous
      (a * ((q + 1) * (k_seg - 1 + k₀))) := by
    simpa [Nat.mul_comm] using hfac_hom.pow a
  have hmul := hmp_hom.mul hpow_hom
  have hdeg : a * (q + 1) + n + a * ((q + 1) * (k_seg - 1 + k₀)) =
      (a * (q + 1)) * (k_seg + k₀) + n := by zify [hk_seg]; ring
  rwa [hdeg] at hmul

private def bivPullLocMk {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q)
    (a : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (m : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier)
    (hm : m ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a : ℤ) * (q + 1))) :
    LocDegZero (bivBlowupModule gens hgens k_seg n) τ :=
  let u : (bivBlowupModule gens hgens k_seg n).carrier :=
    liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
      ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a)
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ a m)
      (bivPullLoc_hom hk_seg gens hgens J hJ n τ a m hm)
  have hu_mem : u ∈ (bivBlowupModule gens hgens k_seg n).piece ((a : ℤ) * (q + 1)) := by
    have heq : ((a * (q + 1) : ℕ) : ℤ) = (a : ℤ) * (q + 1) := by push_cast; ring
    rw [← heq]
    exact liftToBivBlowup_mem_piece (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn _ _ _
  LocDegZero.mkFrac (M := bivBlowupModule gens hgens k_seg n) a u hu_mem

private lemma bivPullLocMk_wd {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (σ : Simplex N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (a₁ a₂ : ℕ)
    (hnn₁ : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a₁ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (hnn₂ : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a₂ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (m₁ m₂ : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier)
    (hm₁ : m₁ ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a₁ : ℤ) * (q + 1)))
    (hm₂ : m₂ ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a₂ : ℤ) * (q + 1)))
    (heq : (LocalizedModule.mk m₁ (simplexPow ℂ σ a₁) :
      LocalizedModule (Submonoid.powers (simplexProd ℂ σ))
        (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier) =
      LocalizedModule.mk m₂ (simplexPow ℂ σ a₂)) :
    bivPullLocMk hk_seg gens hgens J hJ hspan n τ a₁ hnn₁ m₁ hm₁ =
      bivPullLocMk hk_seg gens hgens J hJ hspan n τ a₂ hnn₂ m₂ hm₂ := by
  have hsimp_eval := blowupProjEvalHom_simplexProd hk_seg gens τ σ hrange
  rw [LocalizedModule.mk_eq] at heq
  rcases heq with ⟨⟨_, t, rfl⟩, ht⟩
  ext
  dsimp only [bivPullLocMk, LocDegZero.mkFrac]
  apply bivLocMk_eq gens hgens n τ
  refine ⟨t, ?_⟩
  simp only [bivBlowupEval_smul, map_pow, hsimp_eval, bivBlowupEval_liftToBivBlowup]
  have ht_poly : (simplexProd ℂ σ) ^ t * ((simplexProd ℂ σ) ^ a₂ * (reesAlgebraPieceEquiv J n m₁).1) =
      (simplexProd ℂ σ) ^ t * ((simplexProd ℂ σ) ^ a₁ * (reesAlgebraPieceEquiv J n m₂).1) := by
    let m₁' : reesAlgebraPiece J n := m₁
    let m₂' : reesAlgebraPiece J n := m₂
    have h1 : (reesAlgebraPieceEquiv J n ((simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a₂) • m₁'))).1 =
        (reesAlgebraPieceEquiv J n ((simplexProd ℂ σ ^ t) • ((simplexProd ℂ σ ^ a₁) • m₂'))).1 :=
      congrArg (fun x : reesAlgebraPiece J n => (reesAlgebraPieceEquiv J n x).1) ht
    rw [reesAlgebraPieceEquiv_smul', reesAlgebraPieceEquiv_smul',
        reesAlgebraPieceEquiv_smul', reesAlgebraPieceEquiv_smul'] at h1
    exact h1
  have hmul_fac := congrArg (fun p : PolyRing ℂ N => p * (simplexFactor hk_seg gens τ) ^ (t + a₁ + a₂)) ht_poly
  have hC_eq :
      (simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
        ((simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ a₂ *
          ((reesAlgebraPieceEquiv J n m₁).1 * (simplexFactor hk_seg gens τ) ^ a₁)) =
      (simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
        ((simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ a₁ *
          ((reesAlgebraPieceEquiv J n m₂).1 * (simplexFactor hk_seg gens τ) ^ a₂)) := by
    simp only [mul_pow]
    calc (simplexProd ℂ σ ^ t * simplexFactor hk_seg gens τ ^ t) *
          ((simplexProd ℂ σ ^ a₂ * simplexFactor hk_seg gens τ ^ a₂) *
            ((reesAlgebraPieceEquiv J n m₁).1 * simplexFactor hk_seg gens τ ^ a₁))
        = (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a₂ * (reesAlgebraPieceEquiv J n m₁).1)) *
            simplexFactor hk_seg gens τ ^ (t + a₁ + a₂) := by
          simp only [pow_add]; ring
      _ = (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a₁ * (reesAlgebraPieceEquiv J n m₂).1)) *
            simplexFactor hk_seg gens τ ^ (t + a₁ + a₂) := hmul_fac
      _ = (simplexProd ℂ σ ^ t * simplexFactor hk_seg gens τ ^ t) *
          ((simplexProd ℂ σ ^ a₁ * simplexFactor hk_seg gens τ ^ a₁) *
            ((reesAlgebraPieceEquiv J n m₂).1 * simplexFactor hk_seg gens τ ^ a₂)) := by
          simp only [pow_add]; ring
  have hX_exp : (q + 1) * t + ((q + 1) * a₂ + (a₁ * (q + 1) + n)) =
      (q + 1) * t + ((q + 1) * a₁ + (a₂ * (q + 1) + n)) := by ring
  rw [C_mul_X_pow_pow', C_mul_X_pow_pow', C_mul_X_pow_pow',
      C_mul_X_pow_mul', C_mul_X_pow_mul', C_mul_X_pow_mul', C_mul_X_pow_mul', hC_eq, hX_exp]

set_option maxHeartbeats 600000 in
/-- Exact-twist affine-chart pullback `LocDegZero M_base σ →ₗ[ℂ] LocDegZero M_biv τ` whenever
`Set.range (projVertex ∘ τ) = Set.range σ`. -/
def bivPullLoc {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (σ : Simplex N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ) :
    LocDegZero (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) σ →ₗ[ℂ]
      LocDegZero (bivBlowupModule gens hgens k_seg n) τ where
  toFun x :=
    let h := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x
    bivPullLocMk hk_seg gens hgens J hJ hspan n τ h.choose h.choose_spec.choose_spec.1
      h.choose_spec.choose h.choose_spec.choose_spec.2.1
  map_add' x₁ x₂ := by
    let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
    let M_biv := bivBlowupModule gens hgens k_seg n
    have hsimp_eval := blowupProjEvalHom_simplexProd hk_seg gens τ σ hrange
    rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x₁ with ⟨a₁, m₁, hnn₁, hm₁, hx₁⟩
    rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x₂ with ⟨a₂, m₂, hnn₂, hm₂, hx₂⟩
    have hnn₁₂ : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (((a₁ + a₂) * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
      have h1 : (((a₁ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ)) ≤
          (((a₁ + a₂) * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast Nat.mul_le_mul_right (q + 1) (Nat.le_add_right a₁ a₂)
      linarith
    have hm₁₂ : (simplexProd ℂ σ ^ a₂) • m₁ + (simplexProd ℂ σ ^ a₁) • m₂ ∈
        M_base.piece (((a₁ + a₂ : ℕ) : ℤ) * (q + 1)) := by
      have h1 : (simplexProd ℂ σ ^ a₂) • m₁ ∈ M_base.piece (((a₁ + a₂ : ℕ) : ℤ) * (q + 1)) := by
        have hhom : (simplexProd ℂ σ ^ a₂).IsHomogeneous (a₂ * (q + 1)) := by
          simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ σ).pow a₂
        have hsm := M_base.smul_homogeneous hhom ((a₁ : ℤ) * (q + 1)) hm₁
        have hdeg : (a₁ : ℤ) * (q + 1) + ((a₂ * (q + 1) : ℕ) : ℤ) = ((a₁ + a₂ : ℕ) : ℤ) * (q + 1) := by
          push_cast; ring
        rwa [hdeg] at hsm
      have h2 : (simplexProd ℂ σ ^ a₁) • m₂ ∈ M_base.piece (((a₁ + a₂ : ℕ) : ℤ) * (q + 1)) := by
        have hhom : (simplexProd ℂ σ ^ a₁).IsHomogeneous (a₁ * (q + 1)) := by
          simpa [Nat.mul_comm] using (simplexProd_isHomogeneous ℂ σ).pow a₁
        have hsm := M_base.smul_homogeneous hhom ((a₂ : ℤ) * (q + 1)) hm₂
        have hdeg : (a₂ : ℤ) * (q + 1) + ((a₁ * (q + 1) : ℕ) : ℤ) = ((a₁ + a₂ : ℕ) : ℤ) * (q + 1) := by
          push_cast; ring
        rwa [hdeg] at hsm
      exact (M_base.piece _).add_mem h1 h2
    have hx₁₂ : (x₁ + x₂).val = LocalizedModule.mk
        ((simplexProd ℂ σ ^ a₂) • m₁ + (simplexProd ℂ σ ^ a₁) • m₂) (simplexPow ℂ σ (a₁ + a₂)) := by
      change x₁.val + x₂.val = _
      rw [hx₁, hx₂, LocalizedModule.mk_add_mk]
      congr 1; ext; simp [pow_add]
    let h12 := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ (x₁ + x₂)
    let h1 := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x₁
    let h2 := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x₂
    rw [bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ (a₁ + a₂) _ hnn₁₂ _ _ _ hm₁₂
          (h12.choose_spec.choose_spec.2.2.symm.trans hx₁₂),
        bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ a₁ _ hnn₁ _ m₁ _ hm₁
          (h1.choose_spec.choose_spec.2.2.symm.trans hx₁),
        bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ a₂ _ hnn₂ _ m₂ _ hm₂
          (h2.choose_spec.choose_spec.2.2.symm.trans hx₂)]
    ext
    change (bivPullLocMk hk_seg gens hgens J hJ hspan n τ (a₁ + a₂) hnn₁₂
        ((simplexProd ℂ σ ^ a₂) • m₁ + (simplexProd ℂ σ ^ a₁) • m₂) hm₁₂).val =
      (bivPullLocMk hk_seg gens hgens J hJ hspan n τ a₁ hnn₁ m₁ hm₁).val +
      (bivPullLocMk hk_seg gens hgens J hJ hspan n τ a₂ hnn₂ m₂ hm₂).val
    dsimp only [bivPullLocMk, LocDegZero.mkFrac]
    let u₁ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a₁ * (q + 1)) hnn₁
      ((reesAlgebraPieceEquiv J n m₁).1 * simplexFactor hk_seg gens τ ^ a₁)
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ a₁ m₁) (bivPullLoc_hom hk_seg gens hgens J hJ n τ a₁ m₁ hm₁)
    let u₂ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a₂ * (q + 1)) hnn₂
      ((reesAlgebraPieceEquiv J n m₂).1 * simplexFactor hk_seg gens τ ^ a₂)
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ a₂ m₂) (bivPullLoc_hom hk_seg gens hgens J hJ n τ a₂ m₂ hm₂)
    let u₁₂ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n ((a₁ + a₂) * (q + 1)) hnn₁₂
      ((reesAlgebraPieceEquiv J n ((simplexProd ℂ σ ^ a₂) • m₁ + (simplexProd ℂ σ ^ a₁) • m₂)).1 *
        simplexFactor hk_seg gens τ ^ (a₁ + a₂))
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ (a₁ + a₂) _) (bivPullLoc_hom hk_seg gens hgens J hJ n τ (a₁ + a₂) _ hm₁₂)
    change (LocalizedModule.mk u₁₂ (simplexPow ℂ τ (a₁ + a₂)) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier) =
      LocalizedModule.mk u₁ (simplexPow ℂ τ a₁) + LocalizedModule.mk u₂ (simplexPow ℂ τ a₂)
    rw [LocalizedModule.mk_add_mk]
    have hden : simplexPow ℂ τ a₁ * simplexPow ℂ τ a₂ = simplexPow ℂ τ (a₁ + a₂) := by
      ext; simp [pow_add]
    rw [hden]
    congr 1
    apply Subtype.ext
    apply bivBlowupEval_injective gens
    change bivBlowupEval gens u₁₂.1 =
      bivBlowupEval gens ((simplexPow ℂ τ a₂).1 • u₁ + (simplexPow ℂ τ a₁).1 • u₂).1
    rw [bivBlowupEval_add gens hgens, bivBlowupEval_smul gens hgens, bivBlowupEval_smul gens hgens,
        coe_simplexPow, coe_simplexPow, map_pow, map_pow, hsimp_eval]
    dsimp only [u₁₂, u₁, u₂]
    rw [bivBlowupEval_liftToBivBlowup, bivBlowupEval_liftToBivBlowup, bivBlowupEval_liftToBivBlowup]
    have hnum : (reesAlgebraPieceEquiv J n ((simplexProd ℂ σ ^ a₂) • m₁ + (simplexProd ℂ σ ^ a₁) • m₂)).1 =
        simplexProd ℂ σ ^ a₂ * (reesAlgebraPieceEquiv J n m₁).1 +
        simplexProd ℂ σ ^ a₁ * (reesAlgebraPieceEquiv J n m₂).1 := by
      let m₁' : reesAlgebraPiece J n := m₁
      let m₂' : reesAlgebraPiece J n := m₂
      change (reesAlgebraPieceEquiv J n ((simplexProd ℂ σ ^ a₂) • m₁' + (simplexProd ℂ σ ^ a₁) • m₂')).1 = _
      rw [LinearEquiv.map_add, Submodule.coe_add, reesAlgebraPieceEquiv_smul', reesAlgebraPieceEquiv_smul']
    rw [hnum]
    have hexp1 : (q + 1) * a₂ + (a₁ * (q + 1) + n) = (a₁ + a₂) * (q + 1) + n := by ring
    have hexp2 : (q + 1) * a₁ + (a₂ * (q + 1) + n) = (a₁ + a₂) * (q + 1) + n := by ring
    rw [C_mul_X_pow_pow', C_mul_X_pow_pow', C_mul_X_pow_mul', C_mul_X_pow_mul', hexp1, hexp2,
        ← add_mul, ← map_add]
    congr 2
    simp only [mul_pow, pow_add]
    ring
  map_smul' c x := by
    let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
    let M_biv := bivBlowupModule gens hgens k_seg n
    rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, m, hnn, hm, hx⟩
    have hcm : c • m ∈ M_base.piece ((a : ℤ) * (q + 1)) := (M_base.piece _).smul_mem c hm
    have hcx : (c • x).val = LocalizedModule.mk (c • m) (simplexPow ℂ σ a) := by
      change (MvPolynomial.C c : PolyRing ℂ N) • x.val = _
      rw [hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    let hc := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ (c • x)
    let hx' := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x
    rw [bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ a _ hnn _ (c • m) _ hcm
          (hc.choose_spec.choose_spec.2.2.symm.trans hcx),
        bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ a _ hnn _ m _ hm
          (hx'.choose_spec.choose_spec.2.2.symm.trans hx)]
    ext
    change (bivPullLocMk hk_seg gens hgens J hJ hspan n τ a hnn (c • m) hcm).val =
      (MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) •
        (bivPullLocMk hk_seg gens hgens J hJ hspan n τ a hnn m hm).val
    dsimp only [bivPullLocMk, LocDegZero.mkFrac]
    let u₁ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
      ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens τ ^ a)
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ a m) (bivPullLoc_hom hk_seg gens hgens J hJ n τ a m hm)
    let u_c : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
      ((reesAlgebraPieceEquiv J n (c • m)).1 * simplexFactor hk_seg gens τ ^ a)
      (bivPullLoc_mem hk_seg gens J hJ hspan n τ a (c • m)) (bivPullLoc_hom hk_seg gens hgens J hJ n τ a (c • m) hcm)
    change (LocalizedModule.mk u_c (simplexPow ℂ τ a) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier) =
      (MvPolynomial.C c : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) • LocalizedModule.mk u₁ (simplexPow ℂ τ a)
    rw [LocalizedModule.smul'_mk]
    congr 1
    apply Subtype.ext
    apply bivBlowupEval_injective gens
    rw [bivBlowupEval_smul gens hgens]
    dsimp only [u_c, u₁]
    rw [bivBlowupEval_liftToBivBlowup, bivBlowupEval_liftToBivBlowup]
    have hC : blowupProjEvalHom gens k_seg (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      change reesEvalHom gens (weightedSegreHom ℂ N M_gen k_seg (MvPolynomial.rename _ (MvPolynomial.C c))) = _
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact reesEvalHom_C gens c
    rw [hC]
    have hcm_p : (reesAlgebraPieceEquiv J n (c • m)).1 = MvPolynomial.C c * (reesAlgebraPieceEquiv J n m).1 := by
      let m' : reesAlgebraPiece J n := m
      have hsm : c • m' = (MvPolynomial.C c : PolyRing ℂ N) • m' := by
        rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
      change (reesAlgebraPieceEquiv J n (c • m')).1 = _
      rw [hsm, reesAlgebraPieceEquiv_smul']
    rw [hcm_p, mul_assoc, map_mul, mul_assoc]

/-- Explicit evaluation of `bivPullLoc` on a fraction `m / (simplexProd σ)^a` with nonnegative
bidegree `x`-coordinate. -/
lemma bivPullLoc_mk {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (σ : Simplex N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (x : LocDegZero (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) σ)
    (a : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (m : (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).carrier)
    (hm : m ∈ (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)).piece ((a : ℤ) * (q + 1)))
    (hx : x.val = LocalizedModule.mk m (simplexPow ℂ σ a)) :
    ∃ (hA_mem : (reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a ∈ J ^ (a * (q + 1) + n))
      (hA_hom : ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a).IsHomogeneous
        ((a * (q + 1)) * (k_seg + k₀) + n)),
      (bivPullLoc hk_seg gens hgens J hJ hspan n τ σ hrange x).val =
        LocalizedModule.mk
          (liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
            ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a) hA_mem hA_hom)
          (simplexPow ℂ τ a) := by
  let h := biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x
  have heq : bivPullLoc hk_seg gens hgens J hJ hspan n τ σ hrange x =
      bivPullLocMk hk_seg gens hgens J hJ hspan n τ a hnn m hm :=
    bivPullLocMk_wd hk_seg gens hgens J hJ hspan n τ σ hrange _ a _ hnn _ m
      h.choose_spec.choose_spec.2.1 hm (h.choose_spec.choose_spec.2.2.symm.trans hx)
  refine ⟨bivPullLoc_mem hk_seg gens J hJ hspan n τ a m,
    bivPullLoc_hom hk_seg gens hgens J hJ n τ a m hm, ?_⟩
  rw [heq]
  rfl

/-- Injectivity of `bivPullLoc` whenever every vertex of `τ` has a nonzero generator. -/
lemma bivPullLoc_injective {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) (σ : Simplex N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (hne : ∀ l : Fin (q + 1), gens (weightedSegreEquiv N M_gen k_seg (τ l)).2 ≠ 0) :
    Function.Injective (bivPullLoc hk_seg gens hgens J hJ hspan n τ σ hrange) := by
  let M_biv := bivBlowupModule gens hgens k_seg n
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, m, hnn, hm, hxm⟩
  rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n τ σ hrange x a hnn m hm hxm with
    ⟨hA_mem, hA_hom, hval⟩
  let u : M_biv.carrier :=
    liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
      ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a) hA_mem hA_hom
  have h0 : (LocalizedModule.mk u (simplexPow ℂ τ a) :
      LocalizedModule (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier) =
      LocalizedModule.mk (0 : M_biv.carrier) (1 : Submonoid.powers (simplexProd ℂ τ)) := by
    rw [LocalizedModule.zero_mk]
    exact hval.symm.trans (congrArg LocDegZero.val hx)
  have h0' := (@LocalizedModule.mk_eq (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) _
    (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier
    M_biv.addCommGroup.toAddCommMonoid M_biv.moduleS u 0 (simplexPow ℂ τ a) 1).mp h0
  rcases h0' with ⟨⟨_, t, rfl⟩, ht⟩
  simp only [Submonoid.smul_def, smul_zero] at ht
  have ht' : (simplexProd ℂ τ ^ t) • u = 0 := by
    change (simplexProd ℂ τ ^ t) • ((1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) • u) = 0 at ht
    rwa [one_smul] at ht
  have heval := congrArg (fun v : M_biv.carrier => bivBlowupEval gens v.1) ht'
  rw [bivBlowupEval_smul gens hgens, map_pow, blowupProjEvalHom_simplexProd hk_seg gens τ σ hrange,
      bivBlowupEval_liftToBivBlowup] at heval
  change _ = bivBlowupEval gens (0 : BihomRing N M_gen ⧸ reesBlowupIdeal gens) at heval
  rw [map_zero] at heval
  have hcoeff : (simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
      ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a) = 0 := by
    have hmul : Polynomial.C ((simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
        ((reesAlgebraPieceEquiv J n m).1 * (simplexFactor hk_seg gens τ) ^ a)) *
        Polynomial.X ^ ((q + 1) * t + (a * (q + 1) + n)) = 0 := by
      rw [← heval]
      simp only [mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]; ring
    have hc := congrArg (fun p : Polynomial (PolyRing ℂ N) => p.coeff ((q + 1) * t + (a * (q + 1) + n))) hmul
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero] at hc
    exact hc
  have hσ_ne : simplexProd ℂ σ ≠ 0 := by
    unfold simplexProd
    exact Finset.prod_ne_zero_iff.mpr fun l _ => MvPolynomial.X_ne_zero (σ l)
  have hfac_ne : simplexFactor hk_seg gens τ ≠ 0 := by
    unfold simplexFactor
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    unfold remFactor
    exact mul_ne_zero (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) (hne l)
  have hmp0 : (reesAlgebraPieceEquiv J n m).1 = 0 := by
    have h1 := mul_eq_zero.mp hcoeff
    rcases h1 with hpow | hm_fac
    · exact absurd hpow (pow_ne_zero t (mul_ne_zero hσ_ne hfac_ne))
    · exact (mul_eq_zero.mp hm_fac).resolve_right (pow_ne_zero a hfac_ne)
  have hm0 : m = 0 := by
    let m' : reesAlgebraPiece J n := m
    change m' = 0
    apply (reesAlgebraPieceEquiv J n).injective
    rw [LinearEquiv.map_zero]
    exact Subtype.ext hmp0
  ext
  rw [hxm, hm0, LocalizedModule.zero_mk, LocDegZero.val_zero]

/-- Compatibility of `bivPullLoc` with `LocDegZero.resMap` when deleting a vertex `l` of `τ`
maps to deleting a vertex `r` of `σ`. -/
lemma resMap_bivPullLoc_eq_bivPullLoc_resMap {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) (q + 1))
    (l : Fin (q + 2))
    (σ : Simplex N (q + 1)) (r : Fin (q + 2))
    (hrange : Set.range (fun i : Fin (q + 2) => projVertex hk_seg (τ i)) = Set.range σ)
    (hrange_face : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l i)) = Set.range (face σ r))
    (hv : projVertex hk_seg (τ l) = σ r)
    (x : LocDegZero (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) (face σ r)) :
    LocDegZero.resMap _ τ l (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l) (face σ r) hrange_face x) =
      bivPullLoc hk_seg gens hgens J hJ hspan n τ σ hrange (LocDegZero.resMap _ σ r x) := by
  let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
  let M_biv := bivBlowupModule gens hgens k_seg n
  rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n (face σ r) x with ⟨a, m, hnn1, hm, hxm⟩
  have hnn2 : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * ((q + 1) + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
    have hle : ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) ≤
        ((a * (q + 1 + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.mul_le_mul_left a (Nat.le_succ (q + 1))
    linarith
  rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n (face τ l) (face σ r) hrange_face x a hnn1 m hm hxm with
    ⟨hA1_mem, hA1_hom, hval1⟩
  have hm_res : (MvPolynomial.X (σ r) ^ a : PolyRing ℂ N) • m ∈ M_base.piece ((a : ℤ) * ((q + 1 : ℕ) + 1)) := by
    have hsm := M_base.smul_X_pow (σ r) a ((a : ℤ) * (q + 1)) hm
    have hdeg : (a : ℤ) * (q + 1) + (a : ℤ) = (a : ℤ) * ((q + 1 : ℕ) + 1) := by push_cast; ring
    rwa [hdeg] at hsm
  have hx_res : (LocDegZero.resMap M_base σ r x).val =
      LocalizedModule.mk ((MvPolynomial.X (σ r) ^ a : PolyRing ℂ N) • m) (simplexPow ℂ σ a) := by
    change LocDegZero.resLoc M_base σ r x.val = _
    rw [hxm, LocDegZero.resLoc_mk]
  rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n τ σ hrange (LocDegZero.resMap M_base σ r x)
      a hnn2 ((MvPolynomial.X (σ r) ^ a : PolyRing ℂ N) • m) hm_res hx_res with ⟨hA2_mem, hA2_hom, hval2⟩
  ext
  change LocDegZero.resLoc M_biv τ l
    (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l) (face σ r) hrange_face x).val = _
  rw [hval1, hval2]
  let u₁ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn1
    ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens (face τ l) ^ a) hA1_mem hA1_hom
  change LocDegZero.resLoc M_biv τ l (LocalizedModule.mk u₁ (simplexPow ℂ (face τ l) a)) = _
  rw [LocDegZero.resLoc_mk M_biv τ l a u₁]
  congr 1
  apply Subtype.ext
  apply bivBlowupEval_injective gens
  rw [bivBlowupEval_smul gens hgens, map_pow, blowupProjEvalHom_X,
      zPoly_eq_X_mul_remFactor hk_seg gens (τ l), hv]
  dsimp only [u₁]
  rw [bivBlowupEval_liftToBivBlowup, bivBlowupEval_liftToBivBlowup]
  have hfac_split : simplexFactor hk_seg gens τ =
      remFactor hk_seg gens (τ l) * simplexFactor hk_seg gens (face τ l) := by
    unfold simplexFactor
    rw [Fin.prod_univ_succAbove _ l]
    rfl
  have hmp_smul : (reesAlgebraPieceEquiv J n ((MvPolynomial.X (σ r) ^ a : PolyRing ℂ N) • m)).1 =
      (MvPolynomial.X (σ r) : PolyRing ℂ N) ^ a * (reesAlgebraPieceEquiv J n m).1 := by
    let m' : reesAlgebraPiece J n := m
    exact reesAlgebraPieceEquiv_smul' J n (MvPolynomial.X (σ r) ^ a) m'
  rw [hmp_smul, hfac_split]
  have hexp : a + (a * (q + 1) + n) = a * (q + 1 + 1) + n := by ring
  rw [mul_pow, ← map_pow, C_mul_X_pow_mul', hexp]
  congr 2
  let Xr : PolyRing ℂ N := MvPolynomial.X (σ r)
  let r_l : PolyRing ℂ N := remFactor hk_seg gens (τ l)
  let mp : PolyRing ℂ N := (reesAlgebraPieceEquiv J n m).1
  let sf : PolyRing ℂ N := simplexFactor hk_seg gens (face τ l)
  change (Xr * r_l) ^ a * (mp * sf ^ a) = (Xr ^ a * mp) * (r_l * sf) ^ a
  simp only [mul_pow]; ring

set_option maxHeartbeats 400000 in
/-- Compatibility of `bivPullLoc` when two faces of `τ` project to the SAME `q`-simplex `σ`. -/
lemma resMap_bivPullLoc_same_proj {N M_gen k₀ k_seg q : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) (q + 1))
    (l₁ l₂ : Fin (q + 2))
    (σ : Simplex N q)
    (hrange₁ : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l₁ i)) = Set.range σ)
    (hrange₂ : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l₂ i)) = Set.range σ)
    (heq_v : projVertex hk_seg (τ l₁) = projVertex hk_seg (τ l₂))
    (x : LocDegZero (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) σ) :
    LocDegZero.resMap _ τ l₁ (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l₁) σ hrange₁ x) =
      LocDegZero.resMap _ τ l₂ (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l₂) σ hrange₂ x) := by
  let M_biv := bivBlowupModule gens hgens k_seg n
  rcases biv_shift_rep (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, m, hnn, hm, hxm⟩
  rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n (face τ l₁) σ hrange₁ x a hnn m hm hxm with
    ⟨hA1_mem, hA1_hom, hval1⟩
  rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n (face τ l₂) σ hrange₂ x a hnn m hm hxm with
    ⟨hA2_mem, hA2_hom, hval2⟩
  ext
  change LocDegZero.resLoc M_biv τ l₁
      (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l₁) σ hrange₁ x).val =
    LocDegZero.resLoc M_biv τ l₂
      (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l₂) σ hrange₂ x).val
  rw [hval1, hval2]
  let u₁ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
    ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens (face τ l₁) ^ a) hA1_mem hA1_hom
  let u₂ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n (a * (q + 1)) hnn
    ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens (face τ l₂) ^ a) hA2_mem hA2_hom
  change LocDegZero.resLoc M_biv τ l₁ (LocalizedModule.mk u₁ (simplexPow ℂ (face τ l₁) a)) =
    LocDegZero.resLoc M_biv τ l₂ (LocalizedModule.mk u₂ (simplexPow ℂ (face τ l₂) a))
  rw [LocDegZero.resLoc_mk M_biv τ l₁ a u₁, LocDegZero.resLoc_mk M_biv τ l₂ a u₂]
  refine congrArg (fun u : M_biv.carrier => (LocalizedModule.mk u (simplexPow ℂ τ a) :
    LocalizedModule (Submonoid.powers (simplexProd ℂ τ)) M_biv.carrier)) ?_
  apply Subtype.ext
  apply bivBlowupEval_injective gens
  rw [bivBlowupEval_smul gens hgens, bivBlowupEval_smul gens hgens,
      map_pow, map_pow, blowupProjEvalHom_X, blowupProjEvalHom_X,
      zPoly_eq_X_mul_remFactor hk_seg gens (τ l₁), zPoly_eq_X_mul_remFactor hk_seg gens (τ l₂), heq_v]
  dsimp only [u₁, u₂]
  rw [bivBlowupEval_liftToBivBlowup, bivBlowupEval_liftToBivBlowup]
  have hfac₁ : remFactor hk_seg gens (τ l₁) * simplexFactor hk_seg gens (face τ l₁) =
      simplexFactor hk_seg gens τ := by
    unfold simplexFactor
    exact (Fin.prod_univ_succAbove (fun i => remFactor hk_seg gens (τ i)) l₁).symm
  have hfac₂ : remFactor hk_seg gens (τ l₂) * simplexFactor hk_seg gens (face τ l₂) =
      simplexFactor hk_seg gens τ := by
    unfold simplexFactor
    exact (Fin.prod_univ_succAbove (fun i => remFactor hk_seg gens (τ i)) l₂).symm
  have hC : ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ N) * remFactor hk_seg gens (τ l₁)) ^ a *
        ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens (face τ l₁) ^ a) =
      ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ N) * remFactor hk_seg gens (τ l₂)) ^ a *
        ((reesAlgebraPieceEquiv J n m).1 * simplexFactor hk_seg gens (face τ l₂) ^ a) := by
    let X2 : PolyRing ℂ N := MvPolynomial.X (projVertex hk_seg (τ l₂))
    let mp : PolyRing ℂ N := (reesAlgebraPieceEquiv J n m).1
    let r1 : PolyRing ℂ N := remFactor hk_seg gens (τ l₁)
    let r2 : PolyRing ℂ N := remFactor hk_seg gens (τ l₂)
    let s1 : PolyRing ℂ N := simplexFactor hk_seg gens (face τ l₁)
    let s2 : PolyRing ℂ N := simplexFactor hk_seg gens (face τ l₂)
    have h12 : r1 * s1 = r2 * s2 := hfac₁.trans hfac₂.symm
    change (X2 * r1) ^ a * (mp * s1 ^ a) = (X2 * r2) ^ a * (mp * s2 ^ a)
    calc (X2 * r1) ^ a * (mp * s1 ^ a)
        = X2 ^ a * mp * (r1 * s1) ^ a := by simp only [mul_pow]; ring
      _ = X2 ^ a * mp * (r2 * s2) ^ a := by rw [h12]
      _ = (X2 * r2) ^ a * (mp * s2 ^ a) := by simp only [mul_pow]; ring
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow, C_mul_X_pow_mul', C_mul_X_pow_mul', hC]

end BivAffineChartPullback

/-! ### Section 3: 2-Step Čech Refinement Morphism & `bivLerayEdge1` -/

section BivCechRefinementMap

/-- Degree-0 bivariate Čech refinement pullback `C^0(M_base) →ₗ[ℂ] C^0(M_biv)`. -/
def bivLerayPull0 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 0 →ₗ[ℂ]
      CechCochain (bivBlowupModule gens hgens k_seg n) 0 where
  toFun c τ :=
    bivPullLoc hk_seg gens hgens J hJ hspan n τ (vertexSimplex (projVertex hk_seg (τ 0)))
      (range_single_eq_vertexSimplex _ _ rfl)
      (c (vertexSimplex (projVertex hk_seg (τ 0))))
  map_add' c₁ c₂ := funext fun τ => by simp [map_add]
  map_smul' a c := funext fun τ => by simp [map_smul]

/-- Degree-1 skew-symmetric bivariate Čech refinement pullback `C^1(M_base) →ₗ[ℂ] C^1(M_biv)`. -/
def bivLerayPull1 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 1 →ₗ[ℂ]
      CechCochain (bivBlowupModule gens hgens k_seg n) 1 where
  toFun c τ :=
    if h : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) then
      bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h)
        (range_pair_eq_edgeSimplex _ (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h (Or.inl ⟨rfl, rfl⟩))
        (c (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h))
    else if h' : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) then
      - bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h')
        (range_pair_eq_edgeSimplex _ (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h' (Or.inr ⟨rfl, rfl⟩))
        (c (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h'))
    else 0
  map_add' c₁ c₂ := funext fun τ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> (simp [map_add]; try abel)
  map_smul' a c := funext fun τ => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

/-- Degree-2 alternating bivariate Čech refinement pullback `C^2(M_base) →ₗ[ℂ] C^2(M_biv)`. -/
def bivLerayPull2 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 2 →ₗ[ℂ]
      CechCochain (bivBlowupModule gens hgens k_seg n) 2 where
  toFun c τ :=
    if h01 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) then
      if h12 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 2) then
        bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) h01 h12)
          (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) h01 h12 rfl)
          (c (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) h01 h12))
      else if h02 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 2) then
        if h21 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 1) then
          - bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) h02 h21)
            (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) h02 h21 (by ext x; simp; tauto))
            (c (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) h02 h21))
        else 0
      else if h20 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 0) then
        bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h20 h01)
          (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h20 h01 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h20 h01))
      else 0
    else if h10 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) then
      if h02 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 2) then
        - bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) h10 h02)
          (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) h10 h02 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) h10 h02))
      else if h12 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 2) then
        if h20 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 0) then
          bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) h12 h20)
            (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) h12 h20 (by ext x; simp; tauto))
            (c (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) h12 h20))
        else 0
      else if h21 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 1) then
        - bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h21 h10)
          (range_triple_eq_triSimplex _ (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h21 h10 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h21 h10))
      else 0
    else 0
  map_add' c₁ c₂ := funext fun τ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> (simp [map_add]; try abel)
  map_smul' a c := funext fun τ => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

/-- Commutation in degree 0: `bivLerayPull1 ∘ cechDiff 0 = cechDiff 0 ∘ bivLerayPull0`. -/
theorem bivLerayPull_comm0 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    (bivLerayPull1 hk_seg gens hgens J hJ hspan n).comp (cechDiff _ 0) =
      (cechDiff _ 0).comp (bivLerayPull0 hk_seg gens hgens J hJ hspan n) := by
  let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
  let M_biv := bivBlowupModule gens hgens k_seg n
  apply LinearMap.ext; intro c; funext τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change bivLerayPull1 hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 c) τ =
    cechDiff M_biv 0 (bivLerayPull0 hk_seg gens hgens J hJ hspan n c) τ
  rw [cechDiff_apply_eq M_biv 0]
  change _ = ∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_biv τ i (bivLerayPull0 hk_seg gens hgens J hJ hspan n c (face τ i))
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  dsimp only [bivLerayPull0, bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  set i₀ := projVertex hk_seg (τ 0)
  set i₁ := projVertex hk_seg (τ 1)
  by_cases h01 : i₀ < i₁
  · rw [dite_eq_left_of_eq_true (eq_true h01)]
    rw [cechDiff_apply_eq M_base 0]
    change bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex i₀ i₁ h01) _
        (∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_base (edgeSimplex i₀ i₁ h01) i
          (c (face (edgeSimplex i₀ i₁ h01) i))) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      map_add, map_neg]
    have hr0 := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ 0
      (edgeSimplex i₀ i₁ h01) 0
      (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
      (by rw [face_edgeSimplex_zero]; exact range_single_eq_vertexSimplex _ _ rfl)
      rfl (c (face (edgeSimplex i₀ i₁ h01) 0))
    have hr1 := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ 1
      (edgeSimplex i₀ i₁ h01) 1
      (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
      (by rw [face_edgeSimplex_one]; exact range_single_eq_vertexSimplex _ _ rfl)
      rfl (c (face (edgeSimplex i₀ i₁ h01) 1))
    rw [← hr0, ← hr1]
    have hcongr : ∀ (σ₁ σ₂ : Simplex N 0) (hσ : σ₁ = σ₂) (τ' : Simplex (weightedSegreDim N M_gen k_seg) 0)
        (hr₁ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₁)
        (hr₂ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₂),
        bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₁ hr₁ (c σ₁) =
        bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₂ hr₂ (c σ₂) := by
      rintro _ _ rfl _ _ _; rfl
    rw [hcongr _ (vertexSimplex (projVertex hk_seg (face τ 0 0))) (face_edgeSimplex_zero i₀ i₁ h01) (face τ 0) _
          (range_single_eq_vertexSimplex _ _ rfl),
        hcongr _ (vertexSimplex (projVertex hk_seg (face τ 1 0))) (face_edgeSimplex_one i₀ i₁ h01) (face τ 1) _
          (range_single_eq_vertexSimplex _ _ rfl)]
  · by_cases h10 : i₁ < i₀
    · rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10)]
      rw [cechDiff_apply_eq M_base 0]
      change -bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex i₁ i₀ h10) _
          (∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_base (edgeSimplex i₁ i₀ h10) i
            (c (face (edgeSimplex i₁ i₀ h10) i))) = _
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg]
      have hr0 := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ 0
        (edgeSimplex i₁ i₀ h10) 1
        (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
        (by rw [face_edgeSimplex_one]; exact range_single_eq_vertexSimplex _ _ rfl)
        rfl (c (face (edgeSimplex i₁ i₀ h10) 1))
      have hr1 := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ 1
        (edgeSimplex i₁ i₀ h10) 0
        (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
        (by rw [face_edgeSimplex_zero]; exact range_single_eq_vertexSimplex _ _ rfl)
        rfl (c (face (edgeSimplex i₁ i₀ h10) 0))
      rw [← hr0, ← hr1]
      have hcongr : ∀ (σ₁ σ₂ : Simplex N 0) (hσ : σ₁ = σ₂) (τ' : Simplex (weightedSegreDim N M_gen k_seg) 0)
          (hr₁ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₁)
          (hr₂ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₂),
          bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₁ hr₁ (c σ₁) =
          bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₂ hr₂ (c σ₂) := by
        rintro _ _ rfl _ _ _; rfl
      rw [hcongr _ (vertexSimplex (projVertex hk_seg (face τ 0 0))) (face_edgeSimplex_one i₁ i₀ h10) (face τ 0) _
            (range_single_eq_vertexSimplex _ _ rfl),
          hcongr _ (vertexSimplex (projVertex hk_seg (face τ 1 0))) (face_edgeSimplex_zero i₁ i₀ h10) (face τ 1) _
            (range_single_eq_vertexSimplex _ _ rfl)]
      abel
    · rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_right_of_eq_false (eq_false h10)]
      have heq : i₀ = i₁ := le_antisymm (not_lt.mp h10) (not_lt.mp h01)
      have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 0 1
        (vertexSimplex i₀)
        (range_single_eq_vertexSimplex _ _ heq.symm)
        (range_single_eq_vertexSimplex _ _ rfl)
        heq (c (vertexSimplex i₀))
      have hcongr : ∀ (a b : Fin (N + 1)) (hab : a = b) (τ' : Simplex (weightedSegreDim N M_gen k_seg) 0)
          (hr₁ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range (vertexSimplex a))
          (hr₂ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range (vertexSimplex b)),
          bivPullLoc hk_seg gens hgens J hJ hspan n τ' (vertexSimplex a) hr₁ (c (vertexSimplex a)) =
          bivPullLoc hk_seg gens hgens J hJ hspan n τ' (vertexSimplex b) hr₂ (c (vertexSimplex b)) := by
        rintro _ _ rfl _ _ _; rfl
      have hterm0 : bivPullLoc hk_seg gens hgens J hJ hspan n (face τ 0) (vertexSimplex (projVertex hk_seg (face τ 0 0)))
          (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex (projVertex hk_seg (face τ 0 0)))) =
          bivPullLoc hk_seg gens hgens J hJ hspan n (face τ 0) (vertexSimplex i₀)
            (range_single_eq_vertexSimplex _ _ heq.symm) (c (vertexSimplex i₀)) :=
        hcongr _ i₀ heq.symm (face τ 0) _ _
      have hterm1 : bivPullLoc hk_seg gens hgens J hJ hspan n (face τ 1) (vertexSimplex (projVertex hk_seg (face τ 1 0)))
          (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex (projVertex hk_seg (face τ 1 0)))) =
          bivPullLoc hk_seg gens hgens J hJ hspan n (face τ 1) (vertexSimplex i₀)
            (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex i₀)) :=
        hcongr _ i₀ rfl (face τ 1) _ _
      rw [hterm0, hterm1, hsame, add_neg_cancel]

private lemma bivLerayPull1_of_lt {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) 1)
    (a b : Fin (N + 1)) (ha : projVertex hk_seg (τ 0) = a) (hb : projVertex hk_seg (τ 1) = b)
    (hab : a < b) :
    bivLerayPull1 hk_seg gens hgens J hJ hspan n c τ =
      bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex a b hab)
        (range_pair_eq_edgeSimplex _ a b hab (Or.inl ⟨ha, hb⟩)) (c (edgeSimplex a b hab)) := by
  subst ha; subst hb
  dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left_of_eq_true (eq_true hab)]

private lemma bivLerayPull1_of_gt {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) 1)
    (a b : Fin (N + 1)) (ha : projVertex hk_seg (τ 0) = a) (hb : projVertex hk_seg (τ 1) = b)
    (hba : b < a) :
    bivLerayPull1 hk_seg gens hgens J hJ hspan n c τ =
      - bivPullLoc hk_seg gens hgens J hJ hspan n τ (edgeSimplex b a hba)
          (range_pair_eq_edgeSimplex _ b a hba (Or.inr ⟨ha, hb⟩)) (c (edgeSimplex b a hba)) := by
  subst ha; subst hb
  dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr (le_of_lt hba))),
      dite_eq_left_of_eq_true (eq_true hba)]

private lemma bivLerayPull1_of_eq {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) 1)
    (heq : projVertex hk_seg (τ 0) = projVertex hk_seg (τ 1)) :
    bivLerayPull1 hk_seg gens hgens J hJ hspan n c τ = 0 := by
  dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ¬ projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by rw [heq]; exact lt_irrefl _
  have h2 : ¬ projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) := by rw [heq]; exact lt_irrefl _
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

set_option maxHeartbeats 800000 in
/-- Commutation in degree 1: `bivLerayPull2 ∘ cechDiff 1 = cechDiff 1 ∘ bivLerayPull1`. -/
theorem bivLerayPull_comm1 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    (bivLerayPull2 hk_seg gens hgens J hJ hspan n).comp (cechDiff _ 1) =
      (cechDiff _ 1).comp (bivLerayPull1 hk_seg gens hgens J hJ hspan n) := by
  let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
  let M_biv := bivBlowupModule gens hgens k_seg n
  apply LinearMap.ext; intro c; funext τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change bivLerayPull2 hk_seg gens hgens J hJ hspan n (cechDiff M_base 1 c) τ =
    cechDiff M_biv 1 (bivLerayPull1 hk_seg gens hgens J hJ hspan n c) τ
  rw [cechDiff_apply_eq M_biv 1]
  change _ = ∑ i : Fin 3, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_biv τ i (bivLerayPull1 hk_seg gens hgens J hJ hspan n c (face τ i))
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, show (-1 : ℂ) ^ (2 : ℕ) = 1 by norm_num]
  dsimp only [bivLerayPull2, LinearMap.coe_mk, AddHom.coe_mk]
  set i₀ := projVertex hk_seg (τ 0)
  set i₁ := projVertex hk_seg (τ 1)
  set i₂ := projVertex hk_seg (τ 2)
  have hcongr1 : ∀ (σ₁ σ₂ : Simplex N 1) (hσ : σ₁ = σ₂) (τ' : Simplex (weightedSegreDim N M_gen k_seg) 1)
      (hr₁ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₁)
      (hr₂ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₂),
      bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₁ hr₁ (c σ₁) =
      bivPullLoc hk_seg gens hgens J hJ hspan n τ' σ₂ hr₂ (c σ₂) := by
    rintro _ _ rfl _ _ _; rfl
  have hpull_tri : ∀ (a b c_v : Fin (N + 1)) (hab : a < b) (hbc : b < c_v)
      (hr : Set.range (fun l : Fin 3 => projVertex hk_seg (τ l)) = Set.range (triSimplex a b c_v hab hbc))
      (l_a l_b l_c : Fin 3) (hla : projVertex hk_seg (τ l_a) = a)
      (hlb : projVertex hk_seg (τ l_b) = b) (hlc : projVertex hk_seg (τ l_c) = c_v)
      (hr_a : Set.range (fun l : Fin 2 => projVertex hk_seg (face τ l_a l)) = Set.range (edgeSimplex b c_v hbc))
      (hr_b : Set.range (fun l : Fin 2 => projVertex hk_seg (face τ l_b l)) = Set.range (edgeSimplex a c_v (lt_trans hab hbc)))
      (hr_c : Set.range (fun l : Fin 2 => projVertex hk_seg (face τ l_c l)) = Set.range (edgeSimplex a b hab)),
      bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex a b c_v hab hbc) hr
        (cechDiff M_base 1 c (triSimplex a b c_v hab hbc)) =
      LocDegZero.resMap M_biv τ l_a (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l_a) (edgeSimplex b c_v hbc) hr_a (c (edgeSimplex b c_v hbc))) +
      -LocDegZero.resMap M_biv τ l_b (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l_b) (edgeSimplex a c_v (lt_trans hab hbc)) hr_b (c (edgeSimplex a c_v (lt_trans hab hbc)))) +
      LocDegZero.resMap M_biv τ l_c (bivPullLoc hk_seg gens hgens J hJ hspan n (face τ l_c) (edgeSimplex a b hab) hr_c (c (edgeSimplex a b hab))) := by
    intro a b c_v hab hbc hr l_a l_b l_c hla hlb hlc hr_a hr_b hr_c
    rw [cechDiff_apply_eq M_base 1]
    change bivPullLoc hk_seg gens hgens J hJ hspan n τ (triSimplex a b c_v hab hbc) hr
        (∑ i : Fin 3, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_base (triSimplex a b c_v hab hbc) i
          (c (face (triSimplex a b c_v hab hbc) i))) = _
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, show (-1 : ℂ) ^ (2 : ℕ) = 1 by norm_num, map_add, map_neg]
    have ha := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ l_a
      (triSimplex a b c_v hab hbc) 0 hr
      (by rw [face_triSimplex_zero]; exact hr_a) hla (c (face (triSimplex a b c_v hab hbc) 0))
    have hb := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ l_b
      (triSimplex a b c_v hab hbc) 1 hr
      (by rw [face_triSimplex_one]; exact hr_b) hlb (c (face (triSimplex a b c_v hab hbc) 1))
    have hc := resMap_bivPullLoc_eq_bivPullLoc_resMap hk_seg gens hgens J hJ hspan n τ l_c
      (triSimplex a b c_v hab hbc) 2 hr
      (by rw [face_triSimplex_two]; exact hr_c) hlc (c (face (triSimplex a b c_v hab hbc) 2))
    rw [← ha, ← hb, ← hc,
        hcongr1 _ (edgeSimplex b c_v hbc) (face_triSimplex_zero a b c_v hab hbc) (face τ l_a) _ hr_a,
        hcongr1 _ (edgeSimplex a c_v (lt_trans hab hbc)) (face_triSimplex_one a b c_v hab hbc) (face τ l_b) _ hr_b,
        hcongr1 _ (edgeSimplex a b hab) (face_triSimplex_two a b c_v hab hbc) (face τ l_c) _ hr_c]
  by_cases h01 : i₀ < i₁
  · by_cases h12 : i₁ < i₂
    · have h02 : i₀ < i₂ := lt_trans h01 h12
      rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_left_of_eq_true (eq_true h12),
          bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
          bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
          bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01]
      exact hpull_tri i₀ i₁ i₂ h01 h12 _ 0 1 2 rfl rfl rfl
        (range_pair_eq_edgeSimplex _ i₁ i₂ h12 (Or.inl ⟨rfl, rfl⟩))
        (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))
        (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
    · by_cases h02 : i₀ < i₂
      · by_cases h21 : i₂ < i₁
        · rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_left_of_eq_true (eq_true h02), dite_eq_left_of_eq_true (eq_true h21),
              bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01, map_neg]
          rw [hpull_tri i₀ i₂ i₁ h02 h21 _ 0 2 1 rfl rfl rfl
            (range_pair_eq_edgeSimplex _ i₂ i₁ h21 (Or.inr ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))]
          abel
        · have heq : i₁ = i₂ := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_left_of_eq_true (eq_true h02), dite_eq_right_of_eq_false (eq_false h21),
              bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 0) heq,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₁ rfl heq.symm h01,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01, map_zero, zero_add]
          have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 1 2
            (edgeSimplex i₀ i₁ h01)
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, heq.symm⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            heq (c (edgeSimplex i₀ i₁ h01))
          rw [hsame, neg_add_cancel]
      · by_cases h20 : i₂ < i₀
        · have h21 : i₂ < i₁ := lt_trans h20 h01
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_right_of_eq_false (eq_false h02), dite_eq_left_of_eq_true (eq_true h20),
              bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
              bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01, map_neg, map_neg]
          rw [hpull_tri i₂ i₀ i₁ h20 h01 _ 2 0 1 rfl rfl rfl
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₁ h21 (Or.inr ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))]
          abel
        · have heq : i₀ = i₂ := le_antisymm (not_lt.mp h20) (not_lt.mp h02)
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_right_of_eq_false (eq_false h02), dite_eq_right_of_eq_false (eq_false h20),
              bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₀ rfl heq.symm h01,
              bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 1) heq,
              bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01,
              map_neg, (LocDegZero.resMap M_biv τ 1).map_zero, neg_zero, add_zero]
          have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 0 2
            (edgeSimplex i₀ i₁ h01)
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inr ⟨rfl, heq.symm⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            heq (c (edgeSimplex i₀ i₁ h01))
          rw [hsame, neg_add_cancel]
  · by_cases h10 : i₁ < i₀
    · by_cases h02 : i₀ < i₂
      · have h12 : i₁ < i₂ := lt_trans h10 h02
        rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
            dite_eq_left_of_eq_true (eq_true h02),
            bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
            bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
            bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10, map_neg]
        rw [hpull_tri i₁ i₀ i₂ h10 h02 _ 1 0 2 rfl rfl rfl
          (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))
          (range_pair_eq_edgeSimplex _ i₁ i₂ h12 (Or.inl ⟨rfl, rfl⟩))
          (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))]
        abel
      · by_cases h12 : i₁ < i₂
        · by_cases h20 : i₂ < i₀
          · rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
                dite_eq_right_of_eq_false (eq_false h02), dite_eq_left_of_eq_true (eq_true h12),
                dite_eq_left_of_eq_true (eq_true h20),
                bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10, map_neg, map_neg]
            rw [hpull_tri i₁ i₂ i₀ h12 h20 _ 1 2 0 rfl rfl rfl
              (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₂ h12 (Or.inl ⟨rfl, rfl⟩))]
            abel
          · have heq : i₀ = i₂ := le_antisymm (not_lt.mp h20) (not_lt.mp h02)
            rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
                dite_eq_right_of_eq_false (eq_false h02), dite_eq_left_of_eq_true (eq_true h12),
                dite_eq_right_of_eq_false (eq_false h20),
                bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₀ rfl heq.symm h10,
                bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 1) heq,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, (LocDegZero.resMap M_biv τ 1).map_zero, neg_zero, add_zero]
            have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 0 2
              (edgeSimplex i₁ i₀ h10)
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inl ⟨rfl, heq.symm⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              heq (c (edgeSimplex i₁ i₀ h10))
            rw [hsame, add_neg_cancel]
        · by_cases h21 : i₂ < i₁
          · have h20 : i₂ < i₀ := lt_trans h21 h10
            rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
                dite_eq_right_of_eq_false (eq_false h02), dite_eq_right_of_eq_false (eq_false h12),
                dite_eq_left_of_eq_true (eq_true h21),
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, map_neg, map_neg]
            rw [hpull_tri i₂ i₁ i₀ h21 h10 _ 2 1 0 rfl rfl rfl
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₂ i₁ h21 (Or.inr ⟨rfl, rfl⟩))]
            abel
          · have heq : i₁ = i₂ := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
            rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
                dite_eq_right_of_eq_false (eq_false h02), dite_eq_right_of_eq_false (eq_false h12),
                dite_eq_right_of_eq_false (eq_false h21),
                bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 0) heq,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₁ rfl heq.symm h10,
                bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, map_neg, map_zero, zero_add]
            have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 1 2
              (edgeSimplex i₁ i₀ h10)
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, heq.symm⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              heq (c (edgeSimplex i₁ i₀ h10))
            rw [hsame, neg_neg, add_neg_cancel]
    · have heq : i₀ = i₁ := le_antisymm (not_lt.mp h10) (not_lt.mp h01)
      rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_right_of_eq_false (eq_false h10),
          bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 2) heq, map_zero, add_zero]
      by_cases h12 : i₁ < i₂
      · have h02 : i₀ < i₂ := heq.symm ▸ h12
        rw [bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 0) i₀ i₂ heq.symm rfl h02,
            bivLerayPull1_of_lt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02]
        have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 0 1
          (edgeSimplex i₀ i₂ h02)
          (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨heq.symm, rfl⟩))
          (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))
          heq (c (edgeSimplex i₀ i₂ h02))
        rw [hsame, add_neg_cancel]
      · by_cases h21 : i₂ < i₁
        · have h20 : i₂ < i₀ := heq.symm ▸ h21
          rw [bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 0) i₀ i₂ heq.symm rfl h20,
              bivLerayPull1_of_gt hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
              map_neg, map_neg]
          have hsame := resMap_bivPullLoc_same_proj hk_seg gens hgens J hJ hspan n τ 0 1
            (edgeSimplex i₂ i₀ h20)
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨heq.symm, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))
            heq (c (edgeSimplex i₂ i₀ h20))
          rw [hsame, neg_neg, neg_add_cancel]
        · have heq12 : i₁ = i₂ := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
          have heq02 : i₀ = i₂ := heq.trans heq12
          rw [bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 0) heq12,
              bivLerayPull1_of_eq hk_seg gens hgens J hJ hspan n c (face τ 1) heq02,
              map_zero, map_zero, neg_zero, add_zero]

/-- **Concrete `ℂ`-Linear Bivariate Leray Edge Map at Exact Twist `n` (`bivLerayEdge1`):**
Induced by the 2-step weighted Segre refinement cochain morphism
`(bivLerayPull0, bivLerayPull1, bivLerayPull2)` via `RelativeBlowupVanishing.cohom1EdgeMap`. -/
def bivLerayEdge1 {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechH 1 (GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)) →ₗ[ℂ]
      CechH 1 (bihomSliceModule (reesBlowupIdeal gens)
        (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
        k_seg ((n : ℤ) * (1 - (k₀ : ℤ))) (n : ℤ)) :=
  cohom1EdgeMap
    (bivLerayPull0 hk_seg gens hgens J hJ hspan n)
    (bivLerayPull1 hk_seg gens hgens J hJ hspan n)
    (bivLerayPull2 hk_seg gens hgens J hJ hspan n)
    (bivLerayPull_comm0 hk_seg gens hgens J hJ hspan n)
    (bivLerayPull_comm1 hk_seg gens hgens J hJ hspan n)

end BivCechRefinementMap

/-! ### Section 4: `bivariate_leray_edge1_injective` via UFD Integral-Closure Descent -/

section BivLerayEdgeInjectionProof

set_option maxHeartbeats 800000 in
/-- **Bivariate Leray Edge Injection at Exact Twist `n` (`bivariate_leray_edge1_injective`):**
For any homogeneous ideal `J ⊆ PolyRing ℂ N` generated by `M_gen + 1` homogeneous polynomials
`gens : Fin (M_gen + 1) → PolyRing ℂ N` of equal degree `k₀` (with at least one nonzero generator)
satisfying the Ratliff–Rush saturation condition `hrr` at power `n`, the exact-twist `ℂ`-linear
bivariate Leray edge map `bivLerayEdge1` is **injective**! -/
theorem bivariate_leray_edge1_injective {N M_gen k₀ k_seg : ℕ}
    (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hspan : Ideal.span (Set.range gens) = J)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (n : ℕ)
    (hrr : ∀ (a : ℕ) (f : PolyRing ℂ N),
      (∀ j : Fin (M_gen + 1), f * (gens j) ^ a ∈ J ^ (a + n)) → f ∈ J ^ n) :
    Function.Injective (bivLerayEdge1 hk_seg gens hgens J hJ hspan n) := by
  let N' := weightedSegreDim N M_gen k_seg
  let M_base := GradedSModule.twist (reesPieceGradedModule J hJ n) (n : ℤ)
  let M_biv := bivBlowupModule gens hgens k_seg n
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change (Submodule.Quotient.mk z : Cohom1 (cechDiff M_base 0) (cechDiff M_base 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (Submodule.Quotient.mk _ : Cohom1 (cechDiff M_biv 0) (cechDiff M_biv 1)) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨b, hb_raw⟩
    have hb : cechDiff M_biv 0 b = bivLerayPull1 hk_seg gens hgens J hJ hspan n z.1 := hb_raw
    -- Step 1: For each chart `i : Fin (N + 1)`, descend `(b (vertexSimplex (pureVertex k_seg i j)))_j`
    -- to a local section `a_i : LocDegZero M_base (vertexSimplex i)`.
    have hchart : ∀ i : Fin (N + 1), ∃ a_i : LocDegZero M_base (vertexSimplex i),
        ∀ j : Fin (M_gen + 1),
          bivPullLoc hk_seg gens hgens J hJ hspan n
            (vertexSimplex (pureVertex k_seg i j)) (vertexSimplex i)
            (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j))
            a_i = b (vertexSimplex (pureVertex k_seg i j)) := by
      intro i
      have hex_j : ∀ j : Fin (M_gen + 1), ∃ (a_j : ℕ) (u_j : M_biv.carrier),
          u_j ∈ M_biv.piece (a_j : ℤ) ∧
          (b (vertexSimplex (pureVertex k_seg i j))).val =
            LocalizedModule.mk u_j (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a_j) := by
        intro j
        rcases (b (vertexSimplex (pureVertex k_seg i j))).prop with ⟨a_j, u_j, hu_j, hval⟩
        exact ⟨a_j, u_j, by simpa using hu_j, hval⟩
      choose a_j u_j hu_j hval_j using hex_j
      let a : ℕ := max (n * k₀ + 1) (Finset.univ.sup a_j)
      have ha1 : 1 ≤ a := le_trans (Nat.le_add_left 1 (n * k₀)) (le_max_left _ _)
      have ha_nk : n * k₀ ≤ a := le_trans (Nat.le_succ _) (le_max_left _ _)
      have ha_le : ∀ j, a_j j ≤ a := fun j =>
        le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)
      have hnn_a : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ) := by
        simpa using hnn_of_ge_mul (q := 0) hk_seg ha_nk
      have hA_ex : ∀ j : Fin (M_gen + 1), ∃ A : PolyRing ℂ N,
          A ∈ J ^ (a + n) ∧ A.IsHomogeneous (a * (k_seg + k₀) + n) ∧
          (gens j = 0 → A = 0) ∧
          ∃ (hmem : A ∈ J ^ (a + n)) (hhom : A.IsHomogeneous (a * (k_seg + k₀) + n)),
            (b (vertexSimplex (pureVertex k_seg i j))).val =
              LocalizedModule.mk
                (liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn_a A hmem hhom)
                (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a) := by
        intro j
        let v_ij := pureVertex k_seg i j
        let u'_j : M_biv.carrier := (MvPolynomial.X v_ij ^ (a - a_j j) : PolyRing ℂ N') • u_j j
        have hu'_mem : u'_j ∈ M_biv.piece (a : ℤ) := by
          have hsm := M_biv.smul_X_pow v_ij (a - a_j j) (a_j j : ℤ) (hu_j j)
          have hdeg : (a_j j : ℤ) + ((a - a_j j : ℕ) : ℤ) = (a : ℤ) := by
            have := ha_le j; omega
          rwa [hdeg] at hsm
        rcases exists_poly_of_bivBlowup_piece gens hgens J hspan n a hnn_a u'_j hu'_mem with
          ⟨A_raw, hAr_mem, hAr_hom, hAr_eval⟩
        by_cases hgj : gens j = 0
        · refine ⟨0, Submodule.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl,
            Submodule.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
          rw [hval_j j]
          apply bivLocMk_eq gens hgens n (vertexSimplex v_ij)
          refine ⟨1, ?_⟩
          simp only [pow_one, simplexProd_vertexSimplex, bivBlowupEval_smul gens hgens, blowupProjEvalHom_X]
          dsimp only [v_ij]
          rw [zPoly_pureVertex, hgj, mul_zero, map_zero, zero_mul, zero_mul, zero_mul]
        · refine ⟨A_raw, hAr_mem, hAr_hom, fun h => absurd h hgj, hAr_mem, hAr_hom, ?_⟩
          rw [hval_j j]
          apply bivLocMk_eq gens hgens n (vertexSimplex v_ij)
          refine ⟨0, ?_⟩
          simp only [pow_zero, one_smul, simplexProd_vertexSimplex, bivBlowupEval_smul gens hgens,
            bivBlowupEval_liftToBivBlowup, ← hAr_eval]
          dsimp only [u'_j]
          rw [bivBlowupEval_smul gens hgens,
              map_pow, map_pow, map_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (ha_le j)]
      choose A hA_mem hA_hom hA_zero hA_val_ex using hA_ex
      have hA_val : ∀ j : Fin (M_gen + 1),
          (b (vertexSimplex (pureVertex k_seg i j))).val =
            LocalizedModule.mk
              (liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn_a (A j) (hA_mem j) (hA_hom j))
              (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a) := by
        intro j
        rcases hA_val_ex j with ⟨_, _, hval⟩
        exact hval
      -- Step 1a: Compatibility on overlaps `(gens j₁)^a * A j₂ = (gens j₂)^a * A j₁`
      have hcompat_lt : ∀ j₁ j₂ : Fin (M_gen + 1),
          pureVertex k_seg i j₁ < pureVertex k_seg i j₂ →
          gens j₁ ≠ 0 → gens j₂ ≠ 0 →
          (gens j₁) ^ a * A j₂ = (gens j₂) ^ a * A j₁ := by
        intro j₁ j₂ hlt hg1 hg2
        let v₁ := pureVertex k_seg i j₁
        let v₂ := pureVertex k_seg i j₂
        let τ : Simplex N' 1 := edgeSimplex v₁ v₂ hlt
        have hdiff0 : cechDiff M_biv 0 b τ = 0 := by
          have h1 := congrFun hb τ
          rw [h1]
          dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
          have hp0 : projVertex hk_seg (τ 0) = i := projVertex_pureVertex hk_seg i j₁
          have hp1 : projVertex hk_seg (τ 1) = i := projVertex_pureVertex hk_seg i j₂
          simp [hp0, hp1]
        have hres_eq : LocDegZero.resLoc M_biv τ 0 (b (face τ 0)).val =
            LocDegZero.resLoc M_biv τ 1 (b (face τ 1)).val := by
          rw [cechDiff_apply_eq M_biv 0] at hdiff0
          have hdiff0' : (∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_biv τ i (b (face τ i))) = 0 := hdiff0
          simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
            neg_smul] at hdiff0'
          have h1 := congrArg LocDegZero.val hdiff0'
          simp only [LocDegZero.val_add, LocDegZero.val_neg, LocDegZero.val_zero] at h1
          exact add_neg_eq_zero.mp h1
        have hf0 : face τ 0 = vertexSimplex v₂ := face_edgeSimplex_zero v₁ v₂ hlt
        have hf1 : face τ 1 = vertexSimplex v₁ := face_edgeSimplex_one v₁ v₂ hlt
        let u₂ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn_a (A j₂) (hA_mem j₂) (hA_hom j₂)
        let u₁ : M_biv.carrier := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn_a (A j₁) (hA_mem j₁) (hA_hom j₁)
        have hb0 : (b (face τ 0)).val =
            (LocalizedModule.mk u₂ (simplexPow ℂ (face τ 0) a) :
              LocalizedModule (Submonoid.powers (simplexProd ℂ (face τ 0))) M_biv.carrier) := by
          have hcongr_v : ∀ (σ₁ σ₂ : Simplex N' 0) (hσ : σ₁ = σ₂) (u : M_biv.carrier),
              (b σ₂).val = LocalizedModule.mk u (simplexPow ℂ σ₂ a) →
              (b σ₁).val = LocalizedModule.mk u (simplexPow ℂ σ₁ a) := by
            rintro _ _ rfl _ h; exact h
          exact hcongr_v (face τ 0) (vertexSimplex v₂) hf0 u₂ (hA_val j₂)
        have hb1 : (b (face τ 1)).val =
            (LocalizedModule.mk u₁ (simplexPow ℂ (face τ 1) a) :
              LocalizedModule (Submonoid.powers (simplexProd ℂ (face τ 1))) M_biv.carrier) := by
          have hcongr_v : ∀ (σ₁ σ₂ : Simplex N' 0) (hσ : σ₁ = σ₂) (u : M_biv.carrier),
              (b σ₂).val = LocalizedModule.mk u (simplexPow ℂ σ₂ a) →
              (b σ₁).val = LocalizedModule.mk u (simplexPow ℂ σ₁ a) := by
            rintro _ _ rfl _ h; exact h
          exact hcongr_v (face τ 1) (vertexSimplex v₁) hf1 u₁ (hA_val j₁)
        rw [hb0, hb1, LocDegZero.resLoc_mk M_biv τ 0 a _, LocDegZero.resLoc_mk M_biv τ 1 a _] at hres_eq
        have hmk := (@LocalizedModule.mk_eq (PolyRing ℂ N') _ (Submonoid.powers (simplexProd ℂ τ))
          M_biv.carrier M_biv.addCommGroup.toAddCommMonoid M_biv.moduleS _ _ _ _).mp hres_eq
        rcases hmk with ⟨⟨_, t, rfl⟩, ht⟩
        have ht' : (simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a) • ((MvPolynomial.X v₁ ^ a : PolyRing ℂ N') • u₂)) =
            (simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a) • ((MvPolynomial.X v₂ ^ a : PolyRing ℂ N') • u₁)) := ht
        have heval := congrArg (fun v : M_biv.carrier => bivBlowupEval gens v.1) ht'
        have hτ_eval : blowupProjEvalHom gens k_seg (simplexProd ℂ τ) =
            Polynomial.C (zPoly gens v₁ * zPoly gens v₂) * Polynomial.X ^ 2 := by
          unfold simplexProd
          rw [Fin.prod_univ_two, map_mul, edgeSimplex_zero, edgeSimplex_one,
              blowupProjEvalHom_X, blowupProjEvalHom_X]
          simp only [map_mul]; ring
        simp only [bivBlowupEval_smul gens hgens, map_pow, hτ_eval, blowupProjEvalHom_X,
          u₂, u₁, bivBlowupEval_liftToBivBlowup] at heval
        have hpoly_eq :
            (zPoly gens v₁ * zPoly gens v₂) ^ (t + a) * (zPoly gens v₁ ^ a * A j₂) =
            (zPoly gens v₁ * zPoly gens v₂) ^ (t + a) * (zPoly gens v₂ ^ a * A j₁) := by
          have hlhs :
              (Polynomial.C (zPoly gens v₁ * zPoly gens v₂) * Polynomial.X ^ 2) ^ t *
                ((Polynomial.C (zPoly gens v₁ * zPoly gens v₂) * Polynomial.X ^ 2) ^ a *
                  ((Polynomial.C (zPoly gens v₁) * Polynomial.X) ^ a *
                    (Polynomial.C (A j₂) * Polynomial.X ^ (a + n)))) =
              Polynomial.C ((zPoly gens v₁ * zPoly gens v₂) ^ (t + a) * (zPoly gens v₁ ^ a * A j₂)) *
                Polynomial.X ^ (2 * t + 2 * a + a + (a + n)) := by
            simp only [mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]; ring
          have hrhs :
              (Polynomial.C (zPoly gens v₁ * zPoly gens v₂) * Polynomial.X ^ 2) ^ t *
                ((Polynomial.C (zPoly gens v₁ * zPoly gens v₂) * Polynomial.X ^ 2) ^ a *
                  ((Polynomial.C (zPoly gens v₂) * Polynomial.X) ^ a *
                    (Polynomial.C (A j₁) * Polynomial.X ^ (a + n)))) =
              Polynomial.C ((zPoly gens v₁ * zPoly gens v₂) ^ (t + a) * (zPoly gens v₂ ^ a * A j₁)) *
                Polynomial.X ^ (2 * t + 2 * a + a + (a + n)) := by
            simp only [mul_pow, ← map_pow, ← pow_mul, map_mul, pow_add]; ring
          rw [hlhs, hrhs] at heval
          have hc := congrArg (fun p : Polynomial (PolyRing ℂ N) => p.coeff (2 * t + 2 * a + a + (a + n))) heval
          simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
          exact hc
        have hz1_ne : zPoly gens v₁ ≠ 0 := by
          rw [zPoly_pureVertex]
          exact mul_ne_zero (pow_ne_zero k_seg (MvPolynomial.X_ne_zero i)) hg1
        have hz2_ne : zPoly gens v₂ ≠ 0 := by
          rw [zPoly_pureVertex]
          exact mul_ne_zero (pow_ne_zero k_seg (MvPolynomial.X_ne_zero i)) hg2
        have hcancel1 : zPoly gens v₁ ^ a * A j₂ = zPoly gens v₂ ^ a * A j₁ :=
          mul_left_cancel₀ (pow_ne_zero (t + a) (mul_ne_zero hz1_ne hz2_ne)) hpoly_eq
        rw [zPoly_pureVertex, zPoly_pureVertex, mul_pow, mul_pow, mul_assoc, mul_assoc] at hcancel1
        exact mul_left_cancel₀ (pow_ne_zero a (pow_ne_zero k_seg (MvPolynomial.X_ne_zero i))) hcancel1
      have hcompat : ∀ j₁ j₂ : Fin (M_gen + 1), (gens j₁) ^ a * A j₂ = (gens j₂) ^ a * A j₁ := by
        intro j₁ j₂
        by_cases hj12 : j₁ = j₂
        · subst hj12; rfl
        by_cases hg1 : gens j₁ = 0
        · rw [hg1, zero_pow (by omega : a ≠ 0), zero_mul, hA_zero j₁ hg1, mul_zero]
        by_cases hg2 : gens j₂ = 0
        · rw [hg2, zero_pow (by omega : a ≠ 0), zero_mul, hA_zero j₂ hg2, mul_zero]
        have hvne : pureVertex k_seg i j₁ ≠ pureVertex k_seg i j₂ :=
          fun h => hj12 (pureVertex_injective_right i h)
        rcases lt_or_gt_of_ne hvne with hlt | hgt
        · exact hcompat_lt j₁ j₂ hlt hg1 hg2
        · exact (hcompat_lt j₂ j₁ hgt hg2 hg1).symm
      -- Step 1b: UFD integral-closure descent + Ratliff–Rush saturation + homogeneity descent
      rcases exists_poly_div_of_compat_pow gens hspan hgen_ne A hA_mem hcompat with ⟨m_poly, hm_eq⟩
      have hm_mem : m_poly ∈ J ^ n := hrr a m_poly fun j => by rw [hm_eq j]; exact hA_mem j
      rcases hgen_ne with ⟨j₀, hj₀⟩
      have hm_hom : m_poly.IsHomogeneous (a * k_seg + n) := by
        have hgj₀_hom : ((gens j₀) ^ a).IsHomogeneous (a * k₀) := by
          simpa [Nat.mul_comm] using (hgens j₀).pow a
        have hAj₀_hom : (A j₀).IsHomogeneous ((a * k_seg + n) + a * k₀) := by
          have hdeg : a * (k_seg + k₀) + n = (a * k_seg + n) + a * k₀ := by ring
          rw [← hdeg]; exact hA_hom j₀
        exact isHomogeneous_of_mul_eq (pow_ne_zero a hj₀) hgj₀_hom hAj₀_hom (hm_eq j₀)
      let m_rees : M_base.carrier := (reesAlgebraPieceEquiv J n).symm ⟨m_poly, hm_mem⟩
      have hm_piece : m_rees ∈ M_base.piece (((a * k_seg : ℕ) : ℤ) * (0 + 1)) := by
        change (reesAlgebraPieceEquiv J n m_rees).1 ∈
          (GradedSModule.polyModule ℂ N).piece (((a * k_seg : ℕ) : ℤ) * (0 + 1) + (n : ℤ))
        have hval : (reesAlgebraPieceEquiv J n m_rees).1 = m_poly := by
          dsimp only [m_rees]; rw [(reesAlgebraPieceEquiv J n).apply_symm_apply]
        rw [hval]
        have hcast : ((a * k_seg : ℕ) : ℤ) * (0 + 1) + (n : ℤ) =
            ((a * k_seg + n : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        change m_poly ∈ if (0 : ℤ) ≤ ((a * k_seg + n : ℕ) : ℤ)
          then MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ ((a * k_seg + n : ℕ) : ℤ).toNat
          else ⊥
        simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
        exact hm_hom
      let a_i : LocDegZero M_base (vertexSimplex i) :=
        LocDegZero.mkFrac (M := M_base) (a * k_seg) m_rees hm_piece
      have hnn_ak : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (((a * k_seg) * (0 + 1) : ℕ) : ℤ) * (k_seg : ℤ) :=
        hnn_of_ge_mul hk_seg (le_trans ha_nk (Nat.le_mul_of_pos_right a hk_seg))
      refine ⟨a_i, fun j => ?_⟩
      ext
      rcases bivPullLoc_mk hk_seg gens hgens J hJ hspan n
          (vertexSimplex (pureVertex k_seg i j)) (vertexSimplex i)
          (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j))
          a_i (a * k_seg) hnn_ak m_rees hm_piece rfl with ⟨hP_mem, hP_hom, hval⟩
      rw [hval, hA_val j]
      apply bivLocMk_eq gens hgens n (vertexSimplex (pureVertex k_seg i j))
      refine ⟨0, ?_⟩
      simp only [pow_zero, one_smul, bivBlowupEval_smul gens hgens, map_pow, simplexProd_vertexSimplex,
        blowupProjEvalHom_X, zPoly_pureVertex, bivBlowupEval_liftToBivBlowup]
      have hfac_eq : simplexFactor hk_seg gens (vertexSimplex (pureVertex k_seg i j)) =
          (MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg - 1) * gens j := by
        unfold simplexFactor
        rw [Fin.prod_univ_one]
        exact remFactor_pureVertex hk_seg gens i j
      have hm_eq_rees : (reesAlgebraPieceEquiv J n m_rees).1 = m_poly := by
        dsimp only [m_rees]; rw [(reesAlgebraPieceEquiv J n).apply_symm_apply]
      rw [hfac_eq, hm_eq_rees]
      have hC_eq :
          ((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) ^ a *
            (m_poly * ((MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg - 1) * gens j) ^ (a * k_seg)) =
          ((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) ^ (a * k_seg) * A j := by
        have hX_exp : k_seg * a + (k_seg - 1) * (a * k_seg) = k_seg * (a * k_seg) := by
          zify [hk_seg]; ring
        rw [← hm_eq j]
        simp only [mul_pow, ← pow_mul]
        calc (MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg * a) * gens j ^ a *
              (m_poly * ((MvPolynomial.X i : PolyRing ℂ N) ^ ((k_seg - 1) * (a * k_seg)) * gens j ^ (a * k_seg)))
            = (MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg * a + (k_seg - 1) * (a * k_seg)) *
                (gens j ^ (a * k_seg) * (m_poly * gens j ^ a)) := by
              rw [pow_add]; ring
          _ = (MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg * (a * k_seg)) *
                (gens j ^ (a * k_seg) * (m_poly * gens j ^ a)) := by rw [hX_exp]
          _ = (MvPolynomial.X i : PolyRing ℂ N) ^ (k_seg * (a * k_seg)) * gens j ^ (a * k_seg) *
                (m_poly * gens j ^ a) := by ring
      have hX_deg : a + (a * k_seg * (0 + 1) + n) = a * k_seg + (a + n) := by ring
      have hpow1 : (Polynomial.C ((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) * Polynomial.X) ^ a =
          Polynomial.C (((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) ^ a) * Polynomial.X ^ a := by
        rw [mul_pow, ← map_pow]
      have hpow2 : (Polynomial.C ((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) * Polynomial.X) ^ (a * k_seg) =
          Polynomial.C (((MvPolynomial.X i : PolyRing ℂ N) ^ k_seg * gens j) ^ (a * k_seg)) * Polynomial.X ^ (a * k_seg) := by
        rw [mul_pow, ← map_pow]
      rw [hpow1, hpow2, C_mul_X_pow_mul', C_mul_X_pow_mul', hC_eq, hX_deg]
    -- Step 2: Assemble `a_coch : CechCochain M_base 0` and prove `cechDiff M_base 0 a_coch = z.1`
    choose a_i ha_i using hchart
    let a_coch : CechCochain M_base 0 := fun σ =>
      have hσ : σ = vertexSimplex (σ 0) := by ext k; fin_cases k; rfl
      hσ ▸ a_i (σ 0)
    have ha_coch_vertex : ∀ i : Fin (N + 1), a_coch (vertexSimplex i) = a_i i := fun i => rfl
    refine ⟨a_coch, ?_⟩
    funext σ
    rcases hgen_ne with ⟨j₀, hj₀⟩
    have hltσ : σ 0 < σ 1 := σ.strictMono (by decide : (0 : Fin 2) < 1)
    let v₀ := pureVertex k_seg (σ 0) j₀
    let v₁ := pureVertex k_seg (σ 1) j₀
    have hv_ne : v₀ ≠ v₁ := pureVertex_ne_of_ne_left hk_seg (ne_of_lt hltσ) j₀ j₀
    have hcomm_a := LinearMap.congr_fun (bivLerayPull_comm0 hk_seg gens hgens J hJ hspan n) a_coch
    simp only [LinearMap.comp_apply] at hcomm_a
    have hpull_eq_b : ∀ i : Fin (N + 1),
        bivLerayPull0 hk_seg gens hgens J hJ hspan n a_coch (vertexSimplex (pureVertex k_seg i j₀)) =
        b (vertexSimplex (pureVertex k_seg i j₀)) := by
      intro i
      dsimp only [bivLerayPull0, LinearMap.coe_mk, AddHom.coe_mk]
      have hp : projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) 0) = i :=
        projVertex_pureVertex hk_seg i j₀
      have hcongr : ∀ (i' : Fin (N + 1)) (hi' : i' = i)
          (hr₁ : Set.range (fun l => projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) l)) =
            Set.range (vertexSimplex i'))
          (hr₂ : Set.range (fun l => projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) l)) =
            Set.range (vertexSimplex i)),
          bivPullLoc hk_seg gens hgens J hJ hspan n (vertexSimplex (pureVertex k_seg i j₀)) (vertexSimplex i') hr₁
            (a_coch (vertexSimplex i')) =
          bivPullLoc hk_seg gens hgens J hJ hspan n (vertexSimplex (pureVertex k_seg i j₀)) (vertexSimplex i) hr₂
            (a_coch (vertexSimplex i)) := by
        rintro _ rfl _ _; rfl
      rw [hcongr _ hp _ (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j₀)),
          ha_coch_vertex i]
      exact ha_i i j₀
    rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
    · let τ : Simplex N' 1 := edgeSimplex v₀ v₁ hv_lt
      have hτ_eq : bivLerayPull1 hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 a_coch) τ =
          bivLerayPull1 hk_seg gens hgens J hJ hspan n z.1 τ := by
        rw [hcomm_a, ← hb, cechDiff_apply_eq M_biv 0, cechDiff_apply_eq M_biv 0]
        refine Finset.sum_congr rfl fun k _ => ?_
        fin_cases k
        · dsimp only
          have hfeq : bivLerayPull0 hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨0, by decide⟩) = b (face τ ⟨0, by decide⟩) := by
            rw [show face τ ⟨0, by decide⟩ = vertexSimplex v₁ from face_edgeSimplex_zero v₀ v₁ hv_lt]
            exact hpull_eq_b (σ 1)
          rw [hfeq]
        · dsimp only
          have hfeq : bivLerayPull0 hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨1, by decide⟩) = b (face τ ⟨1, by decide⟩) := by
            rw [show face τ ⟨1, by decide⟩ = vertexSimplex v₀ from face_edgeSimplex_one v₀ v₁ hv_lt]
            exact hpull_eq_b (σ 0)
          rw [hfeq]
      dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk] at hτ_eq
      have hp0 : projVertex hk_seg (τ 0) = σ 0 := projVertex_pureVertex hk_seg (σ 0) j₀
      have hp1 : projVertex hk_seg (τ 1) = σ 1 := projVertex_pureVertex hk_seg (σ 1) j₀
      have hlt_τ : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by rw [hp0, hp1]; exact hltσ
      simp only [hlt_τ, ↓reduceDIte] at hτ_eq
      have hσ_e : edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) hlt_τ = σ := by
        ext k; fin_cases k <;> simp [hp0, hp1]
      have hinj := bivPullLoc_injective hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) hlt_τ)
        (range_pair_eq_edgeSimplex _ _ _ hlt_τ (Or.inl ⟨rfl, rfl⟩))
        (fun l => by
          fin_cases l
          · simpa [τ, v₀, pureVertex] using hj₀
          · simpa [τ, v₁, pureVertex] using hj₀)
      have hres := hinj hτ_eq
      rwa [hσ_e] at hres
    · let τ : Simplex N' 1 := edgeSimplex v₁ v₀ hv_gt
      have hτ_eq : bivLerayPull1 hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 a_coch) τ =
          bivLerayPull1 hk_seg gens hgens J hJ hspan n z.1 τ := by
        rw [hcomm_a, ← hb, cechDiff_apply_eq M_biv 0, cechDiff_apply_eq M_biv 0]
        refine Finset.sum_congr rfl fun k _ => ?_
        fin_cases k
        · dsimp only
          have hfeq : bivLerayPull0 hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨0, by decide⟩) = b (face τ ⟨0, by decide⟩) := by
            rw [show face τ ⟨0, by decide⟩ = vertexSimplex v₀ from face_edgeSimplex_zero v₁ v₀ hv_gt]
            exact hpull_eq_b (σ 0)
          rw [hfeq]
        · dsimp only
          have hfeq : bivLerayPull0 hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨1, by decide⟩) = b (face τ ⟨1, by decide⟩) := by
            rw [show face τ ⟨1, by decide⟩ = vertexSimplex v₁ from face_edgeSimplex_one v₁ v₀ hv_gt]
            exact hpull_eq_b (σ 1)
          rw [hfeq]
      dsimp only [bivLerayPull1, LinearMap.coe_mk, AddHom.coe_mk] at hτ_eq
      have hp0 : projVertex hk_seg (τ 0) = σ 1 := projVertex_pureVertex hk_seg (σ 1) j₀
      have hp1 : projVertex hk_seg (τ 1) = σ 0 := projVertex_pureVertex hk_seg (σ 0) j₀
      have hnot : ¬ projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by
        rw [hp0, hp1]; exact not_lt.mpr (le_of_lt hltσ)
      have hgt_τ : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) := by
        rw [hp0, hp1]; exact hltσ
      simp only [hnot, hgt_τ, ↓reduceDIte, neg_inj] at hτ_eq
      have hσ_e : edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) hgt_τ = σ := by
        ext k; fin_cases k <;> simp [hp0, hp1]
      have hinj := bivPullLoc_injective hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) hgt_τ)
        (range_pair_eq_edgeSimplex _ _ _ hgt_τ (Or.inr ⟨rfl, rfl⟩))
        (fun l => by
          fin_cases l
          · simpa [τ, v₁, pureVertex] using hj₀
          · simpa [τ, v₀, pureVertex] using hj₀)
      have hres := hinj hτ_eq
      rwa [hσ_e] at hres

end BivLerayEdgeInjectionProof

/-! ### Section 5: Saturation Invariance of Čech Cohomology (`bihomSliceModule_sat_cechH_equiv`) -/

section SatCechEquiv

/-- **Saturation Invariance of Čech Cohomology (`bihomSliceModule_sat_cechH_equiv`):**
For any bihomogeneous ideal `I_bihom ⊆ BihomRing N M`, Segre weight `k_seg`, bidegree `(p, q)`,
and cohomological degree `i`, replacing `I_bihom` by its weighted-Segre saturation
`bihomSatIdeal k_seg I_bihom` induces a `ℂ`-linear equivalence on `CechH i`. -/
def bihomSliceModule_sat_cechH_equiv {N M : ℕ}
    (I_bihom : Ideal (BihomRing N M)) (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg : ℕ) (p q : ℤ) (i : ℕ) :
    CechH i (bihomSliceModule I_bihom hI k_seg p q) ≃ₗ[ℂ]
      CechH i (bihomSliceModule (bihomSatIdeal k_seg I_bihom)
        (bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI) k_seg p q) := by
  let I_sat := bihomSatIdeal k_seg I_bihom
  let hI_sat := bihomSatIdeal_isBihomogeneousIdeal k_seg I_bihom hI
  let M₁ := bihomSliceModule I_bihom hI k_seg p q
  let M₂ := bihomSliceModule I_sat hI_sat k_seg p q
  let π : GradedSHom M₁ M₂ := {
    toLinearMap := {
      toFun := fun x =>
        ⟨Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1, fun d₁ d₂ hne => by
          rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
          have hne' : bihomQuotProj I_bihom hI d₁ d₂ x.1 ≠ 0 := by
            intro h0
            rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
            rw [← hG] at hne
            change bihomQuotProj I_sat hI_sat d₁ d₂ (Ideal.Quotient.mk I_sat G) ≠ 0 at hne
            rw [bihomQuotProj_mk] at hne
            exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (le_bihomSatIdeal k_seg I_bihom h0))
          exact x.2 d₁ d₂ hne'⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun P x => by
        apply Subtype.ext
        rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
        change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
            (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg P) * x.1) =
          Ideal.Quotient.mk I_sat (weightedSegreEmb N M k_seg P) *
            Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1
        rw [← hG, ← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul]
    }
    map_piece := fun n {x} hx => by
      change Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom) x.1 ∈
        bihomQuotPiece I_sat hI_sat (p + n * (k_seg : ℤ)) (q + n)
      refine ⟨fun h => ?_, fun h => by rw [hx.2 h, map_zero]⟩
      rcases Ideal.Quotient.mk_surjective x.1 with ⟨G, hG⟩
      have hproj := hx.1 h
      rw [← hG, bihomQuotProj_mk] at hproj
      have hdiff : bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G ∈ I_bihom :=
        (Ideal.Quotient.eq).mp hproj
      rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
      exact (Ideal.Quotient.eq).mpr (le_bihomSatIdeal k_seg I_bihom hdiff)
  }
  have hπ_surj : Function.Surjective π := by
    intro y
    have hpiece : ∀ n : ℤ, ∃ x, π x = M₂.proj n y := by
      intro n
      by_cases h : 0 ≤ p + n * (k_seg : ℤ) ∧ 0 ≤ q + n
      · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
        let Gc := bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G
        refine ⟨⟨Ideal.Quotient.mk I_bihom Gc, fun d₁ d₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · exact ⟨n, by omega, by omega⟩
          · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q := y
        change Ideal.Quotient.mk I_sat Gc = (bihomSliceProjFun I_sat hI_sat k_seg p q n y').1
        rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd h hn), ← hG, bihomQuotProj_mk]
      · refine ⟨0, Subtype.ext ?_⟩
        let y' : bihomSliceSubmodule I_sat hI_sat k_seg p q := y
        change (0 : BihomRing N M ⧸ I_sat) = (bihomSliceProjFun I_sat hI_sat k_seg p q n y').1
        rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    choose f hf using hpiece
    refine ⟨∑ n ∈ (M₂.proj_support y).toFinset, f n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M₂.sum_proj y (M₂.proj_support y).toFinset
      (fun _ hn => (M₂.proj_support y).mem_toFinset.mpr hn)]
    refine Finset.sum_congr rfl fun n _ => hf n
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim N M k_seg) s),
      Function.Bijective (LocDegZero.map π σ) := by
    intro s σ
    refine ⟨?_, locDegZero_map_surjective π hπ_surj σ⟩
    intro x y hxy
    have hzero : LocDegZero.map π σ (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    rcases (x - y).prop with ⟨k, m, hm_piece, hval⟩
    have hmap_val : LocDegZero.mapLoc π σ (x - y).val = 0 := congrArg LocDegZero.val hzero
    rw [hval, LocDegZero.mapLoc_mk] at hmap_val
    have hmk0 : LocalizedModule.mk (π m) (simplexPow ℂ σ k) =
        (LocalizedModule.mk 0 1 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M₂.carrier) := by
      simpa using hmap_val
    rw [LocalizedModule.mk_eq] at hmk0
    rcases hmk0 with ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩
    simp only [smul_zero, one_smul] at ht
    have hpow_mem : Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
        ((simplexProd ℂ σ) ^ t • m).1 = 0 := by
      have h1 : (π ((simplexProd ℂ σ) ^ t • m)).1 = 0 := by
        rw [map_smul]
        exact congrArg Subtype.val ht
      exact h1
    rcases Ideal.Quotient.mk_surjective m.1 with ⟨G, hG⟩
    have hG_sat : (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G ∈ I_sat := by
      have h1 : Ideal.Quotient.factor (le_bihomSatIdeal k_seg I_bihom)
          (Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg ((simplexProd ℂ σ) ^ t)) *
            Ideal.Quotient.mk I_bihom G) = 0 := by
        rw [hG]; exact hpow_mem
      rw [← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, map_pow] at h1
      exact h1
    rcases hG_sat with ⟨r, hr⟩
    have hprod_div : ∃ Q : PolyRing ℂ (weightedSegreDim N M k_seg),
        simplexProd ℂ σ = MvPolynomial.X (σ 0) * Q := by
      refine ⟨∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ j), ?_⟩
      unfold simplexProd
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (s + 1) => (MvPolynomial.X (σ j) : PolyRing ℂ _))
        (Finset.mem_univ 0)]
    rcases hprod_div with ⟨Q, hQ⟩
    have hkill : (simplexProd ℂ σ) ^ (r + t) • m = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk I_bihom (weightedSegreEmb N M k_seg ((simplexProd ℂ σ) ^ (r + t))) * m.1 = 0
      rw [← hG, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_add, map_mul, map_pow, map_pow]
      have heq : (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ r *
          (weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G =
          (weightedSegreEmb N M k_seg Q) ^ r *
            ((weightedSegreEmb N M k_seg (MvPolynomial.X (σ 0))) ^ r *
              ((weightedSegreEmb N M k_seg (simplexProd ℂ σ)) ^ t * G)) := by
        rw [hQ, map_mul, mul_pow]; ring
      rw [heq]
      exact I_bihom.mul_mem_left _ (hr (σ 0))
    apply LocDegZero.ext
    rw [hval]
    change LocalizedModule.mk m (simplexPow ℂ σ k) = (0 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) M₁.carrier)
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd ℂ σ))]
    rw [LocalizedModule.mk_eq]
    exact ⟨simplexPow ℂ σ (r + t), by simp [simplexPow]; exact hkill⟩
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap π s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map π σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  have hH_bij : Function.Bijective (cechHMap π i) := by
    cases i with
    | zero =>
      constructor
      · intro x y hxy
        exact Subtype.ext ((hcm_bij 0).1 (congrArg Subtype.val hxy))
      · intro y
        rcases (hcm_bij 0).2 y.1 with ⟨c, hc⟩
        have hcoc : cechDiff M₁ 0 c = 0 := by
          apply (hcm_bij 1).1
          rw [cechMap_cechDiff, hc, y.2, map_zero]
        exact ⟨⟨c, hcoc⟩, Subtype.ext hc⟩
    | succ q' =>
      constructor
      · intro x y hxy
        induction x using cechH_succ_ind with
        | h cx =>
        induction y using cechH_succ_ind with
        | h cy =>
        rw [cechHMap_succ_mk, cechHMap_succ_mk, cechHMk_eq_mk] at hxy
        rw [cechHMk_eq_mk]
        rcases hxy with ⟨b, hb⟩
        rcases (hcm_bij q').2 b with ⟨a, ha⟩
        refine ⟨a, (hcm_bij (q' + 1)).1 ?_⟩
        rw [cechMap_cechDiff, ha, hb, map_sub]
        rfl
      · intro y
        induction y using cechH_succ_ind with
        | h cy =>
        rcases (hcm_bij (q' + 1)).2 cy.1 with ⟨c, hc⟩
        have hcoc : cechDiff M₁ (q' + 1) c = 0 := by
          apply (hcm_bij (q' + 2)).1
          rw [cechMap_cechDiff, hc, cy.2, map_zero]
        exact ⟨cechHMk ⟨c, hcoc⟩, by rw [cechHMap_succ_mk]; congr 1; exact Subtype.ext hc⟩
  exact LinearEquiv.ofBijective (cechHMap π i) hH_bij

end SatCechEquiv

/-! ### Section 6: Zero-Circularity Transfer Theorem (`jet_surjectivity_of_bivariate_H1_zero`) -/

section ZeroCircularityTransfer

open EllipticLog.FormalToUnifEquiv

/-- **Zero-Circularity Transfer Theorem (`jet_surjectivity_of_bivariate_H1_zero`):**
Given a projective model `M` at exact pole radius `R` (with `Function.Surjective M.phi`),
equal-degree homogeneous generators `gens` of `idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen`
(with at least one nonzero generator), and Segre weight `k_seg ≥ 1`:
if `CechH 1 (bihomSliceModule (bihomSatIdeal k_seg (reesBlowupIdeal gens)) _ k_seg (n * (1 - k₀_gen)) n)`
vanishes for all sufficiently large `n ≥ n₀`, then `ev_formal n` is **surjective** at **EXACT scale
`n * R`** for all sufficiently large `n ≥ n₁` (with NO `k_seg + k₀_gen` multiplication, NO `hrr`,
and NO `hJpow`)! -/
theorem jet_surjectivity_of_bivariate_H1_zero
    {m k_seg k₀_gen M_gen : ℕ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    (hk_seg : 1 ≤ k_seg)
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
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (hH1_biv : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule
        (bihomSatIdeal k_seg (reesBlowupIdeal gens))
        (bihomSatIdeal_isBihomogeneousIdeal k_seg (reesBlowupIdeal gens)
          (isBihomogeneousIdeal_reesBlowupIdeal gens hgens))
        k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))))
    (ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R))
      (lam : Λ),
      ev_formal n s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, Function.Surjective (ev_formal n) := by
  let J₁ := concreteCentreIdeal M P d₀ d_aff g 1
  have hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J₁ :=
    concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1
  let J_tr := idealTrunc J₁ k₀_gen
  have hJ_tr : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J_tr :=
    idealTrunc_isGradedSubmodule J₁ hJ₁ k₀_gen
  -- Step 1: Unconditional Ratliff–Rush stabilization threshold for `J_tr`
  rcases exists_ratliff_rush_threshold gens hspan hgen_ne with ⟨n_rr, hn_rr⟩
  rcases hH1_biv with ⟨n₀, hn₀⟩
  refine ⟨max n₀ n_rr, fun n hn => ?_⟩
  have hn_van : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_rr' : n_rr ≤ n := le_trans (le_max_right _ _) hn
  -- Step 2: Transfer `H¹` vanishing from `bihomSatIdeal k_seg (reesBlowupIdeal gens)` to `reesBlowupIdeal gens`
  have hH1_sat : Subsingleton (CechH 1 (bihomSliceModule
      (bihomSatIdeal k_seg (reesBlowupIdeal gens))
      (bihomSatIdeal_isBihomogeneousIdeal k_seg (reesBlowupIdeal gens)
        (isBihomogeneousIdeal_reesBlowupIdeal gens hgens))
      k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) := hn₀ n hn_van
  let e_sat := bihomSliceModule_sat_cechH_equiv (reesBlowupIdeal gens)
    (isBihomogeneousIdeal_reesBlowupIdeal gens hgens) k_seg
    ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ) 1
  have hH1_unsat : Subsingleton (CechH 1 (bihomSliceModule
      (reesBlowupIdeal gens) (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
      k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) :=
    ⟨fun a b => e_sat.injective (@Subsingleton.elim _ hH1_sat _ _)⟩
  -- Step 3: Bivariate Leray edge-1 injection at exact twist `n`
  have hedge_inj := bivariate_leray_edge1_injective hk_seg gens hgens J_tr hJ_tr
    hspan hgen_ne n (hn_rr n hn_rr')
  have hH1_rees : Subsingleton
      (CechH 1 (GradedSModule.twist (reesPieceGradedModule J_tr hJ_tr n) (n : ℤ))) :=
    ⟨fun a b => hedge_inj (@Subsingleton.elim _ hH1_unsat _ _)⟩
  -- Step 4: Rees-piece to `J_tr ^ n` transfer at exact twist `n`
  have hH1_tr : Subsingleton
      (CechH 1 (GradedSModule.twist (gradedIdealPow J_tr hJ_tr n) (n : ℤ))) :=
    blowup_cech_H1_subsingleton_twist J_tr hJ_tr n (n : ℤ) hH1_rees
  -- Step 5: Exact Čech `H¹` transfer from `J_tr ^ n = idealTrunc J₁ k₀_gen ^ n` to `J₁ ^ n`
  have hH1_pow : Subsingleton
      (CechH 1 (GradedSModule.twist
        (gradedSubmodule (GradedSModule.polyModule ℂ M.N) (J₁ ^ n)
          (isGradedSubmodule_pow _ hJ₁ n))
        (n : ℤ))) :=
    cechH1_subsingleton_of_idealTrunc_pow J₁ hJ₁ k₀_gen n (n : ℤ) hH1_tr
  -- Step 6: Surjectivity of `ev_formal n` at exact scale `n * R`
  let e_reparam : (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ) ≃
      (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ) :=
    Equiv.ofBijective (piReparamWeightedJet (0 : ℤ) (0 : ℤ) v hv0 ((n : ℝ) * R))
      (piReparamWeightedJet_bijective (0 : ℤ) (0 : ℤ) v hv0 ((n : ℝ) * R))
  let ev_unif : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
      (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ) :=
    fun s => e_reparam.symm (ev_formal n s)
  have hsurj := concrete_jet_surjectivity_of_H1_J1_pow_zero_twist
    (A_int := 0) (B_int := 0) hw₀ hw hR M hphi P hP hy₀ d₀ d_aff g hg
    v hv hv0 d_all hd0 hds hd_all n n rfl hH1_pow ev_unif (ev_formal n)
    (hev_formal n) (fun s => (e_reparam.apply_symm_apply (ev_formal n s)).symm)
  exact hsurj.2

/-- Canonical specialization of `jet_surjectivity_of_bivariate_H1_zero` to
`ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR` requiring only `3 * w₀ ≤ R` and
`∀ i, w i ≤ R` (NO `k_seg + k₀_gen` factor). -/
theorem canonical_jet_surjectivity_of_bivariate_H1_zero
    {m k_seg k₀_gen M_gen : ℕ} {A_c B_c : ℂ} {Λ : Type*} [Fintype Λ]
    (hk_seg : 1 ≤ k_seg)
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
    (gens : Fin (M_gen + 1) →
      PolyRing ℂ (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR).N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal
        (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
        P d₀ d_aff g 1) k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (hH1_biv : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule
        (bihomSatIdeal k_seg (reesBlowupIdeal gens))
        (bihomSatIdeal_isBihomogeneousIdeal k_seg (reesBlowupIdeal gens)
          (isBihomogeneousIdeal_reesBlowupIdeal gens hgens))
        k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))))
    (ev_formal : ∀ n : ℕ,
      polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R) →
        (Λ → WeightedJetIdx v ((n : ℝ) * R) → ℂ))
    (hev_formal : ∀ (n : ℕ) (s : polarSectionSubmodule A_c B_c w₀ hw₀.le w ((n : ℝ) * R))
      (lam : Λ),
      ev_formal n s lam =
        centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
          (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
            (d_all lam) (hd0 lam) (hds lam) n
            (Ideal.Quotient.mk
              (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) s.1))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, Function.Surjective (ev_formal n) :=
  jet_surjectivity_of_bivariate_H1_zero hk_seg hw₀ hw hR
    (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR)
    (ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw)
    P hP hy₀ d₀ d_aff g hg v hv hv0 d_all hd0 hds hd_all
    gens hgens hspan hgen_ne hH1_biv ev_formal hev_formal

end ZeroCircularityTransfer

end EllipticLog.BivariateLerayEdge
