import EllipticLog.BivariateAmplenessClosure
import EllipticLog.BivariateCurveNefBridge
import EllipticLog.BivariateNakaiVanishing
import EllipticLog.BlowupAmplenessBridge

/-!
# Combined Induction Closure for Bivariate Nakai–Moishezon `H¹` Vanishing

This module implements Section 5 (`CombinedInductionClosure`) parameterized by an arbitrary
saturated upward-closed root ideal `I_root` (`MemBlowupBihom gens k_seg I_root`), so that it
applies uniformly to both the ambient blow-up `bihomSatIdeal k_seg (reesBlowupIdeal gens)` and
any embedded subvariety blow-up `I_sub = bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map xEmbed J)`.

Main results (strictly on top of Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):
1. `bihom_bpf_mul_segre`: adding any nonnegative multiple of the weighted Segre polarization
   `(k_seg, 1)` preserves basepoint-freeness on `BihomPoint I`.
2. `dim_zero_bpf_general`: every saturated 0-dimensional bihomogeneous ideal is basepoint-free
   at arbitrary bidegree `(p, q) : ℤ × ℤ`.
3. `bivariate_combined_induction`: simultaneous strong induction on `d = projDim (comap I_bihom)`
   for all `I_bihom` with `MemBlowupBihom gens k_seg I_bihom`, `I_root ≤ I_bihom`, and
   `projDim (comap I_bihom) ≤ d`, proving (a) Snapper–Kleiman nefness, (b) basepoint-freeness
   for all `(α, β) ∈ InAmpleCone`, and (c) shift-arbitrary higher Čech vanishing for all
   `(α, β) ∈ InAmpleCone`, using ONLY `hcurve_horiz` on **prime** 1-dimensional ideals
   `I_bihom ≥ I_root`.
4. `bivariate_nakai_H1_vanishing_of_root`: eventual `H¹` vanishing of
   `O(n(1 - k₀_gen), n) = O(n(A - E))` on `I_root`.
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
open EllipticLog.BivariateCurveNefBridge
open EllipticLog.BivariateAmplenessClosure

namespace EllipticLog.BivariateCombinedInduction

section CombinedInductionClosure

variable {N M_gen : ℕ}

/-! ### Section 5A: Global Sections from Bihomogeneous Polynomials, Segre Twist BPF, and Dim-0 BPF -/

/-- A bihomogeneous polynomial `F` of bidegree `(a, b) : ℕ × ℕ` defines a canonical global
Čech 0-cocycle in `CechH 0 (bihomSliceModule I hI k_seg a b)`. -/
def bihomPolyToCechH0 {k_seg a b : ℕ}
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F a b) :
    CechH 0 (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)) :=
  let mF : (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)).carrier :=
    ⟨Ideal.Quotient.mk I F, fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hF] at hne
      split_ifs at hne with heq
      · exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
      · exact absurd (map_zero _) hne⟩
  have hmF_piece : mF ∈ (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)).piece 0 := by
    change Ideal.Quotient.mk I F ∈ bihomQuotPiece I hI ((a : ℤ) + 0 * (k_seg : ℤ)) ((b : ℤ) + 0)
    simpa using mk_mem_bihomQuotPiece (I := I) (hI := hI) hF
  ⟨fun σ => ⟨LocalizedModule.mk mF (simplexPow ℂ σ 0), ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩, by
    funext τ
    change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) •
      LocDegZero.resMap (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)) τ j
        ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ j) 0), ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    have hres_eq :
        LocDegZero.resMap (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)) τ 0
          ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ 0) 0),
            ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩ =
        LocDegZero.resMap (bihomSliceModule I hI k_seg (a : ℤ) (b : ℤ)) τ 1
          ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ 1) 0),
            ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩ := by
      apply LocDegZero.ext
      change LocDegZero.resLoc _ τ 0 (LocalizedModule.mk mF (simplexPow ℂ (face τ 0) 0)) =
        LocDegZero.resLoc _ τ 1 (LocalizedModule.mk mF (simplexPow ℂ (face τ 1) 0))
      rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk]
      simp
    rw [hres_eq, add_neg_cancel]⟩

lemma bihomCechH0Eval_bihomPolyToCechH0 {k_seg a b : ℕ}
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F a b) (xy : BihomPoint I) :
    bihomCechH0Eval I hI k_seg (a : ℤ) (b : ℤ) (bihomPolyToCechH0 I hI F hF) xy =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F := by
  let h := bihomPoint_exists_segre_ne_zero k_seg xy
  change bihomLocEvalAt hI k_seg (a : ℤ) (b : ℤ) xy h.choose h.choose_spec
    ((bihomPolyToCechH0 I hI F hF).1 (vertexSimplex h.choose)) = _
  rw [bihomLocEvalAt_mk hI k_seg (a : ℤ) (b : ℤ) xy h.choose h.choose_spec _ 0 _ F rfl rfl]
  simp

/-- **Segre Twist Preservation of Basepoint-Freeness (`bihom_bpf_mul_segre`):**
If `(p, q)` is basepoint-free on `BihomPoint I`, then `(p + r * k_seg, q + r)` is also
basepoint-free on `BihomPoint I` for every `r : ℕ`. -/
theorem bihom_bpf_mul_segre {k_seg : ℕ}
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I)
    (p q : ℤ) (r : ℕ)
    (hbpf : ∀ xy : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg p q),
        bihomCechH0Eval I hI k_seg p q c xy ≠ 0) :
    ∀ xy : BihomPoint I,
      ∃ c : CechH 0 (bihomSliceModule I hI k_seg (p + (r : ℤ) * (k_seg : ℤ)) (q + (r : ℤ))),
        bihomCechH0Eval I hI k_seg (p + (r : ℤ) * (k_seg : ℤ)) (q + (r : ℤ)) c xy ≠ 0 := by
  intro xy
  rcases hbpf xy with ⟨c, hc⟩
  rcases bihomPoint_exists_segre_ne_zero k_seg xy with ⟨ν, hν⟩
  let U : BihomRing N M_gen := (weightedSegreEmb N M_gen k_seg (MvPolynomial.X ν)) ^ r
  have hU_bihom : IsBihomogeneous U (r * k_seg) r := by
    have h1 := weightedSegreEmb_isBihomogeneous (N := N) (M_gen := M_gen) (k_seg := k_seg)
      (MvPolynomial.isHomogeneous_X ℂ ν)
    simpa [U, Nat.one_mul, Nat.mul_one] using h1.pow r
  let cU : CechH 0 (bihomSliceModule I hI k_seg ((r * k_seg : ℕ) : ℤ) (r : ℤ)) :=
    bihomPolyToCechH0 I hI U hU_bihom
  have hcU_ne : bihomCechH0Eval I hI k_seg ((r * k_seg : ℕ) : ℤ) (r : ℤ) cU xy ≠ 0 := by
    rw [bihomCechH0Eval_bihomPolyToCechH0]
    dsimp only [U]
    rw [map_pow]
    exact pow_ne_zero r hν
  have hp_eq : p + ((r * k_seg : ℕ) : ℤ) = p + (r : ℤ) * (k_seg : ℤ) := by push_cast; ring
  have hcast : ∀ (p' : ℤ) (hp : p + ((r * k_seg : ℕ) : ℤ) = p'),
      ∃ c' : CechH 0 (bihomSliceModule I hI k_seg p' (q + (r : ℤ))),
        bihomCechH0Eval I hI k_seg p' (q + (r : ℤ)) c' xy ≠ 0 := by
    rintro _ rfl
    refine ⟨bihomCechH0Mul hI k_seg p q ((r * k_seg : ℕ) : ℤ) (r : ℤ) c cU, ?_⟩
    rw [bihomCechH0Eval_mul]
    exact mul_ne_zero hc hcU_ne
  exact hcast _ hp_eq

/-- **General Zero-Dimensional Basepoint-Freeness (`dim_zero_bpf_general`):**
For any saturated 0-dimensional bihomogeneous ideal `I_bihom` (`comap I_bihom ≠ ⊤`) and any
bidegree `(p, q) : ℤ × ℤ`, there is a global section nonvanishing at every point of `BihomPoint I_bihom`. -/
theorem dim_zero_bpf_general {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hSat : bihomSatIdeal k_seg I_bihom = I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0)
    (p q : ℤ) :
    ∀ xy : BihomPoint I_bihom,
      ∃ c : CechH 0 (bihomSliceModule I_bihom hI k_seg p q),
        bihomCechH0Eval I_bihom hI k_seg p q c xy ≠ 0 := by
  rcases dim_zero_exists_nzd_sat_top hk_seg I_bihom hI hSat hProper hdim0 with
    ⟨L_X, L_Y, hLX_bihom, hLY_bihom, hLX_nzd, hLY_nzd, hLX_top, hLY_top⟩
  have hne_of_sat_top : ∀ (F : BihomRing N M_gen),
      bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) = ⊤ →
      ∀ xy : BihomPoint I_bihom, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F ≠ 0 := by
    intro F htop xy hF0
    have h1 : (1 : BihomRing N M_gen) ∈ bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) := by
      rw [htop]; trivial
    rcases h1 with ⟨t, ht⟩
    rcases bihomPoint_exists_segre_ne_zero k_seg xy with ⟨ν, hν⟩
    have hmem := ht ν
    rw [mul_one] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨G₁, hG₁, G₂, hG₂, hsum⟩
    rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
    have hev := congrArg (MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2)) hsum
    rw [map_add, map_mul, xy.2.2.2 G₁ hG₁, hF0, zero_mul, add_zero, map_pow] at hev
    exact pow_ne_zero t hν hev.symm
  have hLX_ne : ∀ xy : BihomPoint I_bihom, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_X ≠ 0 :=
    hne_of_sat_top L_X hLX_top
  have hLY_ne : ∀ xy : BihomPoint I_bihom, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_Y ≠ 0 :=
    hne_of_sat_top L_Y hLY_top
  -- Helper: nonvanishing everywhere at `(a, b)` can be shifted by `(±1, 0)` and `(0, ±1)`.
  let Good (a b : ℤ) : Prop :=
    ∃ c : CechH 0 (bihomSliceModule I_bihom hI k_seg a b),
      ∀ xy : BihomPoint I_bihom, bihomCechH0Eval I_bihom hI k_seg a b c xy ≠ 0
  have h00 : Good 0 0 := by
    have h1_bihom : IsBihomogeneous (1 : BihomRing N M_gen) 0 0 := by
      intro m hm
      have hm0 : m = 0 := by
        by_contra hne
        exact hm (by simp [MvPolynomial.coeff_one, Ne.symm hne])
      subst hm0
      exact ⟨by simp [xDeg], by simp [yDeg]⟩
    refine ⟨bihomPolyToCechH0 I_bihom hI 1 h1_bihom, fun xy => ?_⟩
    have hev := bihomCechH0Eval_bihomPolyToCechH0 (k_seg := k_seg) I_bihom hI 1 h1_bihom xy
    rw [map_one] at hev
    simpa only [Nat.cast_zero] using (hev.symm ▸ (one_ne_zero : (1 : ℂ) ≠ 0))
  have hstep_X_pos : ∀ a b, Good a b → Good (a + 1) b := by
    intro a b ⟨c, hc⟩
    have heq1 : (a + 1) - ((1 : ℕ) : ℤ) = a := by omega
    have heq2 : b - ((0 : ℕ) : ℤ) = b := by omega
    have hgo : ∀ (p₁ q₁ : ℤ) (hp₁ : (a + 1) - ((1 : ℕ) : ℤ) = p₁) (hq₁ : b - ((0 : ℕ) : ℤ) = q₁),
        (∃ c₀ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁),
          ∀ xy, bihomCechH0Eval I_bihom hI k_seg p₁ q₁ c₀ xy ≠ 0) →
        Good (a + 1) b := by
      rintro _ _ rfl rfl ⟨c₀, hc₀⟩
      refine ⟨cechHMap (bihomMulF I_bihom hI k_seg 1 0 L_X hLX_bihom (a + 1) b) 0 c₀, fun xy => ?_⟩
      rw [bihomCechH0Eval_bihomMulF]
      exact mul_ne_zero (hLX_ne xy) (hc₀ xy)
    exact hgo a b heq1 heq2 ⟨c, hc⟩
  have hstep_X_neg : ∀ a b, Good a b → Good (a - 1) b := by
    intro a b ⟨c, hc⟩
    have hbij := bihomMulF_cechHMap_bijective k_seg 1 0 I_bihom hI L_X hLX_bihom hLX_nzd hLX_top a b 0
    rcases hbij.2 c with ⟨c_new, hc_new⟩
    have harg1 : a - ((1 : ℕ) : ℤ) = a - 1 := by omega
    have harg2 : b - ((0 : ℕ) : ℤ) = b := by omega
    have hgo : ∀ (p₁ q₁ : ℤ) (hp₁ : p₁ = a - 1) (hq₁ : q₁ = b)
        (c₀ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁)),
        (∀ xy, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_X *
            bihomCechH0Eval I_bihom hI k_seg p₁ q₁ c₀ xy ≠ 0) →
        Good (a - 1) b := by
      rintro _ _ rfl rfl c₀ hc₀
      exact ⟨c₀, fun xy h0 => hc₀ xy (by rw [h0, mul_zero])⟩
    exact hgo _ _ harg1 harg2 c_new (fun xy => by
      rw [← bihomCechH0Eval_bihomMulF I_bihom hI k_seg 1 0 L_X hLX_bihom a b c_new xy, hc_new]
      exact hc xy)
  have hstep_Y_pos : ∀ a b, Good a b → Good a (b + 1) := by
    intro a b ⟨c, hc⟩
    have heq1 : a - ((0 : ℕ) : ℤ) = a := by omega
    have heq2 : (b + 1) - ((1 : ℕ) : ℤ) = b := by omega
    have hgo : ∀ (p₁ q₁ : ℤ) (hp₁ : a - ((0 : ℕ) : ℤ) = p₁) (hq₁ : (b + 1) - ((1 : ℕ) : ℤ) = q₁),
        (∃ c₀ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁),
          ∀ xy, bihomCechH0Eval I_bihom hI k_seg p₁ q₁ c₀ xy ≠ 0) →
        Good a (b + 1) := by
      rintro _ _ rfl rfl ⟨c₀, hc₀⟩
      refine ⟨cechHMap (bihomMulF I_bihom hI k_seg 0 1 L_Y hLY_bihom a (b + 1)) 0 c₀, fun xy => ?_⟩
      rw [bihomCechH0Eval_bihomMulF]
      exact mul_ne_zero (hLY_ne xy) (hc₀ xy)
    exact hgo a b heq1 heq2 ⟨c, hc⟩
  have hstep_Y_neg : ∀ a b, Good a b → Good a (b - 1) := by
    intro a b ⟨c, hc⟩
    have hbij := bihomMulF_cechHMap_bijective k_seg 0 1 I_bihom hI L_Y hLY_bihom hLY_nzd hLY_top a b 0
    rcases hbij.2 c with ⟨c_new, hc_new⟩
    have harg1 : a - ((0 : ℕ) : ℤ) = a := by omega
    have harg2 : b - ((1 : ℕ) : ℤ) = b - 1 := by omega
    have hgo : ∀ (p₁ q₁ : ℤ) (hp₁ : p₁ = a) (hq₁ : q₁ = b - 1)
        (c₀ : CechH 0 (bihomSliceModule I_bihom hI k_seg p₁ q₁)),
        (∀ xy, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) L_Y *
            bihomCechH0Eval I_bihom hI k_seg p₁ q₁ c₀ xy ≠ 0) →
        Good a (b - 1) := by
      rintro _ _ rfl rfl c₀ hc₀
      exact ⟨c₀, fun xy h0 => hc₀ xy (by rw [h0, mul_zero])⟩
    exact hgo _ _ harg1 harg2 c_new (fun xy => by
      rw [← bihomCechH0Eval_bihomMulF I_bihom hI k_seg 0 1 L_Y hLY_bihom a b c_new xy, hc_new]
      exact hc xy)
  have hGood_p0 : Good p 0 := by
    induction p using Int.induction_on with
    | zero => exact h00
    | succ k ih => exact hstep_X_pos (k : ℤ) 0 ih
    | pred k ih => exact hstep_X_neg (-(k : ℤ)) 0 ih
  have hGood_pq : Good p q := by
    induction q using Int.induction_on with
    | zero => exact hGood_p0
    | succ k ih => exact hstep_Y_pos p (k : ℤ) ih
    | pred k ih => exact hstep_Y_neg p (-(k : ℤ)) ih
  rcases hGood_pq with ⟨c, hc⟩
  exact fun xy => ⟨c, hc xy⟩

/-! ### Section 5B: Upward-Closed Hyperplane Step & Nonzero Section Extraction Helpers -/

/-- Wrapper around `bihom_hyperplane_ample` that also records `I_bihom ≤ J_sat` so that
`I_root ≤ I_bihom` is automatically inherited by `J_sat`. -/
private lemma bihom_geom_hyperplane_ample_step_ge {k_seg d' : ℕ} (hk_seg : 1 ≤ k_seg) (hd' : 1 ≤ d')
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1) :
    ∃ (m' : ℕ) (J_sat : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_sat),
      1 ≤ m' ∧
      I_bihom ≤ J_sat ∧
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat) = d' ∧
      ∀ a b : ℤ,
        bihomEulerChar hk_seg J_sat hJMem.1 a (-b) =
          bihomEulerChar hk_seg I_bihom hMem.1 a (-b) -
            bihomEulerChar hk_seg I_bihom hMem.1 (a - (m' : ℤ) * (k_seg : ℤ)) (-(b + (m' : ℤ))) := by
  rcases bihom_hyperplane_ample hk_seg hd' I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim with
    ⟨m', s, hs_hom, hm', hJ0_bihom, hcomap0, hdim0, hshift0⟩
  let J_sat := bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {weightedSegreEmb N M_gen k_seg s})
  have hI_le_J : I_bihom ≤ J_sat := le_trans le_sup_left (le_bihomSatIdeal k_seg _)
  have hJ_comap : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat =
      satIdeal (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) := by
    rw [comap_bihomSatIdeal_eq_satIdeal, hcomap0]
  have hJ0_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ (weightedSegreDim N M_gen k_seg))
      (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) :=
    hcomap0 ▸ isGradedSubmodule_comap_weightedSegreEmb _ hJ0_bihom k_seg
  have hJ0_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s} ≠ ⊤ := by
    intro htop
    have hle : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s} ≤
        irrelIdeal (weightedSegreDim N M_gen k_seg) :=
      sup_le (homogeneous_le_irrelIdeal
          (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg) hMem.2.2.2)
        ((Ideal.span_singleton_le_iff_mem _).mpr (isHomogeneous_mem_irrelIdeal hm' hs_hom))
    exact (irrelIdeal_isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  have hJ0_hpos : 1 ≤ (irrelQuotIdeal
      (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height := by
    by_contra hlt
    push Not at hlt
    have h0 : (irrelQuotIdeal
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height = 0 := by
      cases hh : (irrelQuotIdeal
          (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s})).height with
      | top => rw [hh] at hlt; simp at hlt
      | coe n =>
        rw [hh] at hlt
        have hn : n = 0 := by
          have : (n : ℕ∞) < 1 := hlt
          norm_cast at this
          omega
        subst hn; rfl
    have hdim_zero : projDim
        (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ⊔ Ideal.span {s}) = 0 := by
      unfold projDim; rw [h0]; simp
    omega
  have hJ_dim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat) = d' :=
    (congrArg projDim hJ_comap).trans ((projDim_satIdeal hJ0_hom hJ0_proper hJ0_hpos).trans hdim0)
  have hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_sat ≠ ⊤ := by
    intro htop
    have h0 : projDim (⊤ : Ideal (PolyRing ℂ (weightedSegreDim N M_gen k_seg))) = 0 := by
      unfold projDim
      have : Subsingleton (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ (⊤ : Ideal _)) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      simp
    rw [htop, h0] at hJ_dim
    omega
  have hJMem : MemBlowupBihom gens k_seg J_sat :=
    memBlowupBihom_closed_sat_hyp hMem s hs_hom hJ_proper
  refine ⟨m', J_sat, hJMem, hm', hI_le_J, hJ_dim, fun a b => ?_⟩
  rw [bihomEulerChar_bihomSatIdeal_eq hk_seg _ hJ0_bihom a (-b), hshift0 a b]

/-- Helper: if `Q.totalDegree < d`, then `snapperKleimanCoeffs d Q = 0`. -/
private lemma snapperKleimanCoeffs_eq_zero_of_totalDegree_lt {d : ℕ}
    (Q : MvPolynomial (Fin 2) ℚ) (hlt : Q.totalDegree < d) :
    snapperKleimanCoeffs d Q = 0 := by
  funext j
  simp only [snapperKleimanCoeffs, Pi.zero_apply]
  have hc0 : Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hle
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hle
    have := Nat.le_of_lt_succ j.isLt
    omega
  rw [hc0]; simp

/-- Helper: extract a positive multiple `m ≥ 1` and a nonzero Čech 0-cocycle along `(α, β)`
from Euler-characteristic difference positivity and uniform `H^{≥ 2}` boundedness. -/
private lemma exists_nonzero_cechH0_of_euler_and_bounded {k_seg d : ℕ} (hk_seg : 1 ≤ k_seg) (hd : 1 ≤ d)
    (I : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I) (α β : ℤ)
    (hdiff_vanish : ∀ n : ℤ, fwdDiffIter (d + 1) (fun m => bihomEulerChar hk_seg I hI (m * α) (m * β)) n = 0)
    (hdiff_pos : 0 < fwdDiffIter d (fun m => bihomEulerChar hk_seg I hI (m * α) (m * β)) 0)
    (n₁ : ℤ) (B : ℕ)
    (hbound : ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ) (bihomSliceModule I hI k_seg (n * α) (n * β))) ≤ B) :
    ∃ (m : ℕ) (c : CechH 0 (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β))),
      1 ≤ m ∧ c ≠ 0 := by
  let C : ℤ → BoundedFDComplex ℂ (weightedSegreDim N M_gen k_seg) := fun m =>
    haveI : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I hI k_seg (m * α) (m * β)).carrier :=
      bihomSliceModule_finite hk_seg I hI _ _
    projSubschemeComplex (bihomSliceModule I hI k_seg (m * α) (m * β))
  have heuler : ∀ m : ℤ, eulerChar (C m) = bihomEulerChar hk_seg I hI (m * α) (m * β) := fun _ => rfl
  have hbound_C : ∀ n ≥ n₁, ∀ i : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (i : ℕ) →
      Module.finrank ℂ (cohom (C n) i) ≤ B := by
    intro n hn i hi
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I hI k_seg (n * α) (n * β)).carrier :=
      bihomSliceModule_finite hk_seg I hI _ _
    rw [(projSubschemeComplex_cohom_equiv (bihomSliceModule I hI k_seg (n * α) (n * β)) i).finrank_eq]
    exact hbound n hn i hi
  rcases eventually_h0_pos_of_eulerChar_diff_and_bounded_higher C d hd
    (by simpa only [heuler] using hdiff_vanish)
    (by simpa only [heuler] using hdiff_pos) n₁ B hbound_C with ⟨n₀, hn₀⟩
  let m : ℕ := max 1 n₀.toNat
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_ge : n₀ ≤ (m : ℤ) := by
    have : n₀.toNat ≤ m := le_max_right _ _
    omega
  have hpos_C := hn₀ (m : ℤ) hm_ge
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β)).carrier :=
    bihomSliceModule_finite hk_seg I hI _ _
  have hpos_H0 : 0 < Module.finrank ℂ (CechH 0 (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β))) := by
    have heq := (projSubschemeComplex_cohom_equiv (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β)) 0).finrank_eq
    simpa only [Fin.val_zero] using (heq ▸ hpos_C)
  have hnt : Nontrivial (CechH 0 (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β))) :=
    Module.nontrivial_of_finrank_pos hpos_H0
  rcases exists_ne (0 : CechH 0 (bihomSliceModule I hI k_seg ((m : ℤ) * α) ((m : ℤ) * β))) with ⟨c, hc⟩
  exact ⟨m, c, hm1, hc⟩

/-! ### Section 5C: Combined Strong Induction on Dimension `d` -/

/-- **Combined Bivariate Nakai–Moishezon Strong Induction (`bivariate_combined_induction`):**
By strong induction on `d : ℕ`, for every saturated ideal `I_bihom` in `MemBlowupBihom gens k_seg`
satisfying `I_root ≤ I_bihom` and `projDim (comap I_bihom) ≤ d`, establishes simultaneously:
1. Snapper–Kleiman nefness of `(D₁, D₂)` (when `1 ≤ projDim (comap I_bihom)`),
2. Basepoint-freeness along every `(α, β) ∈ InAmpleCone k_seg k₀_gen σ`, and
3. Shift-arbitrary higher Čech vanishing along every `(α, β) ∈ InAmpleCone k_seg k₀_gen σ`.

Requires ONLY `hcurve_horiz` on **prime** 1-dimensional ideals `I_bihom ≥ I_root`. -/
theorem bivariate_combined_induction {k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg) (hσ : 0 < σ)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_root : Ideal (BihomRing N M_gen))
    (hcurve_horiz : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      I_root ≤ I_bihom →
      I_bihom.IsPrime →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (σ : ℝ)) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    ∀ d : ℕ,
      ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
        I_root ≤ I_bihom →
        projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) ≤ d →
        -- (1) Snapper–Kleiman nefness (when dim ≥ 1)
        (1 ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) →
          ∀ Q : MvPolynomial (Fin 2) ℚ,
            (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
            ∀ r ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom),
              0 ≤ snapperKleimanForm
                (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
                (snapperKleimanCoeffs
                  (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
                (mixedArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) r
                  (A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen)
                  (((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen))) ∧
        -- (2) Basepoint-freeness along every `(α, β) ∈ InAmpleCone`
        (∀ α β : ℤ, InAmpleCone k_seg k₀_gen σ α β →
          ∃ k : ℕ, 1 ≤ k ∧ ∀ xy : BihomPoint I_bihom,
            ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
              bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * α) ((k : ℤ) * β) c xy ≠ 0) ∧
        -- (3) Shift-arbitrary higher Čech vanishing along every `(α, β) ∈ InAmpleCone`
        (∀ α β : ℤ, InAmpleCone k_seg k₀_gen σ α β →
          ∀ p q : ℤ, ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
            Subsingleton (CechH r (bihomSliceModule I_bihom hMem.1 k_seg (p + n * α) (q + n * β)))) := by
  let D₁ : Div2 := A_geom - (1 + (σ : ℝ)) • E_geom k₀_gen
  let D₂ : Div2 := ((k_seg + k₀_gen : ℕ) : ℝ) • A_geom - E_geom k₀_gen
  have hexQ : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      ∃ Q : MvPolynomial (Fin 2) ℚ,
        Q.totalDegree ≤ projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) ∧
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
        0 < snapperKleimanForm
          (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom))
          (snapperKleimanCoeffs
            (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) Q)
          (constArg (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom)) D₂) := by
    intro I_bihom hMem
    let I_proj := Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom
    rcases bivariate_snapper_kleiman_poly I_proj
      (isGradedSubmodule_comap_weightedSegreEmb I_bihom hMem.1 k_seg)
      hMem.2.2.2 (memBlowupBihom_no_irrel hMem) k_seg
      (fun a b => bihomEulerChar hk_seg I_bihom hMem.1 a (-b))
      (fun i j hij a b => bihomChi_diff_vanish hk_seg I_bihom hMem.1 i j hij a b)
      (fun m' => by
        rw [neg_neg, mul_comm (k_seg : ℤ) m']
        exact bihomEulerChar_segre_eq hk_seg I_bihom hMem.1 _ m') with
      ⟨Q, hQ_deg, hQ_eval, hQ_pos⟩
    refine ⟨Q, hQ_deg, hQ_eval, ?_⟩
    dsimp only [D₂]
    rw [ample_geom_eq_segre]
    exact hQ_pos
  have hQ_unique : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
      (Q Q' : MvPolynomial (Fin 2) ℚ),
      (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
      (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hI a (-b) : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q') →
      Q = Q' := by
    intro I_bihom hI Q Q' hQ hQ'
    apply sub_eq_zero.mp
    apply mvPoly2_eq_zero_of_eval_int
    intro a b
    rw [map_sub, ← hQ a b, hQ' a b, sub_self]
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      intro I_bihom hMem _ hdim_le
      have hdim0 : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 0 :=
        Nat.eq_zero_of_le_zero hdim_le
      refine ⟨fun h1 => by omega, ?_, ?_⟩
      · intro α β _
        refine ⟨1, le_rfl, fun xy => ?_⟩
        have h := dim_zero_bpf_general hk_seg I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim0
          ((1 : ℤ) * α) ((1 : ℤ) * β) xy
        simpa using h
      · intro α β _ p q
        exact ⟨0, fun n _ r hr =>
          bihom_dim_zero_slice_vanishing hk_seg I_bihom hMem.1 hMem.2.1 hMem.2.2.2 hdim0 _ _ r hr⟩
    | succ d' =>
      -- Helper: lower-dimensional vanishing from `ih` for any saturated `J ≥ I` of dim `≤ d'`.
      have hlower_van : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
          I_root ≤ I_bihom →
          ∀ (α β : ℤ), InAmpleCone k_seg k₀_gen σ α β →
          ∀ (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J),
            I_bihom ≤ J → bihomSatIdeal k_seg J = J →
            Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J ≠ ⊤ →
            projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) ≤ d' →
            ∀ p q_deg : ℤ, ∃ n₁ : ℤ, ∀ n ≥ n₁, ∀ r : ℕ, 1 ≤ r →
              Subsingleton (CechH r (bihomSliceModule J hJ k_seg (p + n * α) (q_deg + n * β))) := by
        intro I_bihom hMem hRoot α β hcone J hJ hIJ hJsat hJprop hJdim p q_deg
        have hJMem : MemBlowupBihom gens k_seg J :=
          ⟨hJ, hJsat, le_trans hMem.2.2.1 hIJ, hJprop⟩
        exact (ih d' (Nat.lt_succ_self d') J hJMem (le_trans hRoot hIJ) hJdim).2.2 α β hcone p q_deg
      -- Sub-step A1: for `d' ≥ 1`, `r ≤ d'` nefness for ANY `I_bihom` of dim `d' + 1`.
      have hnef_le : ∀ (hd' : 1 ≤ d') (I_bihom : Ideal (BihomRing N M_gen))
          (hMem : MemBlowupBihom gens k_seg I_bihom),
          I_root ≤ I_bihom →
          projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
          ∀ Q : MvPolynomial (Fin 2) ℚ,
            (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
            ∀ r ≤ d',
              0 ≤ snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
                (mixedArg (d' + 1) r D₁ D₂) := by
        intro hd' I_bihom hMem hRoot hdim Q hQ
        rcases hexQ I_bihom hMem with ⟨Q', hQ'_deg, hQ'_eval, _⟩
        have hQ_eq := hQ_unique I_bihom hMem.1 Q Q' hQ hQ'_eval
        have hQ_deg : Q.totalDegree ≤ d' + 1 := by rw [hQ_eq, ← hdim]; exact hQ'_deg
        rcases bihom_geom_hyperplane_ample_step_ge hk_seg hd' gens I_bihom hMem hdim with
          ⟨m', J_sat, hJMem, hm', hIJ, hJ_dim, hJ_shift⟩
        rcases hexQ J_sat hJMem with ⟨Q_J, _, hQJ_eval, _⟩
        have hQJ_shift : ∀ a b : ℤ,
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q -
                MvPolynomial.eval ![(a : ℚ) - (m' : ℚ) * (k_seg : ℚ), (b : ℚ) - (-(m' : ℚ))] Q := by
          intro a b
          rw [← hQJ_eval a b, hJ_shift a b]
          push_cast
          rw [hQ a b,
            show (b : ℚ) - -(m' : ℚ) = ((b + (m' : ℤ) : ℤ) : ℚ) by push_cast; ring,
            show (a : ℚ) - (m' : ℚ) * (k_seg : ℚ) = ((a - (m' : ℤ) * (k_seg : ℤ) : ℤ) : ℚ) by push_cast; ring,
            ← hQ (a - (m' : ℤ) * (k_seg : ℤ)) (b + (m' : ℤ))]
        intro r hr
        have hih_J := (ih d' (Nat.lt_succ_self d') J_sat hJMem (le_trans hRoot hIJ) (le_of_eq hJ_dim)).1
          (by omega) Q_J hQJ_eval r (by omega)
        rw [hJ_dim] at hih_J
        have hsk := snapperKleimanForm_hyperplane_section d' ((m' : ℚ) * (k_seg : ℚ)) (-(m' : ℚ))
          Q Q_J hQ_deg hQJ_shift (mixedArg d' r D₁ D₂)
        rw [hsk] at hih_J
        have hsnoc : Fin.snoc (mixedArg d' r D₁ D₂)
            ((((m' : ℚ) * (k_seg : ℚ) : ℚ) : ℝ), (((-(m' : ℚ)) : ℚ) : ℝ)) =
            Function.update (mixedArg (d' + 1) r D₁ D₂) (Fin.last d') ((m' : ℝ) • D₂) := by
          rw [← mixedArg_snoc d' r hr]
          ext idx
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₂, A_geom, E_geom, A_div2,
                Prod.smul_fst, Prod.fst_sub, smul_eq_mul, mul_one]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc]
          · by_cases hlast : idx = Fin.last d'
            · subst hlast
              simp only [Fin.snoc_last, Function.update_self, D₂, A_geom, E_geom, A_div2,
                Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mul_zero, zero_sub]
              push_cast; ring
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
              simp [Fin.snoc_castSucc]
        rw [hsnoc, MultilinearMap.map_update_smul] at hih_J
        have hupd : Function.update (mixedArg (d' + 1) r D₁ D₂) (Fin.last d') D₂ =
            mixedArg (d' + 1) r D₁ D₂ := by
          funext idx
          by_cases hlast : idx = Fin.last d'
          · subst hlast; simp [mixedArg, Fin.last, not_lt.mpr hr]
          · rw [Function.update_of_ne hlast]
        rw [hupd] at hih_J
        exact nonneg_of_mul_nonneg_right hih_J (by exact_mod_cast hm')
      -- Sub-step A: Full nefness for ANY `I_bihom` of dim `d' + 1`!
      have hnef_all : ∀ (I_bihom : Ideal (BihomRing N M_gen))
          (hMem : MemBlowupBihom gens k_seg I_bihom),
          I_root ≤ I_bihom →
          projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1 →
          ∀ Q : MvPolynomial (Fin 2) ℚ,
            (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
            ∀ r ≤ d' + 1,
              0 ≤ snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q)
                (mixedArg (d' + 1) r D₁ D₂) := by
        intro I_bihom hMem hRoot hdim Q hQ r hr
        cases d' with
        | zero =>
          rcases hexQ I_bihom hMem with ⟨Q', _, hQ'_eval, hQ'_pos⟩
          have hQ_eq := hQ_unique I_bihom hMem.1 Q Q' hQ hQ'_eval
          interval_cases r
          · rw [mixedArg_zero, hQ_eq]
            rw [hdim] at hQ'_pos
            exact hQ'_pos.le
          · rw [mixedArg_self]
            apply snapperKleimanForm_nonneg_of_primes hk_seg I_bihom hMem.1 hdim Q hQ (constArg 1 D₁)
            intro P hP hIP hPprime hPsat hPdim Q_P hQP
            have hPprop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤ := by
              intro htop
              apply hPprime.ne_top
              rw [Ideal.eq_top_iff_one]
              have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                  Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P := by rw [htop]; trivial
              simpa using h1
            have hPMem : MemBlowupBihom gens k_seg P :=
              ⟨hP, hPsat, le_trans hMem.2.2.1 hIP, hPprop⟩
            exact curve_geom_base_nef_dichotomy hk_seg (by exact_mod_cast hσ) gens P hPMem hPdim Q_P hQP
              (hcurve_horiz P hPMem (le_trans hRoot hIP) hPprime hPdim Q_P hQP)
        | succ d'' =>
          have hd'_pos : 1 ≤ d'' + 1 := Nat.succ_pos d''
          by_cases hrd' : r ≤ d'' + 1
          · exact hnef_le hd'_pos I_bihom hMem hRoot hdim Q hQ r hrd'
          · have hr_eq : r = d'' + 2 := by omega
            subst hr_eq
            rw [mixedArg_self]
            apply snapperKleimanForm_nonneg_of_primes hk_seg I_bihom hMem.1 hdim Q hQ (constArg (d'' + 2) D₁)
            intro P hP hIP hPprime hPsat hPdim Q_P hQP
            have hPprop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤ := by
              intro htop
              apply hPprime.ne_top
              rw [Ideal.eq_top_iff_one]
              have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                  Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P := by rw [htop]; trivial
              simpa using h1
            have hPMem : MemBlowupBihom gens k_seg P :=
              ⟨hP, hPsat, le_trans hMem.2.2.1 hIP, hPprop⟩
            have hPRoot : I_root ≤ P := le_trans hRoot hIP
            rcases hexQ P hPMem with ⟨Q_P', hQP'_deg, hQP'_eval, hQP'_pos⟩
            have hQP_eq := hQ_unique P hP Q_P Q_P' hQP hQP'_eval
            have hQP_deg : Q_P.totalDegree ≤ d'' + 2 := by rw [hQP_eq, ← hPdim]; exact hQP'_deg
            have hQP_pos : 0 < snapperKleimanForm (d'' + 2) (snapperKleimanCoeffs (d'' + 2) Q_P)
                (constArg (d'' + 2) D₂) := by rw [hQP_eq, ← hPdim]; exact hQP'_pos
            apply kleiman_top_self_intersection_nonneg (d := d'' + 2) (by omega)
              (snapperKleimanForm (d'' + 2) (snapperKleimanCoeffs (d'' + 2) Q_P))
              (snapperKleimanForm_isSymm (d'' + 2) _) (D₁ := D₁) (D₂ := D₂)
              (fun j hj => hnef_le hd'_pos P hPMem hPRoot hPdim Q_P hQP j (by omega)) hQP_pos
            intro t ht hpos_t
            -- Clear denominators of `D₁ + t • D₂` to get `(α_t, β_t) ∈ InAmpleCone`.
            let L : ℕ := σ.den * t.den
            have hL_pos : 1 ≤ L := Nat.mul_pos σ.den_pos t.den_pos
            have hL_posQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by omega)
            have hσ_mul : ((L : ℚ) * σ) = ((σ.num * (t.den : ℤ) : ℤ) : ℚ) := by
              dsimp only [L]
              have h1 : (σ.den : ℚ) * σ = (σ.num : ℚ) := Rat.den_mul_eq_num σ
              push_cast
              calc (σ.den : ℚ) * (t.den : ℚ) * σ = (t.den : ℚ) * ((σ.den : ℚ) * σ) := by ring
                _ = (t.den : ℚ) * (σ.num : ℚ) := by rw [h1]
                _ = (σ.num : ℚ) * (t.den : ℚ) := by ring
            have ht_mul : ((L : ℚ) * t) = ((t.num * (σ.den : ℤ) : ℤ) : ℚ) := by
              dsimp only [L]
              have h1 : (t.den : ℚ) * t = (t.num : ℚ) := Rat.den_mul_eq_num t
              push_cast
              calc (σ.den : ℚ) * (t.den : ℚ) * t = (σ.den : ℚ) * ((t.den : ℚ) * t) := by ring
                _ = (σ.den : ℚ) * (t.num : ℚ) := by rw [h1]
                _ = (t.num : ℚ) * (σ.den : ℚ) := by ring
            let α_t : ℤ := (L : ℤ) - ((L : ℤ) + σ.num * (t.den : ℤ)) * (k₀_gen : ℤ) +
              (t.num * (σ.den : ℤ)) * (k_seg : ℤ)
            let β_t : ℤ := (L : ℤ) + σ.num * (t.den : ℤ) + t.num * (σ.den : ℤ)
            have hα_t : (α_t : ℚ) = (L : ℚ) * (1 - (1 + σ) * (k₀_gen : ℚ)) + ((L : ℚ) * t) * (k_seg : ℚ) := by
              dsimp only [α_t]; push_cast
              have h1 : (σ.num : ℚ) * (t.den : ℚ) = (L : ℚ) * σ := by exact_mod_cast hσ_mul.symm
              have h2 : (t.num : ℚ) * (σ.den : ℚ) = (L : ℚ) * t := by exact_mod_cast ht_mul.symm
              rw [h1, h2]; ring
            have hβ_t : (β_t : ℚ) = (L : ℚ) * (1 + σ) + ((L : ℚ) * t) := by
              dsimp only [β_t]; push_cast
              have h1 : (σ.num : ℚ) * (t.den : ℚ) = (L : ℚ) * σ := by exact_mod_cast hσ_mul.symm
              have h2 : (t.num : ℚ) * (σ.den : ℚ) = (L : ℚ) * t := by exact_mod_cast ht_mul.symm
              rw [h1, h2]; ring
            have hcone_t : InAmpleCone k_seg k₀_gen σ α_t β_t :=
              ⟨(L : ℚ), (L : ℚ) * t, hL_posQ, mul_pos hL_posQ ht, hα_t, hβ_t⟩
            have hvec_t : ((α_t : ℝ), -(β_t : ℝ)) = (L : ℝ) • (D₁ + (t : ℝ) • D₂) := by
              have hdiv := inAmpleCone_div2_eq hα_t hβ_t
              rw [hdiv, smul_add, smul_smul]
              dsimp only [D₁, D₂]
              simp only [Rat.cast_mul, Rat.cast_natCast]
            have hpos_αβ : 0 < snapperKleimanForm (d'' + 2) (snapperKleimanCoeffs (d'' + 2) Q_P)
                (constArg (d'' + 2) ((α_t : ℝ), -(β_t : ℝ))) := by
              rw [hvec_t]
              have hsmul : constArg (d'' + 2) ((L : ℝ) • (D₁ + (t : ℝ) • D₂)) =
                  fun i => (L : ℝ) • constArg (d'' + 2) (D₁ + (t : ℝ) • D₂) i := rfl
              rw [hsmul, MultilinearMap.map_smul_univ]
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_pos (pow_pos (by exact_mod_cast (show 0 < L by omega)) (d'' + 2)) hpos_t
            -- Euler characteristic finite differences along `(α_t, β_t)`.
            let Plin : Polynomial ℚ := linePoly (α_t : ℚ) (-(β_t : ℚ)) Q_P
            have hPlin_deg : Plin.natDegree ≤ d'' + 2 :=
              linePoly_natDegree_le (d'' + 2) (α_t : ℚ) (-(β_t : ℚ)) Q_P hQP_deg
            have hPlin_eval : ∀ m : ℤ, (bihomEulerChar hk_seg P hP (m * α_t) (m * β_t) : ℚ) =
                Plin.eval (m : ℚ) := by
              intro m
              have h1 := hQP (m * α_t) (-(m * β_t))
              rw [neg_neg] at h1
              rw [h1]
              dsimp only [Plin]
              rw [linePoly_eval]
              refine congrArg (fun v => MvPolynomial.eval v Q_P) ?_
              ext idx; fin_cases idx
              · simp; ring
              · simp; ring
            have hfwd := fwdDiffIter_of_poly (d'' + 2)
              (fun m => bihomEulerChar hk_seg P hP (m * α_t) (m * β_t)) Plin hPlin_deg hPlin_eval
            have hfwd_pos : 0 < fwdDiffIter (d'' + 2)
                (fun m => bihomEulerChar hk_seg P hP (m * α_t) (m * β_t)) 0 := by
              have htop_eq :
                  (((fwdDiffIter (d'' + 2) (fun m => bihomEulerChar hk_seg P hP (m * α_t) (m * β_t)) 0 : ℤ) : ℚ) : ℝ) =
                    snapperKleimanForm (d'' + 2) (snapperKleimanCoeffs (d'' + 2) Q_P)
                      (constArg (d'' + 2) ((α_t : ℝ), -(β_t : ℝ))) := by
                rw [hfwd.2]
                have h1 := linePoly_top_coeff_eq_snapperKleiman (d'' + 2) (α_t : ℚ) (-(β_t : ℚ)) Q_P
                simpa only [Plin, Rat.cast_intCast, Rat.cast_neg] using h1
              have hR : (0 : ℝ) <
                  (((fwdDiffIter (d'' + 2) (fun m => bihomEulerChar hk_seg P hP (m * α_t) (m * β_t)) 0 : ℤ) : ℚ) : ℝ) :=
                htop_eq ▸ hpos_αβ
              exact_mod_cast hR
            -- Uniform `H^{≥ 2}` boundedness on `P` along `(α_t, β_t)` via `IH`.
            rcases bivariate_general_higher_cohom_bounded_ge_two hk_seg P hP hPsat hPprop hPdim α_t β_t
              (hlower_van P hPMem hPRoot α_t β_t hcone_t) with ⟨n₁, B, hbound⟩
            -- Extract nonzero global section `c ≠ 0` at `(m * α_t, m * β_t)` (`m ≥ 1`).
            rcases exists_nonzero_cechH0_of_euler_and_bounded hk_seg (by omega : 1 ≤ d'' + 2) P hP α_t β_t
              hfwd.1 hfwd_pos n₁ B hbound with ⟨m, c, hm1, hc_ne⟩
            let J := cartierDivIdeal c
            let hJ := cartierDivIdeal_isBihomogeneous c
            -- Construct `Q_J` representing `bihomEulerChar J` and show `0 ≤ I_J(D₁, ..., D₁)`.
            have hJ_nonneg : ∃ Q_J : MvPolynomial (Fin 2) ℚ,
                (∀ a b : ℤ, (bihomEulerChar hk_seg J hJ a (-b) : ℚ) =
                  MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J) ∧
                0 ≤ snapperKleimanForm (d'' + 1) (snapperKleimanCoeffs (d'' + 1) Q_J)
                  (constArg (d'' + 1) D₁) := by
              by_cases hJtop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J = ⊤
              · have hJ_eq_top : J = ⊤ := by
                  rw [Ideal.eq_top_iff_one]
                  have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                      Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J := by rw [hJtop]; trivial
                  simpa using h1
                refine ⟨0, fun a b => ?_, ?_⟩
                · rw [bihomEulerChar_eq_zero_of_eq_top hk_seg J hJ hJ_eq_top]; simp
                · have h0 : snapperKleimanCoeffs (d'' + 1) (0 : MvPolynomial (Fin 2) ℚ) = 0 := by
                    funext j; simp [snapperKleimanCoeffs]
                  rw [h0]; simp [snapperKleimanForm]
              · have hJMem : MemBlowupBihom gens k_seg J :=
                  ⟨hJ, cartierDivIdeal_sat c, le_trans hPMem.2.2.1 (le_cartierDivIdeal c), hJtop⟩
                have hJdim_le : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) ≤ d'' + 1 :=
                  cartierDivIdeal_projDim_le hk_seg hPprime hPsat hPprop hPdim c hc_ne hJtop
                rcases hexQ J hJMem with ⟨Q_J, hQJ_deg, hQJ_eval, _⟩
                refine ⟨Q_J, hQJ_eval, ?_⟩
                by_cases hJdim_eq : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) = d'' + 1
                · have hih_J := (ih (d'' + 1) (Nat.lt_succ_self (d'' + 1)) J hJMem
                    (le_trans hPRoot (le_cartierDivIdeal c)) hJdim_le).1
                    (by omega) Q_J hQJ_eval (d'' + 1) (by omega)
                  rw [hJdim_eq, mixedArg_self] at hih_J
                  exact hih_J
                · have hQJ_lt : Q_J.totalDegree < d'' + 1 :=
                    lt_of_le_of_lt hQJ_deg (lt_of_le_of_ne hJdim_le hJdim_eq)
                  rw [snapperKleimanCoeffs_eq_zero_of_totalDegree_lt Q_J hQJ_lt]
                  simp [snapperKleimanForm]
            rcases hJ_nonneg with ⟨Q_J, hQJ_eval, hQJ_nn⟩
            have hQJ_shift : ∀ a b : ℤ,
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_J =
                  MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_P -
                    MvPolynomial.eval
                      ![(a : ℚ) - ((m : ℚ) * (α_t : ℚ)), (b : ℚ) - (-(m : ℚ) * (β_t : ℚ))] Q_P := by
              intro a b
              rw [← hQJ_eval a b, cartierDivIdeal_eulerChar_sub hk_seg hP hPprime c hc_ne a (-b)]
              push_cast
              rw [hQP a b,
                show (a : ℚ) - (m : ℚ) * (α_t : ℚ) = ((a - (m : ℤ) * α_t : ℤ) : ℚ) by push_cast; ring,
                show (b : ℚ) - -(m : ℚ) * (β_t : ℚ) = ((b + (m : ℤ) * β_t : ℤ) : ℚ) by push_cast; ring,
                ← hQP (a - (m : ℤ) * α_t) (b + (m : ℤ) * β_t),
                show -((b : ℤ) + (m : ℤ) * β_t) = -b - (m : ℤ) * β_t by ring]
            have hsk := snapperKleimanForm_hyperplane_section (d'' + 1)
              ((m : ℚ) * (α_t : ℚ)) (-(m : ℚ) * (β_t : ℚ)) Q_P Q_J hQP_deg hQJ_shift
              (constArg (d'' + 1) D₁)
            rw [hsk] at hQJ_nn
            have hsnoc : Fin.snoc (constArg (d'' + 1) D₁)
                ((((m : ℚ) * (α_t : ℚ) : ℚ) : ℝ), (((-(m : ℚ) * (β_t : ℚ)) : ℚ) : ℝ)) =
                Function.update (constArg (d'' + 2) D₁) (Fin.last (d'' + 1))
                  (((m * L : ℕ) : ℝ) • (D₁ + (t : ℝ) • D₂)) := by
              ext idx
              · by_cases hlast : idx = Fin.last (d'' + 1)
                · subst hlast
                  simp only [Fin.snoc_last, Function.update_self]
                  have h1 : (((m : ℚ) * (α_t : ℚ) : ℚ) : ℝ) = (m : ℝ) * (α_t : ℝ) := by push_cast; ring
                  rw [h1]
                  have hfst := congrArg Prod.fst hvec_t
                  simp only [Prod.smul_fst, smul_eq_mul] at hfst ⊢
                  rw [hfst]; push_cast; ring
                · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                  simp [Fin.snoc_castSucc, constArg]
              · by_cases hlast : idx = Fin.last (d'' + 1)
                · subst hlast
                  simp only [Fin.snoc_last, Function.update_self]
                  have h1 : (((-(m : ℚ) * (β_t : ℚ) : ℚ) : ℝ)) = (m : ℝ) * (-(β_t : ℝ)) := by push_cast; ring
                  rw [h1]
                  have hsnd := congrArg Prod.snd hvec_t
                  simp only [Prod.smul_snd, smul_eq_mul] at hsnd ⊢
                  rw [hsnd]; push_cast; ring
                · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
                  simp [Fin.snoc_castSucc, constArg]
            rw [hsnoc, MultilinearMap.map_update_smul, MultilinearMap.map_update_add,
              MultilinearMap.map_update_smul] at hQJ_nn
            have hupd1 : Function.update (constArg (d'' + 2) D₁) (Fin.last (d'' + 1)) D₁ =
                constArg (d'' + 2) D₁ := by
              funext idx; by_cases hlast : idx = Fin.last (d'' + 1) <;> simp [hlast, constArg]
            have hupd2 : Function.update (constArg (d'' + 2) D₁) (Fin.last (d'' + 1)) D₂ =
                mixedArg (d'' + 2) (d'' + 2 - 1) D₁ D₂ := by
              funext idx
              by_cases hlast : idx = Fin.last (d'' + 1)
              · subst hlast; simp [mixedArg, Fin.last]
              · rw [Function.update_of_ne hlast]
                have hlt : idx.val < d'' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt)
                  (fun h => hlast (Fin.ext h))
                simp [mixedArg, constArg, hlt]
            rw [hupd1, hupd2] at hQJ_nn
            exact nonneg_of_mul_nonneg_right hQJ_nn
              (by exact_mod_cast Nat.mul_pos hm1 hL_pos)
      -- Sub-step B: Basepoint-freeness for PRIME `P` of dim `d' + 1` along any `(α, β) ∈ InAmpleCone`.
      have hprime_bpf : ∀ (P : Ideal (BihomRing N M_gen)) (hPMem : MemBlowupBihom gens k_seg P),
          I_root ≤ P → P.IsPrime →
          projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) = d' + 1 →
          ∀ α β : ℤ, InAmpleCone k_seg k₀_gen σ α β →
            ∃ k : ℕ, 1 ≤ k ∧ ∀ xy : BihomPoint P,
              ∃ c : CechH 0 (bihomSliceModule P hPMem.1 k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
                bihomCechH0Eval P hPMem.1 k_seg ((k : ℤ) * α) ((k : ℤ) * β) c xy ≠ 0 := by
        intro P hPMem hPRoot hPprime hPdim α β hcone
        have hdiff := inAmpleCone_eulerChar_diff hk_seg P hPMem.1 hPMem.2.1 hPMem.2.2.2 hPdim hcone
          (hnef_all P hPMem hPRoot hPdim)
        rcases bivariate_general_higher_cohom_bounded_ge_two hk_seg P hPMem.1 hPMem.2.1 hPMem.2.2.2 hPdim α β
          (hlower_van P hPMem hPRoot α β hcone) with ⟨n₁, B, hbound⟩
        rcases exists_nonzero_cechH0_of_euler_and_bounded hk_seg (Nat.succ_pos d') P hPMem.1 α β
          hdiff.1 hdiff.2 n₁ B hbound with ⟨m, c, hm1, hc_ne⟩
        let J := cartierDivIdeal c
        let hJ := cartierDivIdeal_isBihomogeneous c
        by_cases hJtop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J = ⊤
        · have hJ_eq_top : J = ⊤ := by
            rw [Ideal.eq_top_iff_one]
            have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J := by rw [hJtop]; trivial
            simpa using h1
          refine ⟨m, hm1, fun xy => ⟨c, cartierDivIdeal_eval_ne_zero_of_not_mem hPMem.1 c xy ?_⟩⟩
          intro hall
          have h1 : (1 : BihomRing N M_gen) ∈ J := by rw [hJ_eq_top]; trivial
          have h0 := hall 1 h1
          simp at h0
        · have hJMem : MemBlowupBihom gens k_seg J :=
            ⟨hJ, cartierDivIdeal_sat c, le_trans hPMem.2.2.1 (le_cartierDivIdeal c), hJtop⟩
          have hJdim_le : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J) ≤ d' :=
            cartierDivIdeal_projDim_le hk_seg hPprime hPMem.2.1 hPMem.2.2.2 hPdim c hc_ne hJtop
          have hJ_ih := ih d' (Nat.lt_succ_self d') J hJMem (le_trans hPRoot (le_cartierDivIdeal c)) hJdim_le
          rcases hJ_ih.2.1 α β hcone with ⟨kJ, hkJ, hJ_bpf⟩
          rcases hJ_ih.2.2 α β hcone 0 0 with ⟨nJ, hnJ⟩
          have hJ_H1 : ∃ nJ' : ℤ, ∀ n ≥ nJ',
              Subsingleton (CechH 1 (bihomSliceModule J hJ k_seg (n * α) (n * β))) :=
            ⟨nJ, fun n hn => by simpa using hnJ n hn 1 le_rfl⟩
          rcases cartierDiv_eventually_h0_surj hk_seg hN' hPMem.1 hPprime hm1 c hc_ne hJ_H1 with
            ⟨n_surj, hn_surj⟩
          let t : ℕ := (n_surj + 1) * kJ
          have ht_pos : 1 ≤ t := Nat.mul_pos (Nat.succ_pos n_surj) hkJ
          have ht_sub : n_surj ≤ t - 1 := by
            have : n_surj + 1 ≤ (n_surj + 1) * kJ := Nat.le_mul_of_pos_right _ hkJ
            omega
          let K : ℕ := t * m
          have hK_pos : 1 ≤ K := Nat.mul_pos ht_pos hm1
          have hK_eq_surj : K = ((t - 1) + 1) * m := by
            dsimp only [K]; rw [Nat.sub_add_cancel ht_pos]
          have hK_eq_kJ : K = ((n_surj + 1) * m) * kJ := by dsimp only [K, t]; ring
          have hsurj_K : Function.Surjective (cechHMap
              (bihomInclQuotMap hPMem.1 hJ (le_cartierDivIdeal c) k_seg ((K : ℤ) * α) ((K : ℤ) * β)) 0) := by
            rw [hK_eq_surj]
            exact hn_surj (t - 1) ht_sub
          refine ⟨K, hK_pos, fun xy => ?_⟩
          by_cases hxy_J : ∀ G ∈ J, MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) G = 0
          · let y : BihomPoint J := ⟨xy.1, xy.2.1, xy.2.2.1, hxy_J⟩
            have hJ_bpf_K : ∃ cJ : CechH 0 (bihomSliceModule J hJ k_seg ((K : ℤ) * α) ((K : ℤ) * β)),
                bihomCechH0Eval J hJ k_seg ((K : ℤ) * α) ((K : ℤ) * β) cJ y ≠ 0 := by
              rw [hK_eq_kJ]
              exact bihom_bpf_mul_pos J hJ α β hkJ (Nat.mul_pos (Nat.succ_pos n_surj) hm1) hJ_bpf y
            rcases hJ_bpf_K with ⟨cJ, hcJ⟩
            rcases hsurj_K cJ with ⟨cP, hcP⟩
            refine ⟨cP, ?_⟩
            have hev := bihomCechH0Eval_bihomInclQuotMap hPMem.1 hJ (le_cartierDivIdeal c) k_seg
              ((K : ℤ) * α) ((K : ℤ) * β) cP y
            rw [hcP] at hev
            exact hev.symm ▸ hcJ
          · have hc_ne_xy : bihomCechH0Eval P hPMem.1 k_seg ((m : ℤ) * α) ((m : ℤ) * β) c xy ≠ 0 :=
              cartierDivIdeal_eval_ne_zero_of_not_mem hPMem.1 c xy hxy_J
            -- Raise `c` to the `t`-th power using `bihomCechH0Mul`.
            have hpow : ∀ s : ℕ, 1 ≤ s →
                ∃ cs : CechH 0 (bihomSliceModule P hPMem.1 k_seg (((s * m : ℕ) : ℤ) * α) (((s * m : ℕ) : ℤ) * β)),
                  bihomCechH0Eval P hPMem.1 k_seg (((s * m : ℕ) : ℤ) * α) (((s * m : ℕ) : ℤ) * β) cs xy ≠ 0 := by
              intro s hs
              induction s, hs using Nat.le_induction with
              | base =>
                have h1 : (((1 * m : ℕ) : ℤ)) = (m : ℤ) := by simp
                rw [h1]; exact ⟨c, hc_ne_xy⟩
              | succ u hu ihu =>
                rcases ihu with ⟨cu, hcu⟩
                have hp : ((u * m : ℕ) : ℤ) * α + (m : ℤ) * α = (((u + 1) * m : ℕ) : ℤ) * α := by
                  push_cast; ring
                have hq : ((u * m : ℕ) : ℤ) * β + (m : ℤ) * β = (((u + 1) * m : ℕ) : ℤ) * β := by
                  push_cast; ring
                have hgo : ∀ (p' q' : ℤ)
                    (hp' : ((u * m : ℕ) : ℤ) * α + (m : ℤ) * α = p')
                    (hq' : ((u * m : ℕ) : ℤ) * β + (m : ℤ) * β = q'),
                    ∃ c' : CechH 0 (bihomSliceModule P hPMem.1 k_seg p' q'),
                      bihomCechH0Eval P hPMem.1 k_seg p' q' c' xy ≠ 0 := by
                  rintro _ _ rfl rfl
                  refine ⟨bihomCechH0Mul hPMem.1 k_seg (((u * m : ℕ) : ℤ) * α) (((u * m : ℕ) : ℤ) * β)
                    ((m : ℤ) * α) ((m : ℤ) * β) cu c, ?_⟩
                  rw [bihomCechH0Eval_mul]
                  exact mul_ne_zero hcu hc_ne_xy
                exact hgo _ _ hp hq
            exact hpow t ht_pos
      -- Sub-step C: Shift-arbitrary higher vanishing for PRIME `P` of dim `d' + 1`.
      have hprime_van : ∀ (P : Ideal (BihomRing N M_gen)) (hPMem : MemBlowupBihom gens k_seg P),
          I_root ≤ P → P.IsPrime →
          projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) = d' + 1 →
          ∀ α β : ℤ, InAmpleCone k_seg k₀_gen σ α β →
            ∀ p q : ℤ, ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
              Subsingleton (CechH r (bihomSliceModule P hPMem.1 k_seg (p + n * α) (q + n * β))) := by
        intro P hPMem hPRoot hPprime hPdim α β hcone p q
        rcases inAmpleCone_sub_segre hcone with ⟨m, hm, hcone_sub⟩
        rcases hprime_bpf P hPMem hPRoot hPprime hPdim ((m : ℤ) * α - (k_seg : ℤ)) ((m : ℤ) * β - 1) hcone_sub with
          ⟨k₁, hk₁, hbpf_k₁⟩
        have hbpf_seg := bihom_bpf_mul_segre P hPMem.1
          ((k₁ : ℤ) * ((m : ℤ) * α - (k_seg : ℤ)))
          ((k₁ : ℤ) * ((m : ℤ) * β - 1))
          (k₁ - 1) hbpf_k₁
        have hp_eq : (k₁ : ℤ) * ((m : ℤ) * α - (k_seg : ℤ)) + ((k₁ - 1 : ℕ) : ℤ) * (k_seg : ℤ) =
            (((k₁ * m : ℕ) : ℤ) * α - (k_seg : ℤ)) := by
          have hk1Z : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
          rw [hk1Z]; push_cast; ring
        have hq_eq : (k₁ : ℤ) * ((m : ℤ) * β - 1) + ((k₁ - 1 : ℕ) : ℤ) =
            (((k₁ * m : ℕ) : ℤ) * β - 1) := by
          have hk1Z : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
          rw [hk1Z]; push_cast; ring
        rw [hp_eq, hq_eq] at hbpf_seg
        have : P.IsPrime := hPprime
        rcases bihom_serre_vanishing_of_bpf_sub_segre hk_seg P hPMem.1 hPMem.2.1 hPMem.2.2.2
          (k₁ * m) (Nat.mul_pos hk₁ hm) α β hbpf_seg p q with ⟨n₀, hn₀⟩
        refine ⟨(n₀ : ℤ), fun n hn r hr => ?_⟩
        have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
        have hsub := hn₀ n.toNat (by omega) r hr
        rwa [hn_eq] at hsub
      -- Sub-step D: Combine for arbitrary `I_bihom` with `projDim (comap I_bihom) ≤ d' + 1`.
      intro I_bihom hMem hRoot hdim_le
      by_cases hlt : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) < d' + 1
      · exact ih d' (Nat.lt_succ_self d') I_bihom hMem hRoot (Nat.lt_succ_iff.mp hlt)
      · have hdim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = d' + 1 :=
          le_antisymm hdim_le (not_lt.mp hlt)
        have hprime_all_van : ∀ (α β : ℤ), InAmpleCone k_seg k₀_gen σ α β →
            ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
              I_bihom ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
              ∀ p' q' : ℤ, ∃ n₀ : ℤ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
                Subsingleton (CechH r (bihomSliceModule P hP k_seg (p' + n * α) (q' + n * β))) := by
          intro α β hcone P hP hIP hPprime hPsat p' q'
          have hPprop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤ := by
            intro htop
            apply hPprime.ne_top
            rw [Ideal.eq_top_iff_one]
            have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P := by rw [htop]; trivial
            simpa using h1
          have hPMem : MemBlowupBihom gens k_seg P :=
            ⟨hP, hPsat, le_trans hMem.2.2.1 hIP, hPprop⟩
          have hPdim_le : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) ≤ d' + 1 :=
            hdim ▸ projDim_comap_le_of_le hMem.1 hP hIP hPprop
          by_cases hPlt : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) < d' + 1
          · exact (ih d' (Nat.lt_succ_self d') P hPMem (le_trans hRoot hIP)
              (Nat.lt_succ_iff.mp hPlt)).2.2 α β hcone p' q'
          · exact hprime_van P hPMem (le_trans hRoot hIP) hPprime
              (le_antisymm hPdim_le (not_lt.mp hPlt)) α β hcone p' q'
        have hprime_all_bpf : ∀ (α β : ℤ), InAmpleCone k_seg k₀_gen σ α β →
            ∀ (P : Ideal (BihomRing N M_gen)) (hP : IsBihomogeneousIdeal P),
              I_bihom ≤ P → P.IsPrime → bihomSatIdeal k_seg P = P →
              ∃ k : ℕ, 1 ≤ k ∧ ∀ xy : BihomPoint P,
                ∃ c : CechH 0 (bihomSliceModule P hP k_seg ((k : ℤ) * α) ((k : ℤ) * β)),
                  bihomCechH0Eval P hP k_seg ((k : ℤ) * α) ((k : ℤ) * β) c xy ≠ 0 := by
          intro α β hcone P hP hIP hPprime hPsat
          have hPprop : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P ≠ ⊤ := by
            intro htop
            apply hPprime.ne_top
            rw [Ideal.eq_top_iff_one]
            have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
                Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P := by rw [htop]; trivial
            simpa using h1
          have hPMem : MemBlowupBihom gens k_seg P :=
            ⟨hP, hPsat, le_trans hMem.2.2.1 hIP, hPprop⟩
          have hPdim_le : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) ≤ d' + 1 :=
            hdim ▸ projDim_comap_le_of_le hMem.1 hP hIP hPprop
          by_cases hPlt : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom P) < d' + 1
          · exact (ih d' (Nat.lt_succ_self d') P hPMem (le_trans hRoot hIP)
              (Nat.lt_succ_iff.mp hPlt)).2.1 α β hcone
          · exact hprime_bpf P hPMem (le_trans hRoot hIP) hPprime
              (le_antisymm hPdim_le (not_lt.mp hPlt)) α β hcone
        refine ⟨?_, ?_, ?_⟩
        · intro _ Q hQ r hr
          rw [hdim] at hr ⊢
          exact hnef_all I_bihom hMem hRoot hdim Q hQ r hr
        · intro α β hcone
          exact bihom_bpf_of_prime_bpf_and_vanishing hk_seg α β I_bihom hMem.1
            (fun P hP hIP hPprime hPsat p' q' => by
              rcases hprime_all_van α β hcone P hP hIP hPprime hPsat p' q' with ⟨n₀, hn₀⟩
              exact ⟨n₀, fun n hn => hn₀ n hn 1 le_rfl⟩)
            (hprime_all_bpf α β hcone)
        · intro α β hcone
          exact cechH_vanishing_of_prime_vanishing hk_seg α β I_bihom hMem.1
            (hprime_all_van α β hcone)

/-! ### Section 5D: Main Rooted Bivariate Nakai–Moishezon `H¹` Vanishing Theorem -/

/-- **Main Rooted Bivariate Nakai–Moishezon `H¹` Vanishing Theorem
(`bivariate_nakai_H1_vanishing_of_root`):**
For any saturated upward-closed root ideal `I_root` (`MemBlowupBihom gens k_seg I_root`), if every
**prime** 1-dimensional saturated ideal `I_bihom ≥ I_root` with positive horizontal intersection
`A_geom · C > 0` satisfies `(1 + σ) * (E_geom · C) ≤ A_geom · C`, then
`H¹(I_root, O(n(1 - k₀_gen), n)) = 0` for all sufficiently large `n : ℕ`. -/
theorem bivariate_nakai_H1_vanishing_of_root {N M_gen k_seg k₀_gen : ℕ} {σ : ℚ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen) (hσ : 0 < σ)
    (hN' : 1 ≤ weightedSegreDim N M_gen k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0)
    (I_root : Ideal (BihomRing N M_gen))
    (hI_root_mem : MemBlowupBihom gens k_seg I_root)
    (hcurve_horiz : ∀ (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom),
      I_root ≤ I_bihom →
      I_bihom.IsPrime →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom) = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (bihomEulerChar hk_seg I_bihom hMem.1 a (-b) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 < snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom) →
        (1 + (σ : ℝ)) * snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (E_geom k₀_gen)) ≤
          snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 A_geom)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton
        (CechH 1 (bihomSliceModule I_root hI_root_mem.1 k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) := by
  let _ := hgens
  let _ := hgen_ne
  have hcomb := bivariate_combined_induction hk_seg hσ hN' gens I_root hcurve_horiz
    (projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_root))
    I_root hI_root_mem le_rfl le_rfl
  rcases hcomb.2.2 (1 - (k₀_gen : ℤ)) 1 (inAmpleCone_A_sub_E hk_seg hk₀_gen hσ) 0 0 with ⟨n₀, hn₀⟩
  refine ⟨n₀.toNat, fun n hn => ?_⟩
  have hsub := hn₀ (n : ℤ) (by omega) 1 le_rfl
  simpa only [zero_add, mul_one] using hsub

end CombinedInductionClosure

end EllipticLog.BivariateCombinedInduction
