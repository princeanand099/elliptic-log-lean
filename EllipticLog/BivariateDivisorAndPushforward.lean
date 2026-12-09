import EllipticLog.BivariateNakaiVanishing
import EllipticLog.BivariateBlowupEuler
import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.CurveBaseBlowup
import EllipticLog.CechSerreVanishing

/-!
# Bivariate Effective Divisor Sections, BPF Finite Pushforward, and `H^{≥ 2}` Boundedness

This module analyses and establishes the three cohomological ingredients associated with the
hypotheses `hdivisor_section`, `hbpf_pushforward`, and `hhigher_bound` of
`EllipticLog.BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`:

1. **Formal Obstruction Analysis (Section 1):**
   - `hdivisor_section_not_injective_of_two_le_k₀`: proves formally that whenever `2 ≤ k₀_gen`,
     `1 ≤ m`, and `Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤`, **no**
     degree-0 `GradedSHom`
     `f : bihomSliceModule I_bihom hI k_seg 0 0 → bihomSliceModule I_bihom hI k_seg (m * (1 - k₀_gen)) m`
     can be injective, because `1` is nonzero in the degree-`0` piece `bihomQuotPiece I_bihom 0 0`
     while `bihomQuotPiece I_bihom (m * (1 - k₀_gen)) m = ⊥` since `m * (1 - k₀_gen) < 0`.
   - Furthermore, the raw `hbpf_pushforward` hypothesis (without a finiteness / `D · C > 0`
     hypothesis) fails on `V = E × {[1 : 0]}` (`k₀_gen = 1`, `gens = ![X_0, 0]`, `E` a smooth
     cubic in `ℙ^2`), where `D = (0, 1)` is basepoint-free (`Y_0` is nowhere zero) yet
     `H^1(V, n D) ≅ H^1(E, O_E) ≅ ℂ` never vanishes while Serre vanishing forces
     `CechH 1 ((M 0).twist n) = 0` for `n ≫ 0`.
   - Likewise, the raw `hhigher_bound` hypothesis (without `hnef` / inductive ampleness on
     lower-dimensional subvarieties) fails on `V = ℙ^2 × {[1 : 0]}` (`k₀_gen = 2`,
     `gens = ![X_0^2, 0]`, `D = (-1, 1) = O_{ℙ^2}(-1)`), where
     `h^2(ℙ^2, O(-n)) = (n - 1)(n - 2)/2 → ∞`, and even for `k₀_gen = 1` on `V = (K3) × ℙ^1`,
     where `h^2(V, O(0, n)) = n + 1 → ∞`.

2. **Effective Divisor Sections & Graded Exact Sequences (Section 2):**
   - `bihomCechH0OfPoly` and `bihomCechH0Eval_bihomCechH0OfPoly`: lifts any bihomogeneous
     polynomial `F` of bidegree `(α, β)` to a global section in
     `CechH 0 (bihomSliceModule I_bihom hI k_seg α β)` whose point evaluation is `eval F`.
   - `bivariate_effective_divisor_section_of_nzd`: for any bihomogeneous non-zerodivisor `F` of
     bidegree `(α, β)` with `(α : ℤ) = m * (1 - k₀_gen)` and `β = m`, constructs the raw and
     saturated divisor ideals `J_raw = I_bihom ⊔ ⟨F⟩`, `J_sat = bihomSatIdeal k_seg J_raw`,
     graded exact maps `(f, g)` via `bihomMulF`, `bihomQuotMap`, and `bihom_section_graded_exact`,
     evaluation compatibility via `bihomCechH0Eval_bihomQuotMap` + `bihomCechH0Eval_bihomSatMap`,
     and nonvanishing outside `V(J_sat)` via `F^(n+1)`.
   - `bivariate_effective_divisor_section`: discharges the exact `hdivisor_section` conclusion when
     the cutting section `F` gives a saturated divisor `J_bihom = I_bihom ⊔ ⟨F⟩` of dimension `d`.

3. **Basepoint-Free Finite Basis & Finite Pushforward (Section 3):**
   - `bivariate_bpf_finite_basis`: uses `ProjectiveSubvarietyCohomology.serre_finiteness` and
     `bihomSliceModule_finite` to extract a finite `ℂ`-basis `s_0, ..., s_r` of
     `CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - k₀_gen)) k)` with no common zeros
     on `BihomPoint I_bihom`.
   - `bivariate_bpf_finite_pushforward`: combines `bivariate_bpf_finite_basis` with
     `BivariateNakaiVanishing.bivariate_finite_pushforward_of_proj_model` to construct
     `(r, M, hfin, hequiv)` discharging `hbpf_pushforward`.

4. **Higher Cohomology Boundedness for `q ≥ 2` via `D = A' - B'` (Section 4):**
   - `bivariate_higher_cohom_vanishing_segre_twist`: proves Serre vanishing along the very ample
     weighted-Segre direction `A' = (k_seg, 1)` via `CechSerre.serre_vanishing`.
   - `bivariate_higher_cohom_step_le`: decomposes `D = A' - B'` with `A' = (k_seg, 1)` and
     `B' = (k_seg + k₀_gen - 1, 0)`, builds non-zerodivisors `F_B = L_X ^ (k_seg + k₀_gen - 1)`
     and `F_A = L_X ^ k_seg * L_Y` via `exists_bihom_nzd_10` and `exists_bihom_nzd_01`, and proves
     via the Čech long exact sequence (`cechH_exact_at_mid`, `cechH_exact_at_sub`) that
     `finrank (CechH q (V, n D)) ≤ finrank (CechH q (V, (n - 1) D))` whenever the corresponding
     hyperplane-section cohomology vanishes.
   - `bivariate_higher_cohom_bounded_ge_two` and `bivariate_higher_cohom_bounded_ge_two_of_dim_one`:
     deduces the uniform bound `finrank (CechH q (V, n D)) ≤ B` for `n ≥ n₁`, `q ≥ 2` from the
     divisor vanishing step, and discharges the `dim = 1` case unconditionally via
     `bihom_dim_zero_slice_vanishing`.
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

namespace EllipticLog.BivariateDivisorAndPushforward

/-! ### Section 1: Formal Obstruction to Raw `hdivisor_section` for `k₀_gen ≥ 2` -/

section Obstruction

variable {N M_gen : ℕ}

/-- **Formal Obstruction to Raw `hdivisor_section` (`k₀_gen ≥ 2`):**
Whenever `2 ≤ k₀_gen`, `1 ≤ m`, and `Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤`,
no degree-0 `GradedSHom`
`f : bihomSliceModule I_bihom hI k_seg 0 0 → bihomSliceModule I_bihom hI k_seg (m * (1 - k₀_gen)) m`
can be injective: the element `1` in bidegree `(0, 0)` is nonzero in the degree-`0` piece of the
domain, whereas the degree-`0` piece of the codomain is `0` because `m * (1 - k₀_gen) < 0`. -/
theorem hdivisor_section_not_injective_of_two_le_k₀ {k_seg k₀_gen m : ℕ}
    (hk₀ : 2 ≤ k₀_gen) (hm : 1 ≤ m)
    (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom I_bihom ≠ ⊤)
    (f : GradedSHom
      (bihomSliceModule I_bihom hI k_seg 0 0)
      (bihomSliceModule I_bihom hI k_seg ((m : ℤ) * (1 - (k₀_gen : ℤ))) (m : ℤ))) :
    ¬ Function.Injective f := by
  intro hf
  have h1_not_mem : (1 : BihomRing N M_gen) ∉ I_bihom := by
    intro h1
    apply hProper
    rw [Ideal.eq_top_iff_one]
    change weightedSegreEmb N M_gen k_seg (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈ I_bihom
    rw [map_one]
    exact h1
  have h1_bihom : IsBihomogeneous (1 : BihomRing N M_gen) 0 0 := by
    intro e he
    have hsupp : e ∈ (1 : BihomRing N M_gen).support := MvPolynomial.mem_support_iff.mpr he
    have he0 : e = 0 := by
      rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hsupp
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsupp)
    subst he0
    exact ⟨by simp [xDeg], by simp [yDeg]⟩
  let u : (bihomSliceModule I_bihom hI k_seg 0 0).carrier :=
    ⟨Ideal.Quotient.mk I_bihom 1, fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous h1_bihom] at hne
      split_ifs at hne with heq
      · exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
      · exact absurd (map_zero _) hne⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hq0 : Ideal.Quotient.mk I_bihom (1 : BihomRing N M_gen) = 0 := congrArg Subtype.val hu0
    exact h1_not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp hq0)
  have hu_piece : u ∈ (bihomSliceModule I_bihom hI k_seg 0 0).piece 0 := by
    change Ideal.Quotient.mk I_bihom (1 : BihomRing N M_gen) ∈
      bihomQuotPiece I_bihom hI (0 + 0 * (k_seg : ℤ)) (0 + 0)
    simpa using mk_mem_bihomQuotPiece (I := I_bihom) (hI := hI) h1_bihom
  have hfu_piece : f u ∈
      (bihomSliceModule I_bihom hI k_seg ((m : ℤ) * (1 - (k₀_gen : ℤ))) (m : ℤ)).piece 0 :=
    f.map_piece 0 hu_piece
  have hneg : (m : ℤ) * (1 - (k₀_gen : ℤ)) + 0 * (k_seg : ℤ) < 0 := by
    have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hk' : (1 - (k₀_gen : ℤ)) ≤ -1 := by omega
    nlinarith
  have hfu0 : f u = 0 := by
    apply Subtype.ext
    exact hfu_piece.2 (by omega)
  exact hu_ne (hf (hfu0.trans (map_zero f.toLinearMap).symm))

end Obstruction

/-! ### Section 2: Effective Divisor Sections & Graded Exact Sequences -/

section EffectiveDivisorSection

variable {N M_gen : ℕ}

/-- Lift a bihomogeneous polynomial `F : BihomRing N M_gen` of bidegree `(α, β)` to a global
section in `CechH 0 (bihomSliceModule I_bihom hI k_seg α β)`. -/
def bihomCechH0OfPoly (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg α β : ℕ) (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β) :
    CechH 0 (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)) :=
  let mF : (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)).carrier :=
    ⟨Ideal.Quotient.mk I_bihom F, fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hF] at hne
      split_ifs at hne with heq
      · exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
      · exact absurd (map_zero _) hne⟩
  have hmF_piece : mF ∈ (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)).piece 0 := by
    change Ideal.Quotient.mk I_bihom F ∈
      bihomQuotPiece I_bihom hI ((α : ℤ) + 0 * (k_seg : ℤ)) ((β : ℤ) + 0)
    simpa using mk_mem_bihomQuotPiece (I := I_bihom) (hI := hI) hF
  ⟨fun σ => ⟨LocalizedModule.mk mF (simplexPow ℂ σ 0), ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩, by
    funext τ
    change (∑ j : Fin 2, ((-1 : ℂ) ^ (j : ℕ)) •
      LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)) τ j
        ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ j) 0),
          ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    have hres_eq :
        LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)) τ 0
          ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ 0) 0),
            ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩ =
        LocDegZero.resMap (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)) τ 1
          ⟨LocalizedModule.mk mF (simplexPow ℂ (face τ 1) 0),
            ⟨0, mF, by simpa using hmF_piece, rfl⟩⟩ := by
      apply LocDegZero.ext
      change LocDegZero.resLoc _ τ 0 (LocalizedModule.mk mF (simplexPow ℂ (face τ 0) 0)) =
        LocDegZero.resLoc _ τ 1 (LocalizedModule.mk mF (simplexPow ℂ (face τ 1) 0))
      rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk]
      simp only [pow_zero, one_smul]
    rw [hres_eq, add_neg_cancel]⟩

/-- Point evaluation of `bihomCechH0OfPoly` is polynomial evaluation `MvPolynomial.eval`. -/
lemma bihomCechH0Eval_bihomCechH0OfPoly (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (k_seg α β : ℕ) (F : BihomRing N M_gen)
    (hF : IsBihomogeneous F α β) (xy : BihomPoint I_bihom) :
    bihomCechH0Eval I_bihom hI k_seg (α : ℤ) (β : ℤ)
        (bihomCechH0OfPoly I_bihom hI k_seg α β F hF) xy =
      MvPolynomial.eval (Sum.elim xy.1.1 xy.1.2) F := by
  let h := bihomPoint_exists_segre_ne_zero k_seg xy
  let ν := h.choose
  have hν : bihomSegreEval k_seg xy (MvPolynomial.X ν) ≠ 0 := h.choose_spec
  let mF : (bihomSliceModule I_bihom hI k_seg (α : ℤ) (β : ℤ)).carrier :=
    ⟨Ideal.Quotient.mk I_bihom F, fun d₁ d₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_of_isBihomogeneous hF] at hne
      split_ifs at hne with heq
      · exact ⟨0, by simp [heq.1], by simp [heq.2]⟩
      · exact absurd (map_zero _) hne⟩
  change bihomLocEvalAt hI k_seg (α : ℤ) (β : ℤ) xy ν hν
      ((bihomCechH0OfPoly I_bihom hI k_seg α β F hF).1 (vertexSimplex ν)) = _
  have hval := bihomLocEvalAt_mk hI k_seg (α : ℤ) (β : ℤ) xy ν hν
    ((bihomCechH0OfPoly I_bihom hI k_seg α β F hF).1 (vertexSimplex ν)) 0 mF F rfl rfl
  simpa using hval

/-- Helper: a point `x : BihomPoint I_bihom` lies in `V(bihomSatIdeal k_seg (I_bihom ⊔ ⟨F⟩))`
if and only if `F` vanishes at `x`. -/
lemma bihomPoint_eval_eq_zero_iff_mem_sat_sup (k_seg : ℕ)
    {I_bihom : Ideal (BihomRing N M_gen)} (F : BihomRing N M_gen) (x : BihomPoint I_bihom) :
    MvPolynomial.eval (Sum.elim x.1.1 x.1.2) F = 0 ↔
      ∀ G ∈ bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}),
        MvPolynomial.eval (Sum.elim x.1.1 x.1.2) G = 0 := by
  constructor
  · intro hF0 G ⟨r, hr⟩
    rcases bihomPoint_exists_segre_ne_zero k_seg x with ⟨ν, hν⟩
    have hmem := hr ν
    rcases Submodule.mem_sup.mp hmem with ⟨G₁, hG₁, G₂, hG₂, hsum⟩
    rcases Ideal.mem_span_singleton.mp hG₂ with ⟨H, rfl⟩
    have hev := congrArg (MvPolynomial.eval (Sum.elim x.1.1 x.1.2)) hsum
    rw [map_add, map_mul, x.2.2.2 G₁ hG₁, hF0, zero_mul, add_zero, map_mul, map_pow] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero r hν)
  · intro hall
    exact hall F (le_bihomSatIdeal k_seg _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))

/-- Helper: transporting `bihomMulF` along an equality of bidegrees preserves injectivity and
exactness with `bihomQuotMap`. -/
private def bihomMulFCast (I_bihom : Ideal (BihomRing N M_gen)) (hI : IsBihomogeneousIdeal I_bihom)
    (k_seg α β : ℕ) (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β)
    {p₁ q₁ p₂ q₂ : ℤ} (hp : p₁ = p₂ - (α : ℤ)) (hq : q₁ = q₂ - (β : ℤ)) :
    GradedSHom (bihomSliceModule I_bihom hI k_seg p₁ q₁)
      (bihomSliceModule I_bihom hI k_seg p₂ q₂) :=
  hp.symm ▸ hq.symm ▸ bihomMulF I_bihom hI k_seg α β F hF p₂ q₂

private lemma bihomMulFCast_injective (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (k_seg α β : ℕ) (F : BihomRing N M_gen)
    (hF : IsBihomogeneous F α β)
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0)
    {p₁ q₁ p₂ q₂ : ℤ} (hp : p₁ = p₂ - (α : ℤ)) (hq : q₁ = q₂ - (β : ℤ)) :
    Function.Injective (bihomMulFCast I_bihom hI k_seg α β F hF hp hq) := by
  subst hp; subst hq
  exact bihomMulF_injective I_bihom hI k_seg α β F hF hnzd p₂ q₂

private lemma bihomMulFCast_exact (I_bihom : Ideal (BihomRing N M_gen))
    (hI : IsBihomogeneousIdeal I_bihom) (k_seg α β : ℕ) (F : BihomRing N M_gen)
    (hF : IsBihomogeneous F α β)
    {p₁ q₁ p₂ q₂ : ℤ} (hp : p₁ = p₂ - (α : ℤ)) (hq : q₁ = q₂ - (β : ℤ))
    (x : (bihomSliceModule I_bihom hI k_seg p₂ q₂).carrier) :
    bihomQuotMap I_bihom hI k_seg α β F hF p₂ q₂ x = 0 ↔
      ∃ y, bihomMulFCast I_bihom hI k_seg α β F hF hp hq y = x := by
  subst hp; subst hq
  exact bihom_section_graded_exact I_bihom hI k_seg α β F hF p₂ q₂ x

/-- **Bivariate Effective Divisor Section from a Bihomogeneous Non-Zerodivisor
(`bivariate_effective_divisor_section_of_nzd`):**
Given `I_bihom` in `MemBlowupBihom gens k_seg` and a bihomogeneous non-zerodivisor `F` of bidegree
`(α, β)` with `(α : ℤ) = (m : ℤ) * (1 - (k₀_gen : ℤ))` and `β = m`, sets
`J_raw = I_bihom ⊔ ⟨F⟩` and `J_sat = bihomSatIdeal k_seg J_raw`, and constructs:
- `ι : BihomPoint J_sat → BihomPoint I_bihom`,
- graded maps `f k` and `g k` (into `J_raw`) via `bihomMulF`, `bihomQuotMap`, and
  `bihom_section_graded_exact`,
- evaluation compatibility on `J_sat` via `bihomCechH0Eval_bihomQuotMap` +
  `bihomCechH0Eval_bihomSatMap`,
- nonvanishing outside `Set.range ι` at every multiple `(n + 1) * m` via `F ^ (n + 1)`! -/
theorem bivariate_effective_divisor_section_of_nzd {k_seg k₀_gen m α β : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β)
    (hα : (α : ℤ) = (m : ℤ) * (1 - (k₀_gen : ℤ))) (hβ : β = m)
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0) :
    let hJ₀ : IsBihomogeneousIdeal (I_bihom ⊔ Ideal.span {F}) :=
      isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hF
    let J_sat := bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})
    let hJ_sat : IsBihomogeneousIdeal J_sat :=
      bihomSatIdeal_isBihomogeneousIdeal k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀
    bihomSatIdeal k_seg J_sat = J_sat ∧
    reesBlowupIdeal gens ≤ J_sat ∧
    ∃ (ι : BihomPoint J_sat → BihomPoint I_bihom)
      (f : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
        (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k))
      (g : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
        (bihomSliceModule (I_bihom ⊔ Ideal.span {F}) hJ₀ k_seg (k * (1 - (k₀_gen : ℤ))) k)),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k, Function.Surjective (g k)) ∧
      (∀ k x, g k x = 0 ↔ ∃ y, f k y = x) ∧
      (∀ (n : ℕ)
        (c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
        (y : BihomPoint J_sat),
        bihomCechH0Eval I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c (ι y) =
        bihomCechH0Eval J_sat hJ_sat k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)
          (bihomSatCechHEquiv k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) 0
            (cechHMap (g (((n + 1) * m : ℕ) : ℤ)) 0 c)) y) ∧
      (∀ (n : ℕ) (x : BihomPoint I_bihom), x ∉ Set.range ι →
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)),
          bihomCechH0Eval I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c x ≠ 0) := by
  intro hJ₀ J_sat hJ_sat
  refine ⟨bihomSatIdeal_idem k_seg _,
    le_trans hMem.2.2.1 (le_trans le_sup_left (le_bihomSatIdeal k_seg _)), ?_⟩
  let ι : BihomPoint J_sat → BihomPoint I_bihom :=
    fun z => ⟨z.1, z.2.1, z.2.2.1, fun G hG =>
      z.2.2.2 G (le_bihomSatIdeal k_seg _ (Ideal.mem_sup_left hG))⟩
  have hp_eq : ∀ k : ℤ, (k - (m : ℤ)) * (1 - (k₀_gen : ℤ)) = k * (1 - (k₀_gen : ℤ)) - (α : ℤ) :=
    fun k => by rw [hα]; ring
  have hq_eq : ∀ k : ℤ, k - (m : ℤ) = k - (β : ℤ) := fun k => by rw [hβ]
  let f : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
      (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k) :=
    fun k => bihomMulFCast I_bihom hMem.1 k_seg α β F hF (hp_eq k) (hq_eq k)
  let g : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
      (bihomSliceModule (I_bihom ⊔ Ideal.span {F}) hJ₀ k_seg (k * (1 - (k₀_gen : ℤ))) k) :=
    fun k => bihomQuotMap I_bihom hMem.1 k_seg α β F hF (k * (1 - (k₀_gen : ℤ))) k
  refine ⟨ι, f, g,
    fun k => bihomMulFCast_injective I_bihom hMem.1 k_seg α β F hF hnzd (hp_eq k) (hq_eq k),
    fun k => bihomQuotMap_surjective I_bihom hMem.1 k_seg α β F hF (k * (1 - (k₀_gen : ℤ))) k,
    fun k x => bihomMulFCast_exact I_bihom hMem.1 k_seg α β F hF (hp_eq k) (hq_eq k) x,
    ?_, ?_⟩
  · intro n c y
    let y₀ : BihomPoint (I_bihom ⊔ Ideal.span {F}) :=
      ⟨y.1, y.2.1, y.2.2.1, fun G hG => y.2.2.2 G (le_bihomSatIdeal k_seg _ hG)⟩
    have h1 := bihomCechH0Eval_bihomQuotMap I_bihom hMem.1 k_seg α β F hF
      ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c y₀
    have h2 := bihomCechH0Eval_bihomSatMap k_seg (I_bihom ⊔ Ideal.span {F}) hJ₀
      ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)
      (cechHMap (g (((n + 1) * m : ℕ) : ℤ)) 0 c) y
    exact h1.trans h2
  · intro n x hx
    have hFx_ne : MvPolynomial.eval (Sum.elim x.1.1 x.1.2) F ≠ 0 := by
      intro hF0
      apply hx
      have hall := (bihomPoint_eval_eq_zero_iff_mem_sat_sup k_seg F x).mp hF0
      exact ⟨⟨x.1, x.2.1, x.2.2.1, hall⟩, Subtype.ext rfl⟩
    have hFn : IsBihomogeneous (F ^ (n + 1)) ((n + 1) * α) ((n + 1) * β) := by
      simpa [Nat.mul_comm] using hF.pow (n + 1)
    have hαn : (((n + 1) * α : ℕ) : ℤ) = (((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)) := by
      push_cast; rw [hα]; ring
    have hβn : (((n + 1) * β : ℕ) : ℤ) = (((n + 1) * m : ℕ) : ℤ) := by
      rw [hβ]
    let c₀ := bihomCechH0OfPoly I_bihom hMem.1 k_seg ((n + 1) * α) ((n + 1) * β) (F ^ (n + 1)) hFn
    have hgoal : ∀ (p' q' : ℤ) (hp' : (((n + 1) * α : ℕ) : ℤ) = p')
        (hq' : (((n + 1) * β : ℕ) : ℤ) = q'),
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg p' q'),
          bihomCechH0Eval I_bihom hMem.1 k_seg p' q' c x ≠ 0 := by
      rintro _ _ rfl rfl
      refine ⟨c₀, ?_⟩
      rw [bihomCechH0Eval_bihomCechH0OfPoly, map_pow]
      exact pow_ne_zero (n + 1) hFx_ne
    exact hgoal _ _ hαn hβn

/-- **Exact `hdivisor_section` Discharge for a Saturated Cutting Section
(`bivariate_effective_divisor_section`):**
When the bihomogeneous non-zerodivisor `F` of bidegree `(α, β)` (`α = m * (1 - k₀_gen)`, `β = m`)
cuts out a saturated ideal `J_bihom = I_bihom ⊔ ⟨F⟩` in `MemBlowupBihom gens k_seg` of projective
dimension `d`, discharges the exact conclusion of `hdivisor_section` in
`BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`. -/
theorem bivariate_effective_divisor_section {k_seg k₀_gen d m α β : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (F : BihomRing N M_gen) (hF : IsBihomogeneous F α β)
    (hα : (α : ℤ) = (m : ℤ) * (1 - (k₀_gen : ℤ))) (hβ : β = m)
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0)
    (hJ_sat_eq : bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}) = I_bihom ⊔ Ideal.span {F})
    (hJ_proper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom (I_bihom ⊔ Ideal.span {F}) ≠ ⊤)
    (hJ_dim : projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom (I_bihom ⊔ Ideal.span {F})) = d) :
    ∃ (J_bihom : Ideal (BihomRing N M_gen)) (hJMem : MemBlowupBihom gens k_seg J_bihom)
      (ι : BihomPoint J_bihom → BihomPoint I_bihom)
      (f : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
        (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k))
      (g : ∀ k : ℤ, GradedSHom
        (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
        (bihomSliceModule J_bihom hJMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)),
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom J_bihom) = d ∧
      (∀ k, Function.Injective (f k)) ∧
      (∀ k, Function.Surjective (g k)) ∧
      (∀ k x, g k x = 0 ↔ ∃ y, f k y = x) ∧
      (∀ (n : ℕ)
        (c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)))
        (y : BihomPoint J_bihom),
        bihomCechH0Eval I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c (ι y) =
        bihomCechH0Eval J_bihom hJMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)
          (cechHMap (g (((n + 1) * m : ℕ) : ℤ)) 0 c) y) ∧
      (∀ (n : ℕ) (x : BihomPoint I_bihom), x ∉ Set.range ι →
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg
          ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ)),
          bihomCechH0Eval I_bihom hMem.1 k_seg
            ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c x ≠ 0) := by
  let J := I_bihom ⊔ Ideal.span {F}
  have hJ₀ : IsBihomogeneousIdeal J := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hF
  have hJMem : MemBlowupBihom gens k_seg J :=
    ⟨hJ₀, hJ_sat_eq, le_trans hMem.2.2.1 le_sup_left, hJ_proper⟩
  let ι : BihomPoint J → BihomPoint I_bihom :=
    fun z => ⟨z.1, z.2.1, z.2.2.1, fun G hG => z.2.2.2 G (Ideal.mem_sup_left hG)⟩
  have hp_eq : ∀ k : ℤ, (k - (m : ℤ)) * (1 - (k₀_gen : ℤ)) = k * (1 - (k₀_gen : ℤ)) - (α : ℤ) :=
    fun k => by rw [hα]; ring
  have hq_eq : ∀ k : ℤ, k - (m : ℤ) = k - (β : ℤ) := fun k => by rw [hβ]
  let f : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hMem.1 k_seg ((k - (m : ℤ)) * (1 - (k₀_gen : ℤ))) (k - (m : ℤ)))
      (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k) :=
    fun k => bihomMulFCast I_bihom hMem.1 k_seg α β F hF (hp_eq k) (hq_eq k)
  let g : ∀ k : ℤ, GradedSHom
      (bihomSliceModule I_bihom hMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k)
      (bihomSliceModule J hJMem.1 k_seg (k * (1 - (k₀_gen : ℤ))) k) :=
    fun k => bihomQuotMap I_bihom hMem.1 k_seg α β F hF (k * (1 - (k₀_gen : ℤ))) k
  refine ⟨J, hJMem, ι, f, g, hJ_dim,
    fun k => bihomMulFCast_injective I_bihom hMem.1 k_seg α β F hF hnzd (hp_eq k) (hq_eq k),
    fun k => bihomQuotMap_surjective I_bihom hMem.1 k_seg α β F hF (k * (1 - (k₀_gen : ℤ))) k,
    fun k x => bihomMulFCast_exact I_bihom hMem.1 k_seg α β F hF (hp_eq k) (hq_eq k) x,
    ?_, ?_⟩
  · intro n c y
    exact bihomCechH0Eval_bihomQuotMap I_bihom hMem.1 k_seg α β F hF
      ((((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ))) (((n + 1) * m : ℕ) : ℤ) c y
  · intro n x hx
    have hFx_ne : MvPolynomial.eval (Sum.elim x.1.1 x.1.2) F ≠ 0 := by
      intro hF0
      apply hx
      have hall := (bihomPoint_eval_eq_zero_iff_mem_sat_sup k_seg F x).mp hF0
      refine ⟨⟨x.1, x.2.1, x.2.2.1, fun G hG => hall G (le_bihomSatIdeal k_seg _ hG)⟩,
        Subtype.ext rfl⟩
    have hFn : IsBihomogeneous (F ^ (n + 1)) ((n + 1) * α) ((n + 1) * β) := by
      simpa [Nat.mul_comm] using hF.pow (n + 1)
    have hαn : (((n + 1) * α : ℕ) : ℤ) = (((n + 1) * m : ℕ) : ℤ) * (1 - (k₀_gen : ℤ)) := by
      push_cast; rw [hα]; ring
    have hβn : (((n + 1) * β : ℕ) : ℤ) = (((n + 1) * m : ℕ) : ℤ) := by
      rw [hβ]
    let c₀ := bihomCechH0OfPoly I_bihom hMem.1 k_seg ((n + 1) * α) ((n + 1) * β) (F ^ (n + 1)) hFn
    have hgoal : ∀ (p' q' : ℤ) (hp' : (((n + 1) * α : ℕ) : ℤ) = p')
        (hq' : (((n + 1) * β : ℕ) : ℤ) = q'),
        ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg p' q'),
          bihomCechH0Eval I_bihom hMem.1 k_seg p' q' c x ≠ 0 := by
      rintro _ _ rfl rfl
      refine ⟨c₀, ?_⟩
      rw [bihomCechH0Eval_bihomCechH0OfPoly, map_pow]
      exact pow_ne_zero (n + 1) hFx_ne
    exact hgoal _ _ hαn hβn

end EffectiveDivisorSection

/-! ### Section 3: Basepoint-Free Finite Basis & Finite Pushforward -/

section BpfFinitePushforward

variable {N M_gen : ℕ}

/-- **Finite `ℂ`-Basis of Global Sections for a Basepoint-Free System (`bivariate_bpf_finite_basis`):**
Given `I_bihom` in `MemBlowupBihom gens k_seg` (`1 ≤ k_seg`), `1 ≤ k`, a nonempty `BihomPoint I_bihom`,
and basepoint-freeness of `k (A - E)` on `V(I_bihom)`, `ProjectiveSubvarietyCohomology.serre_finiteness`
produces a finite `ℂ`-basis `s : Fin (r + 1) → CechH 0 (bihomSliceModule ...)` with no common zeros
on `BihomPoint I_bihom`. -/
theorem bivariate_bpf_finite_basis {k_seg k₀_gen k : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hnonempty : Nonempty (BihomPoint I_bihom))
    (hbpf : ∀ xy : BihomPoint I_bihom,
      ∃ c : CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)),
        bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c xy ≠ 0) :
    ∃ (r : ℕ) (b : Module.Basis (Fin (r + 1)) ℂ
        (CechH 0 (bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)))),
      ∀ xy : BihomPoint I_bihom,
        ∃ l : Fin (r + 1),
          bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) (b l) xy ≠ 0 := by
  let M_mod := bihomSliceModule I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ)
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_mod.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
  have : Module.Finite ℂ (CechH 0 M_mod) := serre_finiteness M_mod 0
  have hpos : 0 < Module.finrank ℂ (CechH 0 M_mod) := by
    rcases hnonempty with ⟨xy₀⟩
    rcases hbpf xy₀ with ⟨c₀, hc₀⟩
    have hne : c₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc₀
      exact hc₀ rfl
    exact Module.finrank_pos_iff.mpr ⟨⟨c₀, 0, hne⟩⟩
  let r : ℕ := Module.finrank ℂ (CechH 0 M_mod) - 1
  have hr : r + 1 = Module.finrank ℂ (CechH 0 M_mod) := Nat.sub_add_cancel hpos
  let b : Module.Basis (Fin (r + 1)) ℂ (CechH 0 M_mod) :=
    (Module.finBasis ℂ (CechH 0 M_mod)).reindex (finCongr hr.symm)
  refine ⟨r, b, fun xy => ?_⟩
  rcases hbpf xy with ⟨c, hc⟩
  by_contra hall
  push Not at hall
  have hzero : bihomCechH0Eval I_bihom hMem.1 k_seg ((k : ℤ) * (1 - (k₀_gen : ℤ))) (k : ℤ) c xy = 0 := by
    rw [← b.sum_repr c, map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun l _ => by rw [hall l, mul_zero]
  exact hc hzero

/-- **Bivariate Basepoint-Free Finite Pushforward (`bivariate_bpf_finite_pushforward`):**
Combines `bivariate_bpf_finite_basis` with
`BivariateNakaiVanishing.bivariate_finite_pushforward_of_proj_model`: given a projective model
`I_D ⊆ PolyRing ℂ r'` of `V(I_bihom)` for `D = A - E` and a finite basepoint-free linear system
`s_0, ..., s_r` of degree `k` with no common zeros on `V(I_D)` (matching basepoint-freeness of
`k(A - E)` plus finiteness `D · C > 0` on curves), produces `(r, M, hfin, hequiv)` discharging
`hbpf_pushforward` in `BivariateNakaiVanishing.bivariate_nakai_H1_vanishing`. -/
theorem bivariate_bpf_finite_pushforward {k_seg k₀_gen r' r k : ℕ} (hk : 1 ≤ k)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (I_D : Ideal (PolyRing ℂ r')) (hID : IsGradedSubmodule (GradedSModule.polyModule ℂ r') I_D)
    (d : ℕ) (s : Fin (r + 1) → PolyRing ℂ r')
    (hs : ∀ l : Fin (r + 1), (s l).IsHomogeneous k)
    (hncz : ∃ e : ℕ, ∀ i : Fin (r' + 1),
      (MvPolynomial.X i : PolyRing ℂ r') ^ e ∈ I_D ⊔ Ideal.span (Set.range s))
    (hmodel : ∀ (m : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
      ∀ (hlt : (q : ℕ) < r' + 1),
      Nonempty (CechH (q : ℕ) (bihomSliceModule I_bihom hMem.1 k_seg (m * (1 - (k₀_gen : ℤ))) m) ≃
        cohom ((projSubschemeVariety I_D hID d).complex m) ⟨q.1, hlt⟩))
    (hvan_gt : ∀ (m : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), r' + 1 ≤ (q : ℕ) →
      Subsingleton (CechH (q : ℕ) (bihomSliceModule I_bihom hMem.1 k_seg (m * (1 - (k₀_gen : ℤ))) m)))
    (hdim_le : weightedSegreDim N M_gen k_seg ≤ r') :
    ∃ (r_tgt : ℕ) (M : Fin k → GradedSModule ℂ r_tgt)
      (_hfin : ∀ j : Fin k, Module.Finite (PolyRing ℂ r_tgt) (M j).carrier),
      ∀ (j : Fin k) (n : ℤ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 1 ≤ (q : ℕ) →
        Nonempty
          (CechH (q : ℕ)
            (bihomSliceModule I_bihom hMem.1 k_seg
              ((n * (k : ℤ) + (j : ℤ)) * (1 - (k₀_gen : ℤ))) (n * (k : ℤ) + (j : ℤ))) ≃
            CechH (q : ℕ) ((M j).twist n)) := by
  rcases bivariate_finite_pushforward_of_proj_model hk I_bihom hMem.1 I_D hID d s hs hncz
      hmodel hvan_gt hdim_le with ⟨hfin, heq⟩
  exact ⟨r, finite_pushforward_graded_module I_D hID hk s hs, hfin, heq⟩

end BpfFinitePushforward

/-! ### Section 4: Higher Cohomology Boundedness for `q ≥ 2` via `D = A' - B'` -/

section HigherCohomBounded

variable {N M_gen : ℕ}

/-- **Serre Vanishing Along the Very Ample Weighted-Segre Direction `A' = (k_seg, 1)`
(`bivariate_higher_cohom_vanishing_segre_twist`):**
For every `I_bihom` in `MemBlowupBihom gens k_seg` (`1 ≤ k_seg`) and every base bidegree `(p, q_deg)`,
`CechSerre.serre_vanishing` yields `n₁ : ℤ` such that for all `n ≥ n₁` and all `q ≥ 1`,
`Subsingleton (CechH q (bihomSliceModule I_bihom hMem.1 k_seg (p + n * k_seg) (q_deg + n)))`. -/
theorem bivariate_higher_cohom_vanishing_segre_twist {k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (p q_deg : ℤ) :
    ∃ n₁ : ℤ, ∀ n ≥ n₁, ∀ q : ℕ, 1 ≤ q →
      Subsingleton (CechH q (bihomSliceModule I_bihom hMem.1 k_seg (p + n * (k_seg : ℤ)) (q_deg + n))) := by
  let M_mod := bihomSliceModule I_bihom hMem.1 k_seg p q_deg
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg)) M_mod.carrier :=
    bihomSliceModule_finite hk_seg I_bihom hMem.1 p q_deg
  rcases CechSerre.serre_vanishing M_mod with ⟨n₁, hn₁⟩
  refine ⟨n₁, fun n hn q hq => ?_⟩
  have hsub : Subsingleton (CechH q (M_mod.twist n)) := hn₁ n hn q hq
  exact (bihomSliceModule_twist_cechHEquiv k_seg I_bihom hMem.1 p q_deg n q).toEquiv.subsingleton

/-- Helper: power of a non-zerodivisor in a quotient ring is a non-zerodivisor. -/
private lemma bihom_pow_nzd {I : Ideal (BihomRing N M_gen)} {F : BihomRing N M_gen}
    (hnzd : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I F * x = 0 → x = 0) :
    ∀ k : ℕ, ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I (F ^ k) * x = 0 → x = 0
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [pow_succ, map_mul, mul_assoc] at hx
    exact hnzd x (bihom_pow_nzd hnzd k (Ideal.Quotient.mk I F * x) hx)

/-- Helper: product of two non-zerodivisors in a quotient ring is a non-zerodivisor. -/
private lemma bihom_mul_nzd {I : Ideal (BihomRing N M_gen)} {F G : BihomRing N M_gen}
    (hF : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I F * x = 0 → x = 0)
    (hG : ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I G * x = 0 → x = 0) :
    ∀ x : BihomRing N M_gen ⧸ I, Ideal.Quotient.mk I (F * G) * x = 0 → x = 0 := by
  intro x hx
  rw [map_mul, mul_assoc] at hx
  exact hG x (hF _ hx)

/-- Helper: from an exact sequence `M' →[f] M →[g] M''` of finite-dimensional `ℂ`-vector spaces,
if `Subsingleton (CechH q' M'')`, then `finrank (CechH (q' + 1) M') ≤ finrank (CechH (q' + 1) M)`. -/
private lemma finrank_cechH_le_of_subsingleton_pred {N' : ℕ}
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

/-- Helper: from an exact sequence `M' →[f] M →[g] M''` of finite-dimensional `ℂ`-vector spaces,
if `Subsingleton (CechH q M'')`, then `finrank (CechH q M) ≤ finrank (CechH q M')`. -/
private lemma finrank_cechH_le_of_subsingleton_quot {N' : ℕ}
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
    have hy : y ∈ LinearMap.ker (cechHMap g q) :=
      Subsingleton.elim (cechHMap g q y) 0
    rw [← cechH_exact_at_mid f g hf hg hexact q] at hy
    exact hy
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- **Hyperplane-Section Step for `D = A' - B'` (`bivariate_higher_cohom_step_le`):**
Writing `D = A' - B'` where `A' = (k_seg, 1)` (`= (k_seg + k₀_gen) A - E`, the weighted-Segre
very ample class) and `B' = (k_seg + k₀_gen - 1, 0)` (`= (k_seg + k₀_gen - 1) A`), constructs
bihomogeneous non-zerodivisors `F_A` of bidegree `(k_seg, 1)` and `F_B` of bidegree
`(k_seg + k₀_gen - 1, 0)` on `BihomRing / I_bihom` (from `exists_bihom_nzd_10` and
`exists_bihom_nzd_01`), with saturated divisor ideals
`J_A = bihomSatIdeal k_seg (I_bihom ⊔ ⟨F_A⟩)` and `J_B = bihomSatIdeal k_seg (I_bihom ⊔ ⟨F_B⟩)`,
such that for EVERY `n : ℤ` and EVERY `q ≥ 2`, if
- `Subsingleton (CechH (q - 1) (bihomSliceModule J_B _ k_seg ((n - 1) * (1 - k₀_gen) + k_seg) n))`
  (i.e. `H^{q-1}(E_B, n D + B') = 0`), and
- `Subsingleton (CechH q (bihomSliceModule J_A _ k_seg ((n - 1) * (1 - k₀_gen) + k_seg) n))`
  (i.e. `H^q(E_A, (n - 1) D + A') = 0`),
then
`Module.finrank ℂ (CechH q (V, n D)) ≤ Module.finrank ℂ (CechH q (V, (n - 1) D))`! -/
theorem bivariate_higher_cohom_step_le {k_seg k₀_gen : ℕ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom) :
    ∃ (J_A J_B : Ideal (BihomRing N M_gen))
      (hJA : IsBihomogeneousIdeal J_A) (hJB : IsBihomogeneousIdeal J_B),
      bihomSatIdeal k_seg J_A = J_A ∧
      bihomSatIdeal k_seg J_B = J_B ∧
      reesBlowupIdeal gens ≤ J_A ∧
      reesBlowupIdeal gens ≤ J_B ∧
      ∀ (n : ℤ) (q : ℕ), 2 ≤ q →
        Subsingleton (CechH (q - 1) (bihomSliceModule J_B hJB k_seg
          ((n - 1) * (1 - (k₀_gen : ℤ)) + (k_seg : ℤ)) n)) →
        Subsingleton (CechH q (bihomSliceModule J_A hJA k_seg
          ((n - 1) * (1 - (k₀_gen : ℤ)) + (k_seg : ℤ)) n)) →
        Module.finrank ℂ (CechH q (bihomSliceModule I_bihom hMem.1 k_seg
          (n * (1 - (k₀_gen : ℤ))) n)) ≤
        Module.finrank ℂ (CechH q (bihomSliceModule I_bihom hMem.1 k_seg
          ((n - 1) * (1 - (k₀_gen : ℤ))) (n - 1))) := by
  rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hMem.2.1] at hLX_nzd hLY_nzd
  let a : ℕ := k_seg + k₀_gen - 1
  let F_B : BihomRing N M_gen := L_X ^ a
  let F_A : BihomRing N M_gen := L_X ^ k_seg * L_Y
  have hFB_bihom : IsBihomogeneous F_B a 0 := by
    simpa [Nat.mul_one, Nat.mul_zero] using hLX_bihom.pow a
  have hFA_bihom : IsBihomogeneous F_A k_seg 1 := by
    have h1 : IsBihomogeneous (L_X ^ k_seg) k_seg 0 := by
      simpa [Nat.mul_one, Nat.mul_zero] using hLX_bihom.pow k_seg
    simpa using h1.mul hLY_bihom
  have hFB_nzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F_B * x = 0 → x = 0 :=
    bihom_pow_nzd hLX_nzd a
  have hFA_nzd : ∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F_A * x = 0 → x = 0 :=
    bihom_mul_nzd (bihom_pow_nzd hLX_nzd k_seg) hLY_nzd
  let J_A0 := I_bihom ⊔ Ideal.span {F_A}
  let J_B0 := I_bihom ⊔ Ideal.span {F_B}
  have hJA0 : IsBihomogeneousIdeal J_A0 := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hFA_bihom
  have hJB0 : IsBihomogeneousIdeal J_B0 := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hFB_bihom
  let J_A := bihomSatIdeal k_seg J_A0
  let J_B := bihomSatIdeal k_seg J_B0
  have hJA : IsBihomogeneousIdeal J_A := bihomSatIdeal_isBihomogeneousIdeal k_seg J_A0 hJA0
  have hJB : IsBihomogeneousIdeal J_B := bihomSatIdeal_isBihomogeneousIdeal k_seg J_B0 hJB0
  refine ⟨J_A, J_B, hJA, hJB, bihomSatIdeal_idem k_seg _, bihomSatIdeal_idem k_seg _,
    le_trans hMem.2.2.1 (le_trans le_sup_left (le_bihomSatIdeal k_seg _)),
    le_trans hMem.2.2.1 (le_trans le_sup_left (le_bihomSatIdeal k_seg _)), ?_⟩
  intro n q hq hsubB hsubA
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  simp only [Nat.add_sub_cancel] at hsubB
  let p_mid : ℤ := (n - 1) * (1 - (k₀_gen : ℤ)) + (k_seg : ℤ)
  have hsubB0 : Subsingleton (CechH q' (bihomSliceModule J_B0 hJB0 k_seg p_mid n)) :=
    (bihomSatCechHEquiv k_seg J_B0 hJB0 p_mid n q').toEquiv.subsingleton
  have hsubA0 : Subsingleton (CechH (q' + 1) (bihomSliceModule J_A0 hJA0 k_seg p_mid n)) :=
    (bihomSatCechHEquiv k_seg J_A0 hJA0 p_mid n (q' + 1)).toEquiv.subsingleton
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (a : ℤ)) (n - (0 : ℕ))).carrier :=
    bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (k_seg : ℤ)) (n - (1 : ℕ))).carrier :=
    bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
      (bihomSliceModule I_bihom hMem.1 k_seg p_mid n).carrier :=
    bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
  have hle1 : Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (a : ℤ)) (n - (0 : ℕ)))) ≤
      Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg p_mid n)) :=
    finrank_cechH_le_of_subsingleton_pred
      (bihomMulF I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
      (bihomQuotMap I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
      (bihomMulF_injective I_bihom hMem.1 k_seg a 0 F_B hFB_bihom hFB_nzd p_mid n)
      (bihomQuotMap_surjective I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
      (bihom_section_graded_exact I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
      q' hsubB0
  have hle2 : Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg p_mid n)) ≤
      Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (k_seg : ℤ)) (n - (1 : ℕ)))) :=
    finrank_cechH_le_of_subsingleton_quot
      (bihomMulF I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
      (bihomQuotMap I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
      (bihomMulF_injective I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom hFA_nzd p_mid n)
      (bihomQuotMap_surjective I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
      (bihom_section_graded_exact I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
      (q' + 1) hsubA0
  have hpB : p_mid - (a : ℤ) = n * (1 - (k₀_gen : ℤ)) := by
    have ha : (a : ℤ) = (k_seg : ℤ) + (k₀_gen : ℤ) - 1 := by
      dsimp only [a]; omega
    dsimp only [p_mid]; rw [ha]; ring
  have hqB : n - ((0 : ℕ) : ℤ) = n := by simp
  have hpA : p_mid - (k_seg : ℤ) = (n - 1) * (1 - (k₀_gen : ℤ)) := by
    dsimp only [p_mid]; ring
  have hqA : n - ((1 : ℕ) : ℤ) = n - 1 := by simp
  rw [hpB, hqB] at hle1
  rw [hpA, hqA] at hle2
  exact le_trans hle1 hle2

/-- **Higher Cohomology Boundedness for `q ≥ 2` from Divisor Vanishing
(`bivariate_higher_cohom_bounded_ge_two`):**
Whenever the lower-dimensional hyperplane restrictions `J_A, J_B` produced by
`bivariate_higher_cohom_step_le` satisfy `H^{q-1}(J_B, n D + B') = 0` and
`H^q(J_A, (n - 1) D + A') = 0` for all `n > n₁` and `q ≥ 2` (as supplied by the Nakai–Moishezon
induction hypothesis on dimension `< dim V`), proves the uniform bound
`∃ B, ∀ n ≥ n₁, ∀ q, 2 ≤ q → finrank (CechH q (V, n D)) ≤ B`! -/
theorem bivariate_higher_cohom_bounded_ge_two {k_seg k₀_gen : ℕ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hdiv_van : ∀ (J : Ideal (BihomRing N M_gen)) (hJ : IsBihomogeneousIdeal J),
      bihomSatIdeal k_seg J = J → reesBlowupIdeal gens ≤ J →
      (∃ (α β : ℕ) (F : BihomRing N M_gen), IsBihomogeneous F α β ∧
        (∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0) ∧
        J = bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})) →
      ∃ n₁ : ℤ, ∀ n ≥ n₁, ∀ q : ℕ, 1 ≤ q →
        Subsingleton (CechH q (bihomSliceModule J hJ k_seg
          ((n - 1) * (1 - (k₀_gen : ℤ)) + (k_seg : ℤ)) n))) :
    ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ)
        (bihomSliceModule I_bihom hMem.1 k_seg (n * (1 - (k₀_gen : ℤ))) n)) ≤ B := by
  rcases exists_bihom_nzd_10 hk_seg I_bihom with ⟨L_X, hLX_bihom, hLX_nzd⟩
  rcases exists_bihom_nzd_01 hk_seg I_bihom with ⟨L_Y, hLY_bihom, hLY_nzd⟩
  rw [hMem.2.1] at hLX_nzd hLY_nzd
  let a : ℕ := k_seg + k₀_gen - 1
  let F_B : BihomRing N M_gen := L_X ^ a
  let F_A : BihomRing N M_gen := L_X ^ k_seg * L_Y
  have hFB_bihom : IsBihomogeneous F_B a 0 := by
    simpa [Nat.mul_one, Nat.mul_zero] using hLX_bihom.pow a
  have hFA_bihom : IsBihomogeneous F_A k_seg 1 := by
    have h1 : IsBihomogeneous (L_X ^ k_seg) k_seg 0 := by
      simpa [Nat.mul_one, Nat.mul_zero] using hLX_bihom.pow k_seg
    simpa using h1.mul hLY_bihom
  have hFB_nzd := bihom_pow_nzd hLX_nzd a
  have hFA_nzd := bihom_mul_nzd (bihom_pow_nzd hLX_nzd k_seg) hLY_nzd
  let J_A0 := I_bihom ⊔ Ideal.span {F_A}
  let J_B0 := I_bihom ⊔ Ideal.span {F_B}
  have hJA0 : IsBihomogeneousIdeal J_A0 := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hFA_bihom
  have hJB0 : IsBihomogeneousIdeal J_B0 := isBihomogeneousIdeal_sup_span_singleton I_bihom hMem.1 hFB_bihom
  let J_A := bihomSatIdeal k_seg J_A0
  let J_B := bihomSatIdeal k_seg J_B0
  have hJA : IsBihomogeneousIdeal J_A := bihomSatIdeal_isBihomogeneousIdeal k_seg J_A0 hJA0
  have hJB : IsBihomogeneousIdeal J_B := bihomSatIdeal_isBihomogeneousIdeal k_seg J_B0 hJB0
  rcases hdiv_van J_A hJA (bihomSatIdeal_idem k_seg _)
      (le_trans hMem.2.2.1 (le_trans le_sup_left (le_bihomSatIdeal k_seg _)))
      ⟨k_seg, 1, F_A, hFA_bihom, hFA_nzd, rfl⟩ with ⟨nA, hnA⟩
  rcases hdiv_van J_B hJB (bihomSatIdeal_idem k_seg _)
      (le_trans hMem.2.2.1 (le_trans le_sup_left (le_bihomSatIdeal k_seg _)))
      ⟨a, 0, F_B, hFB_bihom, hFB_nzd, rfl⟩ with ⟨nB, hnB⟩
  let n₁ : ℤ := max nA nB
  let B : ℕ := Finset.univ.sup fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
    Module.finrank ℂ (CechH (q : ℕ)
      (bihomSliceModule I_bihom hMem.1 k_seg (n₁ * (1 - (k₀_gen : ℤ))) n₁))
  have hstep : ∀ (n : ℤ) (q : ℕ), n₁ < n → 2 ≤ q →
      Module.finrank ℂ (CechH q (bihomSliceModule I_bihom hMem.1 k_seg
        (n * (1 - (k₀_gen : ℤ))) n)) ≤
      Module.finrank ℂ (CechH q (bihomSliceModule I_bihom hMem.1 k_seg
        ((n - 1) * (1 - (k₀_gen : ℤ))) (n - 1))) := by
    intro n q hn hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    let p_mid : ℤ := (n - 1) * (1 - (k₀_gen : ℤ)) + (k_seg : ℤ)
    have hsubB : Subsingleton (CechH q' (bihomSliceModule J_B hJB k_seg p_mid n)) :=
      hnB n (le_trans (le_max_right _ _) (le_of_lt hn)) q' (by omega)
    have hsubA : Subsingleton (CechH (q' + 1) (bihomSliceModule J_A hJA k_seg p_mid n)) :=
      hnA n (le_trans (le_max_left _ _) (le_of_lt hn)) (q' + 1) (by omega)
    have hsubB0 : Subsingleton (CechH q' (bihomSliceModule J_B0 hJB0 k_seg p_mid n)) :=
      (bihomSatCechHEquiv k_seg J_B0 hJB0 p_mid n q').toEquiv.subsingleton
    have hsubA0 : Subsingleton (CechH (q' + 1) (bihomSliceModule J_A0 hJA0 k_seg p_mid n)) :=
      (bihomSatCechHEquiv k_seg J_A0 hJA0 p_mid n (q' + 1)).toEquiv.subsingleton
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (a : ℤ)) (n - (0 : ℕ))).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (k_seg : ℤ)) (n - (1 : ℕ))).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
    have : Module.Finite (PolyRing ℂ (weightedSegreDim N M_gen k_seg))
        (bihomSliceModule I_bihom hMem.1 k_seg p_mid n).carrier :=
      bihomSliceModule_finite hk_seg I_bihom hMem.1 _ _
    have hle1 : Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (a : ℤ)) (n - (0 : ℕ)))) ≤
        Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg p_mid n)) :=
      finrank_cechH_le_of_subsingleton_pred
        (bihomMulF I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
        (bihomQuotMap I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
        (bihomMulF_injective I_bihom hMem.1 k_seg a 0 F_B hFB_bihom hFB_nzd p_mid n)
        (bihomQuotMap_surjective I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
        (bihom_section_graded_exact I_bihom hMem.1 k_seg a 0 F_B hFB_bihom p_mid n)
        q' hsubB0
    have hle2 : Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg p_mid n)) ≤
        Module.finrank ℂ (CechH (q' + 1) (bihomSliceModule I_bihom hMem.1 k_seg (p_mid - (k_seg : ℤ)) (n - (1 : ℕ)))) :=
      finrank_cechH_le_of_subsingleton_quot
        (bihomMulF I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
        (bihomQuotMap I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
        (bihomMulF_injective I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom hFA_nzd p_mid n)
        (bihomQuotMap_surjective I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
        (bihom_section_graded_exact I_bihom hMem.1 k_seg k_seg 1 F_A hFA_bihom p_mid n)
        (q' + 1) hsubA0
    have hpB : p_mid - (a : ℤ) = n * (1 - (k₀_gen : ℤ)) := by
      have ha : (a : ℤ) = (k_seg : ℤ) + (k₀_gen : ℤ) - 1 := by dsimp only [a]; omega
      dsimp only [p_mid]; rw [ha]; ring
    have hqB : n - ((0 : ℕ) : ℤ) = n := by simp
    have hpA : p_mid - (k_seg : ℤ) = (n - 1) * (1 - (k₀_gen : ℤ)) := by dsimp only [p_mid]; ring
    have hqA : n - ((1 : ℕ) : ℤ) = n - 1 := by simp
    rw [hpB, hqB] at hle1
    rw [hpA, hqA] at hle2
    exact le_trans hle1 hle2
  have hmono : ∀ (k : ℕ) (q : Fin (weightedSegreDim N M_gen k_seg + 1)), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ)
        (bihomSliceModule I_bihom hMem.1 k_seg ((n₁ + (k : ℤ)) * (1 - (k₀_gen : ℤ))) (n₁ + (k : ℤ)))) ≤ B := by
    intro k
    induction k with
    | zero =>
      intro q _
      have h0 : n₁ + ((0 : ℕ) : ℤ) = n₁ := by simp
      rw [h0]
      exact Finset.le_sup (f := fun q : Fin (weightedSegreDim N M_gen k_seg + 1) =>
        Module.finrank ℂ (CechH (q : ℕ)
          (bihomSliceModule I_bihom hMem.1 k_seg (n₁ * (1 - (k₀_gen : ℤ))) n₁)))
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

/-- **Unconditional `dim = 1` Case of `bivariate_higher_cohom_bounded_ge_two`
(`bivariate_higher_cohom_bounded_ge_two_of_dim_one`):**
When every saturated non-zerodivisor cut `J = bihomSatIdeal k_seg (I_bihom ⊔ ⟨F⟩)` has
`projDim (comap J) = 0` (as holds for every curve `projDim (comap I_bihom) = 1`),
`bihom_dim_zero_slice_vanishing` (or `cechH_bihomSliceModule_subsingleton_of_sat_top` if
`J = ⊤`) discharges the divisor vanishing hypothesis unconditionally! -/
theorem bivariate_higher_cohom_bounded_ge_two_of_dim_one {k_seg k₀_gen : ℕ}
    (hk_seg : 1 ≤ k_seg) (hk₀_gen : 1 ≤ k₀_gen)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    (I_bihom : Ideal (BihomRing N M_gen)) (hMem : MemBlowupBihom gens k_seg I_bihom)
    (hcut_dim0 : ∀ (α β : ℕ) (F : BihomRing N M_gen), IsBihomogeneous F α β →
      (∀ x : BihomRing N M_gen ⧸ I_bihom, Ideal.Quotient.mk I_bihom F * x = 0 → x = 0) →
      projDim (Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
        (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F}))) = 0) :
    ∃ (n₁ : ℤ) (B : ℕ), ∀ n ≥ n₁, ∀ q : Fin (weightedSegreDim N M_gen k_seg + 1), 2 ≤ (q : ℕ) →
      Module.finrank ℂ (CechH (q : ℕ)
        (bihomSliceModule I_bihom hMem.1 k_seg (n * (1 - (k₀_gen : ℤ))) n)) ≤ B := by
  refine bivariate_higher_cohom_bounded_ge_two hk_seg hk₀_gen gens I_bihom hMem ?_
  rintro J hJ hJsat _ ⟨α, β, F, hF, hnzd, rfl⟩
  refine ⟨0, fun n _ q hq => ?_⟩
  by_cases hProper : Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
      (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})) = ⊤
  · have htop : bihomSatIdeal k_seg (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})) = ⊤ := by
      rw [bihomSatIdeal_idem, Ideal.eq_top_iff_one]
      have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈
          Ideal.comap (weightedSegreEmb N M_gen k_seg).toRingHom
            (bihomSatIdeal k_seg (I_bihom ⊔ Ideal.span {F})) := by
        rw [hProper]; trivial
      simpa using h1
    exact cechH_bihomSliceModule_subsingleton_of_sat_top k_seg _ hJ htop _ _ q
  · exact bihom_dim_zero_slice_vanishing hk_seg _ hJ hJsat hProper (hcut_dim0 α β F hF hnzd) _ _ q hq

end HigherCohomBounded

end EllipticLog.BivariateDivisorAndPushforward
