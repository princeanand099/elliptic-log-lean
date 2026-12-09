import EllipticLog.InvariantFrame
import EllipticLog.NormalBasis
import EllipticLog.WeightedBezout
import EllipticLog.CurveInequalityCore
import EllipticLog.FunctionFieldZeroPole
import EllipticLog.SimplexAsymptotics
import EllipticLog.SimplexMomentAsymptotics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Proposition 4.5: The Elliptic Curve Inequality (Section 4.4)

This module assembles **Proposition 4.5 (The Elliptic Curve Inequality)** Steps 1–4 of
*Irrationality Exponents of Real Elliptic Logarithms* strictly on top of Mathlib and the
preceding modules:

1. **Step 1 (`exists_nonzero_auxiliary_section`):**
   Constructs the finite-dimensional `ℂ`-subspace `polarSectionSubmodule` (`S_W(N)`) of
   `MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)`, exhibits its explicit `ℂ`-basis
   indexed by `polarSectionIndexSet`, and proves using `InvariantFrame.card_polarBasisFinset`,
   `SimplexAsymptotics.weightedSimplex_card_ge`, and
   `SimplexMomentAsymptotics.weightedSimplex_card_le_add` that under
   `(1 + 3 * σ)^(m + 1) * K * (w₀ / v₀) * θ^m < 1`, for all sufficiently large `N`,
   `K * |I_V((1 + 3 * σ) * N)| < finrank ℂ S_W(N)`. Consequently, every `ℂ`-linear jet
   evaluation map `ev : S_W(N) →ₗ[ℂ] (Fin K × I_V((1 + 3 * σ) * N) → ℂ)` has a nonzero
   kernel element `F_N ∈ S_W(N)`.
2. **Step 2 (`deriv_vanishes_on_curve`):**
   Combines `CurveInequalityCore.step2_margin_ineq` and
   `InvariantFrame.inPolarSectionSpace_frameIter_costV` to show that if `d_W < (1 + σ) * H_sum`
   and `F_N ∈ S_W(N)`, then for every `γ` with `cost_V(γ) ≤ τ * N`,
   `D^γ F_N ∈ S_W((1 + (w₀ / v₀) * τ) * N)` and
   `(1 + (w₀ / v₀) * τ) * N * d_W < (1 + 3 * σ - τ) * N * H_sum`, forcing `D^γ F_N ≡ 0`
   on `Γ`.
3. **Step 3 (`exists_persistent_dimension`):**
   Applies the pigeonhole principle (`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`) to any
   descending chain of `m + 3` varieties/subspaces `V_0 ⊇ V_1 ⊇ ... ⊇ V_{m + 2}` with
   `1 ≤ dim(V_r) ≤ m` to produce `r < m + 2` with `dim(V_r) = dim(V_{r + 1})`.
4. **Full Proposition 4.5 Assembly (`elliptic_curve_inequality_assembled`):**
   Combines Steps 1–3 with `NormalBasis.normalBasis_dichotomy`,
   `WeightedBezout.lemma_4_3_eq_4_7`, `FunctionFieldZeroPole.not_exact_of_holomorphic_nonzero`,
   and `CurveInequalityCore.step4_single_fiber_contradiction` to deduce
   `d_W ≥ (1 + σ) * H_sum`.
-/

noncomputable section

namespace EllipticLog.EllipticCurveInequality

open Finset
open scoped Classical
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.CurveInequalityCore
open EllipticLog.SimplexAsymptotics
open EllipticLog.SimplexMomentAsymptotics

/-! ### Step 1: Polar Section Space `S_W(N)`, Explicit Basis, and Auxiliary Function -/

section Step1AuxiliaryFunction

/-- Scalar multiplication by `c : ℂ` does not increase `polarWeight`. -/
lemma polarWeight_ofBase_mul_le {A B : ℂ} (c : ℂ) (u : WeierstrassCoordRing ℂ A B) :
    WeierstrassCoordRing.polarWeight (WeierstrassCoordRing.ofBase A B c * u) ≤
      WeierstrassCoordRing.polarWeight u := by
  unfold WeierstrassCoordRing.polarWeight
  have hp : (WeierstrassCoordRing.ofBase A B c * u).p = Polynomial.C c * u.p := by
    simp [WeierstrassCoordRing.ofBase]
  have hq : (WeierstrassCoordRing.ofBase A B c * u).q = Polynomial.C c * u.q := by
    simp [WeierstrassCoordRing.ofBase]
  rw [hp, hq]
  refine max_le ?_ ?_
  · have hdeg : (Polynomial.C c * u.p).natDegree ≤ u.p.natDegree :=
      Polynomial.natDegree_C_mul_le c u.p
    omega
  · by_cases hcq : Polynomial.C c * u.q = 0
    · simp [hcq]
    · have huq : u.q ≠ 0 := by intro h; apply hcq; simp [h]
      simp only [hcq, huq, ↓reduceIte]
      have hdeg : (Polynomial.C c * u.q).natDegree ≤ u.q.natDegree :=
        Polynomial.natDegree_C_mul_le c u.q
      omega

/-- The polar section space `S_W(N)` as a `ℂ`-submodule of
`MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)`. -/
def polarSectionSubmodule (A B : ℂ) {m : ℕ} (w₀ : ℝ) (hw₀ : 0 ≤ w₀)
    (w : Fin m → ℝ) (N : ℝ) :
    Submodule ℂ (MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) where
  carrier := {P | InPolarSectionSpace w₀ w N P}
  zero_mem' := inPolarSectionSpace_zero w₀ w N
  add_mem' := fun hP hQ => inPolarSectionSpace_add hw₀ hP hQ
  smul_mem' := fun c P hP => by
    intro d hd
    have hcoeff : (c • P).coeff d = WeierstrassCoordRing.ofBase A B c * P.coeff d := by
      rw [MvPolynomial.coeff_smul, Algebra.smul_def]
      rfl
    rw [hcoeff] at hd ⊢
    have hPd : P.coeff d ≠ 0 := by
      intro h0
      apply hd
      simp [h0]
    have h1 := hP d hPd
    have hwt : (WeierstrassCoordRing.polarWeight
        (WeierstrassCoordRing.ofBase A B c * P.coeff d) : ℝ) ≤
        (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ) := by
      exact_mod_cast polarWeight_ofBase_mul_le c (P.coeff d)
    nlinarith

/-- The finite index set of elliptic-polynomial polar basis monomials for `S_W(N)`:
pairs `(d, (a₀, b))` with `∑ w_i d_i ≤ N` and `2 a₀ + 3 b ≤ ⌊(N - ∑ w_i d_i) / w₀⌋`. -/
def polarSectionIndexSet {m : ℕ} (w₀ : ℝ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (N : ℝ) :
    Finset (Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) :=
  (weightedSimplex w hw N).sigma fun d =>
    polarBasisFinset (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀))

/-- The elliptic-polynomial polar basis element corresponding to `(d, (a₀, b))`:
`x^{a₀} · y^b · X^d`. -/
def polarBasisElem (A B : ℂ) {m : ℕ} (d : Fin m → ℕ) (ab : ℕ × Fin 2) :
    MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B) :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d)
    (if ab.2 = 0 then ⟨Polynomial.X ^ ab.1, 0⟩ else ⟨0, Polynomial.X ^ ab.1⟩)

lemma polarWeight_polarBasisCoeff (A B : ℂ) (ab : ℕ × Fin 2) :
    WeierstrassCoordRing.polarWeight
      (if ab.2 = 0 then (⟨Polynomial.X ^ ab.1, 0⟩ : WeierstrassCoordRing ℂ A B)
        else ⟨0, Polynomial.X ^ ab.1⟩) =
      2 * ab.1 + 3 * ab.2.val := by
  unfold WeierstrassCoordRing.polarWeight
  rcases ab with ⟨a₀, b⟩
  fin_cases b
  · simp
  · have hne : (Polynomial.X : Polynomial ℂ) ^ a₀ ≠ 0 := pow_ne_zero a₀ Polynomial.X_ne_zero
    simp [hne]

lemma polarBasisElem_mem_polarSectionSubmodule (A B : ℂ) {m : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {N : ℝ} (hN : 0 ≤ N)
    (idx : {s // s ∈ polarSectionIndexSet w₀ w hw N}) :
    polarBasisElem A B idx.1.1 idx.1.2 ∈ polarSectionSubmodule A B w₀ hw₀.le w N := by
  intro d hd
  unfold polarBasisElem at hd ⊢
  rw [MvPolynomial.coeff_monomial] at hd ⊢
  by_cases hdeq : Finsupp.equivFunOnFinite.symm idx.1.1 = d
  · simp only [hdeq, ↓reduceIte] at hd ⊢
    subst hdeq
    rw [polarWeight_polarBasisCoeff]
    have hmem := Finset.mem_sigma.mp idx.2
    have hd_sum : ∑ i : Fin m, w i * (idx.1.1 i : ℝ) ≤ N :=
      (mem_weightedSimplex hN idx.1.1).mp hmem.1
    have hab : 2 * idx.1.2.1 + 3 * idx.1.2.2.val ≤
        Nat.floor ((N - ∑ i : Fin m, w i * (idx.1.1 i : ℝ)) / w₀) :=
      mem_polarBasisFinset.mp hmem.2
    have hfl : ((Nat.floor ((N - ∑ i : Fin m, w i * (idx.1.1 i : ℝ)) / w₀) : ℕ) : ℝ) ≤
        (N - ∑ i : Fin m, w i * (idx.1.1 i : ℝ)) / w₀ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hd_sum) hw₀.le)
    have hab_real : ((2 * idx.1.2.1 + 3 * idx.1.2.2.val : ℕ) : ℝ) ≤
        (N - ∑ i : Fin m, w i * (idx.1.1 i : ℝ)) / w₀ :=
      le_trans (by exact_mod_cast hab) hfl
    have hmul : w₀ * ((2 * idx.1.2.1 + 3 * idx.1.2.2.val : ℕ) : ℝ) ≤
        N - ∑ i : Fin m, w i * (idx.1.1 i : ℝ) := by
      have := (le_div_iff₀ hw₀).mp hab_real
      linarith
    have hsum_eq : ∑ i : Fin m, w i * ((Finsupp.equivFunOnFinite.symm idx.1.1) i : ℝ) =
        ∑ i : Fin m, w i * (idx.1.1 i : ℝ) := rfl
    rw [hsum_eq]
    linarith
  · simp only [hdeq, ↓reduceIte] at hd
    exact absurd rfl hd

/-- Explicit `ℂ`-basis of `polarSectionSubmodule A B w₀ hw₀.le w N`, establishing both
finite-dimensionality and the exact `finrank` formula. -/
theorem polarSectionSubmodule_finrank (A B : ℂ) {m : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {N : ℝ} (hN : 0 ≤ N) :
    Module.Finite ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) ∧
    Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) =
      (polarSectionIndexSet w₀ w hw N).card := by
  let ι := {s // s ∈ polarSectionIndexSet w₀ w hw N}
  let v : ι → polarSectionSubmodule A B w₀ hw₀.le w N :=
    fun idx => ⟨polarBasisElem A B idx.1.1 idx.1.2,
      polarBasisElem_mem_polarSectionSubmodule A B hw₀ hw hN idx⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have hval : (∑ j : ι, c j • (v j : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    let d₀ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm idx.1.1
    have hcoeff0 : (∑ j : ι, c j • (v j : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))).coeff d₀ = 0 := by
      simp [hval]
    rw [mvPoly_coeff_sum] at hcoeff0
    have hterm : ∀ j : ι,
        (c j • (v j : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B))).coeff d₀ =
        if j.1.1 = idx.1.1 then
          (if j.1.2.2 = 0 then ⟨Polynomial.C (c j) * Polynomial.X ^ j.1.2.1, 0⟩
            else ⟨0, Polynomial.C (c j) * Polynomial.X ^ j.1.2.1⟩)
        else 0 := by
      intro j
      rw [MvPolynomial.coeff_smul]
      change WeierstrassCoordRing.ofBase A B (c j) * (polarBasisElem A B j.1.1 j.1.2).coeff d₀ = _
      unfold polarBasisElem
      rw [MvPolynomial.coeff_monomial]
      have heq_iff : Finsupp.equivFunOnFinite.symm j.1.1 = d₀ ↔ j.1.1 = idx.1.1 :=
        Finsupp.equivFunOnFinite.symm.injective.eq_iff
      by_cases hj : j.1.1 = idx.1.1
      · have hj' : Finsupp.equivFunOnFinite.symm j.1.1 = d₀ := heq_iff.mpr hj
        simp only [hj', ↓reduceIte]
        simp only [hj, ↓reduceIte]
        split_ifs <;> (apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase])
      · have hj' : Finsupp.equivFunOnFinite.symm j.1.1 ≠ d₀ := fun h => hj (heq_iff.mp h)
        simp only [hj', hj, ↓reduceIte, mul_zero]
    simp_rw [hterm] at hcoeff0
    rcases hidx_eq : idx.1 with ⟨d_idx, ⟨a₀, b₀⟩⟩
    fin_cases b₀
    · -- Extract `p`-component coefficient of `X^a₀`.
      have hp0 : (∑ j : ι,
          if j.1.1 = idx.1.1 then
            (if j.1.2.2 = 0 then (⟨Polynomial.C (c j) * Polynomial.X ^ j.1.2.1, 0⟩ : WeierstrassCoordRing ℂ A B)
              else ⟨0, Polynomial.C (c j) * Polynomial.X ^ j.1.2.1⟩)
          else 0).p.coeff a₀ = 0 := by
        rw [hcoeff0]; simp
      have hp_sum : ∀ (s : Finset ι) (f : ι → WeierstrassCoordRing ℂ A B),
          (∑ j ∈ s, f j).p = ∑ j ∈ s, (f j).p := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_p, ih]
      rw [hp_sum, Polynomial.finsetSum_coeff] at hp0
      have hsingle : (∑ j : ι,
          (if j.1.1 = idx.1.1 then
            (if j.1.2.2 = 0 then (⟨Polynomial.C (c j) * Polynomial.X ^ j.1.2.1, 0⟩ : WeierstrassCoordRing ℂ A B)
              else ⟨0, Polynomial.C (c j) * Polynomial.X ^ j.1.2.1⟩)
          else 0).p.coeff a₀) = c idx := by
        rw [Finset.sum_eq_single idx]
        · rw [hidx_eq]
          simp
        · intro j _ hji
          by_cases hjd : j.1.1 = idx.1.1
          · simp only [hjd, ↓reduceIte]
            by_cases hjb : j.1.2.2 = 0
            · simp only [hjb, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
              have hja : a₀ ≠ j.1.2.1 := by
                intro haeq
                apply hji
                apply Subtype.ext
                rcases hj_eq : j.1 with ⟨jd, ⟨ja, jb⟩⟩
                rw [hidx_eq]
                rw [hj_eq] at hjd hjb haeq
                simp only at hjd hjb haeq
                rw [hidx_eq] at hjd
                simp only at hjd
                subst hjd; subst hjb; subst haeq
                rfl
              simp [hja]
            · simp [hjb]
          · simp [hjd]
        · intro h; exact absurd (Finset.mem_univ idx) h
      rw [hsingle] at hp0
      exact hp0
    · -- Extract `q`-component coefficient of `X^a₀`.
      have hq0 : (∑ j : ι,
          if j.1.1 = idx.1.1 then
            (if j.1.2.2 = 0 then (⟨Polynomial.C (c j) * Polynomial.X ^ j.1.2.1, 0⟩ : WeierstrassCoordRing ℂ A B)
              else ⟨0, Polynomial.C (c j) * Polynomial.X ^ j.1.2.1⟩)
          else 0).q.coeff a₀ = 0 := by
        rw [hcoeff0]; simp
      have hq_sum : ∀ (s : Finset ι) (f : ι → WeierstrassCoordRing ℂ A B),
          (∑ j ∈ s, f j).q = ∑ j ∈ s, (f j).q := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_q, ih]
      rw [hq_sum, Polynomial.finsetSum_coeff] at hq0
      have hsingle : (∑ j : ι,
          (if j.1.1 = idx.1.1 then
            (if j.1.2.2 = 0 then (⟨Polynomial.C (c j) * Polynomial.X ^ j.1.2.1, 0⟩ : WeierstrassCoordRing ℂ A B)
              else ⟨0, Polynomial.C (c j) * Polynomial.X ^ j.1.2.1⟩)
          else 0).q.coeff a₀) = c idx := by
        rw [Finset.sum_eq_single idx]
        · rw [hidx_eq]
          simp
        · intro j _ hji
          by_cases hjd : j.1.1 = idx.1.1
          · simp only [hjd, ↓reduceIte]
            by_cases hjb : j.1.2.2 = 0
            · simp [hjb]
            · simp only [hjb, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
              have hja : a₀ ≠ j.1.2.1 := by
                intro haeq
                apply hji
                apply Subtype.ext
                rcases hj_eq : j.1 with ⟨jd, ⟨ja, jb⟩⟩
                rw [hidx_eq]
                rw [hj_eq] at hjd hjb haeq
                simp only at hjd hjb haeq
                rw [hidx_eq] at hjd
                simp only at hjd
                have hjb1 : jb = 1 := by fin_cases jb <;> simp_all
                subst hjd; subst hjb1; subst haeq
                rfl
              simp [hja]
          · simp [hjd]
        · intro h; exact absurd (Finset.mem_univ idx) h
      rw [hsingle] at hq0
      exact hq0
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨P, hP⟩ _
    suffices hmem_val : ∀ d ∈ P.support,
        ∃ x ∈ Submodule.span ℂ (Set.range v),
          (x : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
            MvPolynomial.monomial d (P.coeff d) by
      choose f hf_mem hf_eq using hmem_val
      have hsum_mem : (∑ d ∈ P.support.attach, f d.1 d.2) ∈ Submodule.span ℂ (Set.range v) :=
        Submodule.sum_mem _ fun d _ => hf_mem d.1 d.2
      have hsum_eq : (∑ d ∈ P.support.attach, f d.1 d.2) = ⟨P, hP⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change ∑ d ∈ P.support.attach, (f d.1 d.2 : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) = P
        conv_rhs => rw [MvPolynomial.as_sum P]
        rw [← Finset.sum_attach P.support (fun d => MvPolynomial.monomial d (P.coeff d))]
        exact Finset.sum_congr rfl fun d _ => hf_eq d.1 d.2
      rwa [← hsum_eq]
    intro d hd
    have hPd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hbd := hP d hPd
    set dfun : Fin m → ℕ := fun i => d i
    have hsum_le : ∑ i : Fin m, w i * (dfun i : ℝ) ≤ N := by
      have hnn : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ) :=
        mul_nonneg hw₀.le (Nat.cast_nonneg _)
      linarith
    have hdfun_mem : dfun ∈ weightedSimplex w hw N := (mem_weightedSimplex hN dfun).mpr hsum_le
    set D : ℕ := Nat.floor ((N - ∑ i : Fin m, w i * (dfun i : ℝ)) / w₀)
    have hwt_le_D : WeierstrassCoordRing.polarWeight (P.coeff d) ≤ D := by
      apply Nat.le_floor
      rw [le_div_iff₀ hw₀]
      linarith
    set p := (P.coeff d).p
    set q := (P.coeff d).q
    have hp_le : 2 * p.natDegree ≤ D :=
      le_trans (le_max_left _ _) hwt_le_D
    have hq_le : (if q = 0 then 0 else 2 * q.natDegree + 3) ≤ D :=
      le_trans (le_max_right _ _) hwt_le_D
    -- Build the `p`-part in `span ℂ (Set.range v)`.
    have hp_part : ∃ xp ∈ Submodule.span ℂ (Set.range v),
        (xp : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
          MvPolynomial.monomial d ⟨p, 0⟩ := by
      have hterm : ∀ a₀ ∈ Finset.range (p.natDegree + 1),
          ∃ t ∈ Submodule.span ℂ (Set.range v),
            (t : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
              MvPolynomial.monomial d ⟨Polynomial.C (p.coeff a₀) * Polynomial.X ^ a₀, 0⟩ := by
        intro a₀ ha₀
        have ha₀_le : a₀ ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₀)
        have hmem_idx : (⟨dfun, (a₀, 0)⟩ : Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈
            polarSectionIndexSet w₀ w hw N := by
          rw [polarSectionIndexSet, Finset.mem_sigma]
          refine ⟨hdfun_mem, mem_polarBasisFinset.mpr ?_⟩
          simp only [Fin.val_zero, mul_zero, add_zero]
          omega
        refine ⟨p.coeff a₀ • v ⟨⟨dfun, (a₀, 0)⟩, hmem_idx⟩,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
        simp only [Submodule.coe_smul, v, polarBasisElem, ↓reduceIte]
        have hd_eq : Finsupp.equivFunOnFinite.symm dfun = d := by ext i; rfl
        rw [hd_eq, MvPolynomial.smul_monomial]
        congr 1
        change WeierstrassCoordRing.ofBase A B (p.coeff a₀) * ⟨Polynomial.X ^ a₀, 0⟩ = _
        apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
      choose tp htp_mem htp_eq using hterm
      refine ⟨∑ a₀ ∈ (Finset.range (p.natDegree + 1)).attach, tp a₀.1 a₀.2,
        Submodule.sum_mem _ fun a₀ _ => htp_mem a₀.1 a₀.2, ?_⟩
      rw [Submodule.coe_sum]
      have h1 : ∑ a₀ ∈ (Finset.range (p.natDegree + 1)).attach,
            (tp a₀.1 a₀.2 : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
          ∑ a₀ ∈ Finset.range (p.natDegree + 1),
            MvPolynomial.monomial d ⟨Polynomial.C (p.coeff a₀) * Polynomial.X ^ a₀, 0⟩ := by
        rw [← Finset.sum_attach (Finset.range (p.natDegree + 1))]
        exact Finset.sum_congr rfl fun a₀ _ => htp_eq a₀.1 a₀.2
      rw [h1, ← map_sum]
      congr 1
      apply WeierstrassCoordRing.ext
      · have hpsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
            (∑ i ∈ s, (⟨g i, 0⟩ : WeierstrassCoordRing ℂ A B)).p = ∑ i ∈ s, g i := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_p, ih]
        rw [hpsum]
        change ∑ a₀ ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff a₀) * Polynomial.X ^ a₀ = p
        conv_rhs => rw [Polynomial.as_sum_range p]
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial]
      · have hqsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
            (∑ i ∈ s, (⟨g i, 0⟩ : WeierstrassCoordRing ℂ A B)).q = 0 := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, WeierstrassCoordRing.add_q, ih, zero_add]
        exact hqsum _ _
    -- Build the `q`-part in `span ℂ (Set.range v)`.
    have hq_part : ∃ xq ∈ Submodule.span ℂ (Set.range v),
        (xq : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
          MvPolynomial.monomial d ⟨0, q⟩ := by
      by_cases hq0 : q = 0
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [hq0]
        change (0 : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
          MvPolynomial.monomial d (0 : WeierstrassCoordRing ℂ A B)
        simp
      · simp only [hq0, ↓reduceIte] at hq_le
        have hterm : ∀ a₀ ∈ Finset.range (q.natDegree + 1),
            ∃ t ∈ Submodule.span ℂ (Set.range v),
              (t : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
                MvPolynomial.monomial d ⟨0, Polynomial.C (q.coeff a₀) * Polynomial.X ^ a₀⟩ := by
          intro a₀ ha₀
          have ha₀_le : a₀ ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₀)
          have hmem_idx : (⟨dfun, (a₀, 1)⟩ : Sigma fun _ : Fin m → ℕ => ℕ × Fin 2) ∈
              polarSectionIndexSet w₀ w hw N := by
            rw [polarSectionIndexSet, Finset.mem_sigma]
            refine ⟨hdfun_mem, mem_polarBasisFinset.mpr ?_⟩
            simp only [Fin.val_one, mul_one]
            omega
          refine ⟨q.coeff a₀ • v ⟨⟨dfun, (a₀, 1)⟩, hmem_idx⟩,
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
          simp only [Submodule.coe_smul, v, polarBasisElem]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]
          have hd_eq : Finsupp.equivFunOnFinite.symm dfun = d := by ext i; rfl
          rw [hd_eq, MvPolynomial.smul_monomial]
          congr 1
          change WeierstrassCoordRing.ofBase A B (q.coeff a₀) * ⟨0, Polynomial.X ^ a₀⟩ = _
          apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.ofBase]
        choose tq htq_mem htq_eq using hterm
        refine ⟨∑ a₀ ∈ (Finset.range (q.natDegree + 1)).attach, tq a₀.1 a₀.2,
          Submodule.sum_mem _ fun a₀ _ => htq_mem a₀.1 a₀.2, ?_⟩
        rw [Submodule.coe_sum]
        have h1 : ∑ a₀ ∈ (Finset.range (q.natDegree + 1)).attach,
              (tq a₀.1 a₀.2 : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)) =
            ∑ a₀ ∈ Finset.range (q.natDegree + 1),
              MvPolynomial.monomial d ⟨0, Polynomial.C (q.coeff a₀) * Polynomial.X ^ a₀⟩ := by
          rw [← Finset.sum_attach (Finset.range (q.natDegree + 1))]
          exact Finset.sum_congr rfl fun a₀ _ => htq_eq a₀.1 a₀.2
        rw [h1, ← map_sum]
        congr 1
        apply WeierstrassCoordRing.ext
        · have hpsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
              (∑ i ∈ s, (⟨0, g i⟩ : WeierstrassCoordRing ℂ A B)).p = 0 := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, WeierstrassCoordRing.add_p, ih, zero_add]
          exact hpsum _ _
        · have hqsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
              (∑ i ∈ s, (⟨0, g i⟩ : WeierstrassCoordRing ℂ A B)).q = ∑ i ∈ s, g i := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WeierstrassCoordRing.add_q, ih]
          rw [hqsum]
          change ∑ a₀ ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff a₀) * Polynomial.X ^ a₀ = q
          conv_rhs => rw [Polynomial.as_sum_range q]
          refine Finset.sum_congr rfl fun a₀ _ => ?_
          rw [Polynomial.C_mul_X_pow_eq_monomial]
    rcases hp_part with ⟨xp, hxp_mem, hxp_eq⟩
    rcases hq_part with ⟨xq, hxq_mem, hxq_eq⟩
    refine ⟨xp + xq, Submodule.add_mem _ hxp_mem hxq_mem, ?_⟩
    rw [Submodule.coe_add, hxp_eq, hxq_eq, ← map_add (MvPolynomial.monomial d)]
    congr 1
    apply WeierstrassCoordRing.ext <;> simp [p, q]
  let B_basis : Module.Basis ι ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) :=
    Module.Basis.mk hli hspan.ge
  refine ⟨Module.Finite.of_basis B_basis, ?_⟩
  rw [Module.finrank_eq_card_basis B_basis]
  exact Fintype.card_coe _

/-- Lower bound relating `polarSectionIndexSet` to the `(m + 1)`-dimensional weighted simplex
`weightedSimplex (Fin.cons w₀ w) _ N`:
`|weightedSimplex (Fin.cons w₀ w) N| ≤ |polarSectionIndexSet w₀ w N| + |weightedSimplex w N|`. -/
lemma weightedSimplex_le_polarSectionIndexSet_add {m : ℕ}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hwFull : ∀ j : Fin (m + 1), 0 < (Fin.cons w₀ w : Fin (m + 1) → ℝ) j) {N : ℝ} (hN : 0 ≤ N) :
    (weightedSimplex (Fin.cons w₀ w : Fin (m + 1) → ℝ) hwFull N).card ≤
      (polarSectionIndexSet w₀ w hw N).card + (weightedSimplex w hw N).card := by
  have hbij : ((weightedSimplex w hw N).sigma fun d =>
      Finset.range (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) + 1)).card =
      (weightedSimplex (Fin.cons w₀ w : Fin (m + 1) → ℝ) hwFull N).card := by
    refine Finset.card_bij (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_
    · intro ⟨d, k⟩ hp
      rw [Finset.mem_sigma] at hp
      have hd := (mem_weightedSimplex hN d).mp hp.1
      have hk : k ≤ Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.2)
      have hfl : ((Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) : ℕ) : ℝ) ≤
          (N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀ :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hd) hw₀.le)
      have hk' : (k : ℝ) ≤ (N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀ :=
        le_trans (by exact_mod_cast hk) hfl
      have hmul : w₀ * (k : ℝ) ≤ N - ∑ i : Fin m, w i * (d i : ℝ) := by
        have := (le_div_iff₀ hw₀).mp hk'
        linarith
      rw [mem_weightedSimplex hN, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · intro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ heq
      have hk : k₁ = k₂ := by
        have := congrFun heq 0
        simpa using this
      subst hk
      have hd : d₁ = d₂ := by
        ext i
        have := congrFun heq i.succ
        simpa using this
      subst hd
      rfl
    · intro a ha
      have hsum := (mem_weightedSimplex hN a).mp ha
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      let d : Fin m → ℕ := fun i => a i.succ
      let k : ℕ := a 0
      have hd_le : ∑ i : Fin m, w i * (d i : ℝ) ≤ N := by
        have hnn : 0 ≤ w₀ * (k : ℝ) := mul_nonneg hw₀.le (Nat.cast_nonneg k)
        linarith
      have hd_mem : d ∈ weightedSimplex w hw N := (mem_weightedSimplex hN d).mpr hd_le
      have hk_mem : k ∈ Finset.range (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) + 1) := by
        rw [Finset.mem_range]
        have hfl : k ≤ Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) :=
          Nat.le_floor ((le_div_iff₀ hw₀).mpr (by linarith))
        omega
      refine ⟨⟨d, k⟩, Finset.mem_sigma.mpr ⟨hd_mem, hk_mem⟩, ?_⟩
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [k]
      · intro i; simp [d]
  rw [← hbij, Finset.card_sigma, polarSectionIndexSet, Finset.card_sigma]
  calc ∑ d ∈ weightedSimplex w hw N,
        (Finset.range (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) + 1)).card
      = ∑ d ∈ weightedSimplex w hw N,
        (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀) + 1) := by
        refine Finset.sum_congr rfl fun d _ => Finset.card_range _
    _ ≤ ∑ d ∈ weightedSimplex w hw N,
        ((polarBasisFinset (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀))).card + 1) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [card_polarBasisFinset]
        split_ifs <;> omega
    _ = (∑ d ∈ weightedSimplex w hw N,
          (polarBasisFinset (Nat.floor ((N - ∑ i : Fin m, w i * (d i : ℝ)) / w₀))).card) +
        (weightedSimplex w hw N).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Proposition 4.5, Step 1 (Existence of Auxiliary Function):**
Given `m, K ≥ 1`, positive `w₀, v₀, θ` with `0 < θ < 1`, positive `w : Fin m → ℝ`, and `σ > 0`
satisfying `(1 + 3 * σ)^(m + 1) * K * (w₀ / v₀) * θ^m < 1`, let
`vFull := Fin.cons v₀ (fun i => w i / θ)`. Then there exists `N₀ > 0` such that for all `N ≥ N₀`:
1. `K * |strictWeightedSimplex vFull ((1 + 3 * σ) * N)| < finrank ℂ S_W(N)`, and
2. For ANY `ℂ`-linear jet evaluation map
   `ev : S_W(N) →ₗ[ℂ] (Fin K × strictWeightedSimplex vFull ((1 + 3 * σ) * N) → ℂ)`,
   there exists a nonzero `F_N ∈ S_W(N)` with `ev F_N = 0`. -/
theorem exists_nonzero_auxiliary_section (A B : ℂ) {m K : ℕ} (hm : 1 ≤ m) (_hK : 1 ≤ K)
    {w₀ v₀ θ σ : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (_hθ1 : θ < 1) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1) :
    let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
    have hvFull : ∀ j : Fin (m + 1), 0 < vFull j :=
      Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card <
        Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) ∧
      ∀ ev : polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
          (Fin K × {a // a ∈ strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)} → ℂ),
        ∃ F_N : polarSectionSubmodule A B w₀ hw₀.le w N, F_N ≠ 0 ∧ ev F_N = 0 := by
  intro vFull hvFull
  let wFull : Fin (m + 1) → ℝ := Fin.cons w₀ w
  have hwFull : ∀ j : Fin (m + 1), 0 < wFull j := Fin.cases hw₀ hw
  have hprod_w : 0 < ∏ i : Fin m, w i := Finset.prod_pos fun i _ => hw i
  have hprod_wFull : ∏ j : Fin (m + 1), wFull j = w₀ * ∏ i : Fin m, w i := by
    rw [Fin.prod_univ_succ]; rfl
  have hprod_vFull : ∏ j : Fin (m + 1), vFull j = v₀ * (∏ i : Fin m, w i) / θ ^ m := by
    rw [Fin.prod_univ_succ]
    simp only [vFull, Fin.cons_zero, Fin.cons_succ, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hfact_m : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfact_m1 : (0 : ℝ) < ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  obtain ⟨Cw, hCw_nn, hCw⟩ := weightedSimplex_card_le_add m w hw
  obtain ⟨Cv, hCv_nn, hCv⟩ := weightedSimplex_card_le_add (m + 1) vFull hvFull
  let L : ℝ := 1 / (((Nat.factorial (m + 1) : ℕ) : ℝ) * (w₀ * ∏ i : Fin m, w i))
  have hL_pos : 0 < L := by positivity
  let ρ : ℝ := (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m
  have hgap : 0 < (1 - ρ) * L := mul_pos (sub_pos.mpr hvol) hL_pos
  let Ew : ℝ := 1 / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i) + Cw
  let Ev : ℝ := (K : ℝ) * Cv * (1 + 3 * σ) ^ m
  let E : ℝ := (Ew + Ev) * (2 : ℝ) ^ m
  have hE_nn : 0 ≤ E := by positivity
  let N₀ : ℝ := max 1 (E / ((1 - ρ) * L) + 1)
  refine ⟨N₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN_ge => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN_nn : 0 ≤ N := le_trans zero_le_one hN1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hN_gt : E / ((1 - ρ) * L) < N := by
    have := le_trans (le_max_right _ _) hN_ge
    linarith
  obtain ⟨hfin_S, hrank_S⟩ := polarSectionSubmodule_finrank A B hw₀ hw hN_nn
  have _ : Module.Finite ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) := hfin_S
  -- 1. Lower bound on `finrank ℂ S_W(N)`.
  have hlow_full := weightedSimplex_card_ge (m + 1) wFull hwFull hN_nn
  rw [hprod_wFull] at hlow_full
  have hlow_split : ((weightedSimplex wFull hwFull N).card : ℝ) ≤
      ((polarSectionIndexSet w₀ w hw N).card : ℝ) + ((weightedSimplex w hw N).card : ℝ) := by
    exact_mod_cast weightedSimplex_le_polarSectionIndexSet_add hw₀ hw hwFull hN_nn
  have hCw_N : ((weightedSimplex w hw N).card : ℝ) ≤ Ew * (N + 1) ^ m := by
    have h1 := hCw N hN_nn
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte] at h1
    have hNm_le : N ^ m ≤ (N + 1) ^ m := pow_le_pow_left₀ hN_nn (by linarith) m
    have hN1_pow : (N + 1) ^ (m - 1) ≤ (N + 1) ^ m := by
      have hge1 : (1 : ℝ) ≤ N + 1 := by linarith
      exact pow_le_pow_right₀ hge1 (Nat.sub_le m 1)
    have hterm1 : N ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i) ≤
        (1 / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i)) * (N + 1) ^ m := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hNm_le (by positivity)
    have hterm2 : Cw * (N + 1) ^ (m - 1) ≤ Cw * (N + 1) ^ m :=
      mul_le_mul_of_nonneg_left hN1_pow hCw_nn
    dsimp [Ew]
    linarith
  have hlow_S : L * N ^ (m + 1) - Ew * (N + 1) ^ m ≤
      ((Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) : ℕ) : ℝ) := by
    rw [hrank_S]
    have hLN : L * N ^ (m + 1) =
        N ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * (w₀ * ∏ i : Fin m, w i)) := by
      dsimp [L]; ring
    linarith
  -- 2. Upper bound on `K * |strictWeightedSimplex vFull ((1 + 3 * σ) * N)|`.
  have hH_nn : 0 ≤ (1 + 3 * σ) * N := by positivity
  have hstrict_le : (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card ≤
      (weightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card := by
    refine Finset.card_le_card fun a ha => ?_
    rw [mem_weightedSimplex hH_nn]
    exact ((mem_strictWeightedSimplex a).mp ha).le
  have hCv_H := hCv ((1 + 3 * σ) * N) hH_nn
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hCv_H
  have hlead_V : (K : ℝ) * (((1 + 3 * σ) * N) ^ (m + 1) /
      (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ j : Fin (m + 1), vFull j)) =
      ρ * L * N ^ (m + 1) := by
    rw [hprod_vFull, mul_pow]
    dsimp [ρ, L]
    have hprod_ne : (∏ i : Fin m, w i) ≠ 0 := hprod_w.ne'
    have hθm_ne : θ ^ m ≠ 0 := (pow_pos hθ0 m).ne'
    field_simp [hw₀.ne', hv₀.ne', hfact_m1.ne', hprod_ne, hθm_ne]
  have hH1_le : ((1 + 3 * σ) * N + 1) ^ m ≤ (1 + 3 * σ) ^ m * (N + 1) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    nlinarith
  have hhigh_V : ((K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card : ℕ) : ℝ) ≤
      ρ * L * N ^ (m + 1) + Ev * (N + 1) ^ m := by
    have hcast : ((K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card : ℕ) : ℝ) ≤
        (K : ℝ) * ((weightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstrict_le) (Nat.cast_nonneg K)
    have hmulK := mul_le_mul_of_nonneg_left hCv_H (Nat.cast_nonneg (α := ℝ) K)
    rw [mul_add, hlead_V] at hmulK
    have htailK : (K : ℝ) * (Cv * ((1 + 3 * σ) * N + 1) ^ m) ≤ Ev * (N + 1) ^ m := by
      calc (K : ℝ) * (Cv * ((1 + 3 * σ) * N + 1) ^ m)
          ≤ (K : ℝ) * (Cv * ((1 + 3 * σ) ^ m * (N + 1) ^ m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
            exact mul_le_mul_of_nonneg_left hH1_le hCv_nn
        _ = Ev * (N + 1) ^ m := by dsimp [Ev]; ring
    linarith
  -- 3. Combine lower and upper bounds using `(N + 1)^m ≤ 2^m * N^m`.
  have hN1_2N : (N + 1) ^ m ≤ (2 : ℝ) ^ m * N ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) m
  have hstrict_real :
      ((K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card : ℕ) : ℝ) <
      ((Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) : ℕ) : ℝ) := by
    have hEN : E < (1 - ρ) * L * N := by
      have h1 := (div_lt_iff₀ hgap).mp hN_gt
      linarith
    have hNm_pos : 0 < N ^ m := pow_pos hN_pos m
    have hdiff_pos : E * N ^ m < (1 - ρ) * L * N ^ (m + 1) := by
      have : (1 - ρ) * L * N ^ (m + 1) = ((1 - ρ) * L * N) * N ^ m := by
        rw [pow_succ]; ring
      rw [this]
      exact mul_lt_mul_of_pos_right hEN hNm_pos
    have herr_le : (Ew + Ev) * (N + 1) ^ m ≤ E * N ^ m := by
      dsimp [E]
      calc (Ew + Ev) * (N + 1) ^ m
          ≤ (Ew + Ev) * ((2 : ℝ) ^ m * N ^ m) :=
            mul_le_mul_of_nonneg_left hN1_2N (by positivity)
        _ = (Ew + Ev) * (2 : ℝ) ^ m * N ^ m := by ring
    linarith
  have hcard_lt : K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card <
      Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) := by
    exact_mod_cast hstrict_real
  refine ⟨hcard_lt, fun ev => ?_⟩
  have hfinrank_cod :
      Module.finrank ℂ
        (Fin K × {a // a ∈ strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)} → ℂ) =
      K * (strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hlt : Module.finrank ℂ
      (Fin K × {a // a ∈ strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)} → ℂ) <
      Module.finrank ℂ (polarSectionSubmodule A B w₀ hw₀.le w N) := by
    rwa [hfinrank_cod]
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange_le : Module.finrank ℂ (LinearMap.range ev) ≤
      Module.finrank ℂ
        (Fin K × {a // a ∈ strictWeightedSimplex vFull hvFull ((1 + 3 * σ) * N)} → ℂ) :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by omega
  by_contra hnone
  push Not at hnone
  have hker_bot : LinearMap.ker ev = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hnone x hx0 hx
  have hker0 : Module.finrank ℂ (LinearMap.ker ev) = 0 := by
    rw [hker_bot, finrank_bot]
  omega

end Step1AuxiliaryFunction

/-! ### Step 2: Derivative Vanishing along `Γ` -/

section Step2DerivativeVanishing

/-- **Proposition 4.5, Step 2 (Derivative Vanishing along `Γ`):**
Suppose `F_N ∈ S_W(N)`, `d_W < (1 + σ) * H_sum` (`0 < H_sum`), and
`τ := σ / (1 + (1 + σ) * (w₀ / v 0))`. Then for every multi-index `γ : Fin (m + 1) → ℕ`
with `jetCost v γ ≤ τ * N`:
1. `D^γ F_N ∈ S_W((1 + (w₀ / v 0) * τ) * N)` (by `InvariantFrame.inPolarSectionSpace_frameIter_costV`),
2. `(1 + (w₀ / v 0) * τ) * N * d_W < (1 + 3 * σ - τ) * N * H_sum`
   (by `CurveInequalityCore.step2_margin_ineq`), and
3. Under the zero–pole bound on `Γ` (if `D^γ F_N ∈ S_W(M_pole)` does not vanish on `Γ`, its
   zero order `M_zero = (1 + 3 * σ - τ) * N * H_sum` satisfies `M_zero ≤ M_pole * d_W`),
   `D^γ F_N` vanishes identically on `Γ`. -/
theorem deriv_vanishes_on_curve {A B : ℂ} {m : ℕ}
    {w₀ σ N d_W H_sum : ℝ} (hw₀ : 0 < w₀) (hσ : 0 < σ) (hN : 0 < N) (hH : 0 < H_sum)
    (hd : d_W < (1 + σ) * H_sum)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {v : Fin (m + 1) → ℝ} (hv0 : 0 < v 0) (hv : ∀ i : Fin m, 0 ≤ v i.succ)
    {F_N : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B)}
    (hF : InPolarSectionSpace w₀ w N F_N)
    (γ : Fin (m + 1) → ℕ)
    (hγ : jetCost v γ ≤ (σ / (1 + (1 + σ) * (w₀ / v 0))) * N)
    (vanishesOnGamma : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B) → Prop)
    (hzero_pole : ∀ (M_pole M_zero : ℝ),
      InPolarSectionSpace w₀ w M_pole (frameIter γ F_N) →
      ¬ vanishesOnGamma (frameIter γ F_N) →
      M_zero = (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v 0))) * N * H_sum →
      M_zero ≤ M_pole * d_W) :
    let τ := σ / (1 + (1 + σ) * (w₀ / v 0))
    InPolarSectionSpace w₀ w ((1 + (w₀ / v 0) * τ) * N) (frameIter γ F_N) ∧
    (1 + (w₀ / v 0) * τ) * N * d_W < (1 + 3 * σ - τ) * N * H_sum ∧
    vanishesOnGamma (frameIter γ F_N) := by
  intro τ
  have hτ_pos : 0 < τ := by positivity
  have h1_pos : 0 < 1 + (w₀ / v 0) * τ := by positivity
  -- 1. Polar section membership of `D^γ F_N`.
  have hmem : InPolarSectionSpace w₀ w ((1 + (w₀ / v 0) * τ) * N) (frameIter γ F_N) := by
    refine inPolarSectionSpace_mono ?_ (inPolarSectionSpace_frameIter_costV hw₀.le hw hv0 hv hF γ)
    have hmul : (w₀ / v 0) * jetCost v γ ≤ (w₀ / v 0) * (τ * N) :=
      mul_le_mul_of_nonneg_left hγ (div_nonneg hw₀.le hv0.le)
    linarith
  -- 2. Strict zero-exceeds-pole inequality via `CurveInequalityCore.step2_margin_ineq`.
  have hmargin : (1 + (w₀ / v 0) * τ) * (1 + σ) < 1 + 3 * σ - τ :=
    step2_margin_ineq hσ hw₀ hv0
  have hineq : (1 + (w₀ / v 0) * τ) * N * d_W < (1 + 3 * σ - τ) * N * H_sum := by
    have h1 : (1 + (w₀ / v 0) * τ) * N * d_W <
        (1 + (w₀ / v 0) * τ) * N * ((1 + σ) * H_sum) :=
      mul_lt_mul_of_pos_left hd (mul_pos h1_pos hN)
    have h2 : (1 + (w₀ / v 0) * τ) * N * ((1 + σ) * H_sum) <
        (1 + 3 * σ - τ) * N * H_sum := by
      have hNH : 0 < N * H_sum := mul_pos hN hH
      have h3 := mul_lt_mul_of_pos_right hmargin hNH
      linarith
    exact h1.trans h2
  -- 3. Forced vanishing of `D^γ F_N` on `Γ`.
  have hvan : vanishesOnGamma (frameIter γ F_N) := by
    by_contra hnot
    have hle := hzero_pole ((1 + (w₀ / v 0) * τ) * N)
      ((1 + 3 * σ - τ) * N * H_sum) hmem hnot rfl
    linarith
  exact ⟨hmem, hineq, hvan⟩

end Step2DerivativeVanishing

/-! ### Step 3: Pigeonhole Persistence of Dimension -/

section Step3PigeonholePersistence

/-- **Proposition 4.5, Step 3 (Pigeonhole Persistence):**
For any descending chain of `m + 3` varieties/subspaces `V_0 ⊇ V_1 ⊇ ... ⊇ V_{m + 2}`
whose integer dimensions satisfy `1 ≤ dim(V_r) ≤ m` for all `0 ≤ r ≤ m + 2`, there exists
`r : Fin (m + 2)` (`r < m + 2`) with `dim(V_r) = dim(V_{r + 1})`. -/
theorem exists_persistent_dimension {α : Type*} [Preorder α] {m : ℕ}
    (V : Fin (m + 3) → α) (dim : α → ℕ)
    (hmono : Monotone dim)
    (hdesc : ∀ r : Fin (m + 2), V r.succ ≤ V r.castSucc)
    (hbounds : ∀ r : Fin (m + 3), 1 ≤ dim (V r) ∧ dim (V r) ≤ m) :
    ∃ r : Fin (m + 2), dim (V r.castSucc) = dim (V r.succ) := by
  have hmaps : Set.MapsTo (fun r : Fin (m + 3) => dim (V r))
      (Finset.univ : Finset (Fin (m + 3))) (Finset.Icc 1 m) := by
    intro r _
    exact Finset.mem_Icc.mpr (hbounds r)
  have hcard : (Finset.Icc 1 m).card < (Finset.univ : Finset (Fin (m + 3))).card := by
    simp only [Nat.card_Icc, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, j, _, hij, hdim_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hanti : ∀ a b : Fin (m + 3), a ≤ b → dim (V b) ≤ dim (V a) := by
    intro a b hab
    suffices ∀ d : ℕ, ∀ x y : Fin (m + 3), y.val = x.val + d → dim (V y) ≤ dim (V x) by
      exact this (b.val - a.val) a b (by omega)
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this
      exact le_rfl
    | succ d ih =>
      intro x y hxy
      have hz_lt : x.val + d < m + 2 := by omega
      let r : Fin (m + 2) := ⟨x.val + d, hz_lt⟩
      have hy_eq : y = r.succ := Fin.ext (by simp [r]; omega)
      have hstep : dim (V r.succ) ≤ dim (V r.castSucc) := hmono (hdesc r)
      have hprev : dim (V r.castSucc) ≤ dim (V x) := ih x r.castSucc (by simp [r])
      rw [hy_eq]
      exact hstep.trans hprev
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let r : Fin (m + 2) := ⟨i.val, by omega⟩
    have hr_cast : r.castSucc = i := Fin.ext rfl
    have hr_succ_le : r.succ ≤ j := by
      change i.val + 1 ≤ j.val
      omega
    have h1 : dim (V j) ≤ dim (V r.succ) := hanti r.succ j hr_succ_le
    have h2 : dim (V r.succ) ≤ dim (V r.castSucc) := hmono (hdesc r)
    refine ⟨r, ?_⟩
    rw [hr_cast] at h2 ⊢
    omega
  · let r : Fin (m + 2) := ⟨j.val, by omega⟩
    have hr_cast : r.castSucc = j := Fin.ext rfl
    have hr_succ_le : r.succ ≤ i := by
      change j.val + 1 ≤ i.val
      omega
    have h1 : dim (V i) ≤ dim (V r.succ) := hanti r.succ i hr_succ_le
    have h2 : dim (V r.succ) ≤ dim (V r.castSucc) := hmono (hdesc r)
    refine ⟨r, ?_⟩
    rw [hr_cast] at h2 ⊢
    omega

end Step3PigeonholePersistence

/-! ### Step 4 & Full Assembly of Proposition 4.5 -/

section Proposition45Assembly

/-- **Proposition 4.5 (The Elliptic Curve Inequality — Assembled Steps 1–4):**
Combines:
- **Step 1** (`exists_nonzero_auxiliary_section`): existence of a nonzero auxiliary section
  `F_N ∈ S_W(N)` vanishing to `V`-order `≥ (1 + 3 * σ) * N` at all `K` centres;
- **Step 2** (`deriv_vanishes_on_curve`): vanishing of all derivatives `D^γ F_N` with
  `cost_V(γ) ≤ τ * N` along `Γ`;
- **Step 3** (`exists_persistent_dimension` + `NormalBasis.normalBasis_dichotomy` +
  `FunctionFieldZeroPole.not_exact_of_holomorphic_nonzero`):
  persistence of a component `Z = Z_r = Z_{r + 1}`, transverse Bézout bound on `Z`,
  RREF normal-basis dichotomy, and non-exactness of nonzero holomorphic 1-forms on the
  smooth projective model `Γ̄` ruling out non-constant `π_E : Γ̄ → E`;
- **Step 4** (`CurveInequalityCore.step4_single_fiber_contradiction`): single-fiber zero–pole
  comparison yielding `(1 + σ) * H_sum < d_W`, contradicting `d_W < (1 + σ) * H_sum`.

Concludes `(1 + σ) * H_sum ≤ d_W`. -/
theorem elliptic_curve_inequality_assembled
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {w₀ v₀ θ σ C_star d_W H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hd_nn : 0 ≤ d_W)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    -- Step 1–2 geometric interface: jet evaluation map and curve zero–pole bound for `Γ`.
    (vanishesOnGamma : MvPolynomial (Fin m) (WeierstrassCoordRing ℂ A B) → Prop)
    (ev : ∀ N : ℝ, polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hzero_pole : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
      ∀ (M_pole M_zero : ℝ),
        InPolarSectionSpace w₀ w M_pole (frameIter γ F_N.1) →
        ¬ vanishesOnGamma (frameIter γ F_N.1) →
        M_zero = (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * H_sum →
        M_zero ≤ M_pole * d_W)
    -- Step 3 geometric interface: descending chain `Z_0 ⊇ ... ⊇ Z_{m + 2}` of components
    -- containing `Γ`, conormal RREF matrix `M` at any persistent component, and function-field
    -- pullback of `ω_E` to the smooth projective model `Γ̄`.
    {Var : Type*} [Preorder Var] (dim : Var → ℕ) (hmono : Monotone dim)
    (piEConstOnGamma : Prop)
    {L Ω Place : Type*} [Field L]
    [Algebra ℂ L] [Algebra (Polynomial ℂ) L] [Algebra (RatFunc ℂ) L]
    [IsScalarTower ℂ (Polynomial ℂ) L] [IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L]
    [IsScalarTower ℂ (RatFunc ℂ) L] [FunctionField ℂ L]
    [AddCommGroup Ω] [Module ℂ Ω] [Module L Ω] [IsScalarTower ℂ L Ω]
    (d_ext : Derivation ℂ L Ω)
    (embed : Place → (L →ₐ[ℂ] LaurentSeries ℂ))
    (expand : Place → (Ω →ₗ[ℂ] LaurentSeries ℂ))
    (hcompat : ∀ (p : Place) (f : L), expand p (d_ext f) = LaurentSeries.derivative ℂ (embed p f))
    (hregular : ∀ (f : L), (∀ p : Place, (0 : WithTop ℤ) ≤ (embed p f).orderTop) →
      IsIntegral (Polynomial ℂ) f ∧ IsIntegral (RatFunc.inftyValuation ℂ).integer f)
    (ω_E_pullback : Ω)
    (hω_hol : ∀ p : Place, (0 : WithTop ℤ) ≤ (expand p ω_E_pullback).orderTop)
    (hω_ne_of_nonconst : ¬ piEConstOnGamma → ω_E_pullback ≠ 0)
    (hchain : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        vanishesOnGamma (frameIter γ F_N.1)) →
      ∃ (Z : Fin (m + 3) → Var),
        (∀ r : Fin (m + 2), Z r.succ ≤ Z r.castSucc) ∧
        (∀ r : Fin (m + 3), 1 ≤ dim (Z r) ∧ dim (Z r) ≤ m) ∧
        ∀ r : Fin (m + 2), dim (Z r.castSucc) = dim (Z r.succ) →
          ∃ (k : ℕ) (_hk : 1 ≤ k) (M : Matrix (Fin k) (Fin (m + 1)) ℂ)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M piv ∧
            (∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b) ∧
            (((0 : Fin (m + 1)) ∈ Finset.univ.image piv ∧
                ∃ row : Fin k, piv row = 0 ∧ M row = Pi.single 0 1) → piEConstOnGamma) ∧
            (((0 : Fin (m + 1)) ∉ Finset.univ.image piv ∧
                ∀ row : Fin k, M row = Pi.single (piv row) 1 - Pi.single 0 1) →
              ∃ f : L, d_ext f = ω_E_pullback))
    -- Step 4 geometric interface: if `π_E` is constant on `Γ`, some coordinate `X_l` is
    -- non-constant on `Γ` and satisfies the single-fiber zero–pole inequality.
    (hsingle_fiber : piEConstOnGamma → 0 < H_sum →
      ∃ l : Fin m, (w l / θ) * H_sum ≤ w l * d_W) :
    (1 + σ) * H_sum ≤ d_W := by
  by_contra hlt
  push Not at hlt
  -- Since `0 ≤ d_W < (1 + σ) * H_sum` and `0 < 1 + σ`, we must have `0 < H_sum`.
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith
    nlinarith
  -- Step 1: obtain a sufficiently large `N₀ > 0` and nonzero `F_N ∈ S_W(N₀)` with `ev N₀ F_N = 0`.
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A B hm hK hw₀ hv₀ hθ0 hθ1 hσ hw hvol
  obtain ⟨_, hex⟩ := hstep1 N₀ le_rfl
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex (ev N₀)
  -- Step 2: every derivative `D^γ F_N` with `cost_V(γ) ≤ τ * N₀` vanishes on `Γ`.
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hv0 : 0 < vFull 0 := hv₀
  have hv_nn : ∀ i : Fin m, 0 ≤ vFull i.succ := fun i => (div_pos (hw i) hθ0).le
  have hderiv_van : ∀ γ : Fin (m + 1) → ℕ,
      jetCost vFull γ ≤ (σ / (1 + (1 + σ) * (w₀ / v₀))) * N₀ →
      vanishesOnGamma (frameIter γ F_N.1) := by
    intro γ hγ
    have hstep2 := deriv_vanishes_on_curve hw₀ hσ hN₀_pos hH_pos hlt
      (fun i => (hw i).le) hv0 hv_nn F_N.2 γ hγ vanishesOnGamma
      (hzero_pole N₀ F_N hF_ev γ hγ)
    exact hstep2.2.2
  -- Step 3: pigeonhole persistence + normal-basis dichotomy + non-exactness of `ω_E`.
  obtain ⟨Z, hZ_desc, hZ_bounds, hZ_persist⟩ := hchain N₀ F_N hN₀_pos hF_ne hderiv_van
  obtain ⟨r, hr_eq⟩ := exists_persistent_dimension Z dim hmono hZ_desc hZ_bounds
  obtain ⟨k, _hk, M, piv, hM, htrans, hcase1, hcase2⟩ := hZ_persist r hr_eq
  have hpiE : piEConstOnGamma := by
    rcases normalBasis_dichotomy hsep hM htrans with hc1 | hc2
    · exact hcase1 hc1
    · by_contra hnonconst
      have hω_ne : ω_E_pullback ≠ 0 := hω_ne_of_nonconst hnonconst
      have hexact : ∃ f : L, d_ext f = ω_E_pullback := hcase2 hc2
      exact not_exact_of_holomorphic_nonzero d_ext embed expand hcompat hregular hω_ne hω_hol hexact
  -- Step 4: single-fiber contradiction.
  obtain ⟨l, hl⟩ := hsingle_fiber hpiE hH_pos
  have hgt : (1 + σ) * H_sum < d_W :=
    step4_single_fiber_contradiction (hw l) hθ0 hmargin hH_pos hl
  linarith

end Proposition45Assembly

end EllipticLog.EllipticCurveInequality
