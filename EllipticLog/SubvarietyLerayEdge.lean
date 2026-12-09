import EllipticLog.BivariateLerayEdge
import EllipticLog.ConcreteCurveBridge
import EllipticLog.ConcreteBlowupAmpleness
import EllipticLog.RatliffRushAndBlowupIdeal
import EllipticLog.CurveBaseBlowup

/-!
# Embedded Subvariety Bivariate Leray Edge Injection & Jet Surjectivity

This module generalizes `EllipticLog.BivariateLerayEdge` from the ambient blow-up
`bihomSatIdeal k_seg (reesBlowupIdeal gens)` of `ℙ^{M.N}` to the **embedded subvariety blow-up**
```lean
subvarietyBlowupIdeal M gens k_seg :=
  bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen) (baseModelIdeal M))
```
of `X = \overline{E° × 𝔸^m} ⊆ ℙ^{M.N}`:

1. **Subvariety Blow-Up Ideal & Membership (`subvarietyBlowupIdeal_memBlowupBihom`,
   `baseModelIdeal_le_concreteCentreIdeal`):**
   - Proves `baseModelIdeal_isPrime` using `IsDomain (R_EA A_c B_c m)`.
   - Proves `baseModelIdeal_le_concreteCentreIdeal`: `baseModelIdeal M ≤ concreteCentreIdeal M P d₀ d_aff g 1`.
   - Introduces the strict-transform prime bihomogeneous ideal
     `strictTransformIdeal M gens = ker (map (mk I_base) ∘ reesEvalHom gens)`, proves
     `subvarietyBlowupIdeal M gens k_seg ≤ strictTransformIdeal M gens` whenever
     `∃ j₀, gens j₀ ∉ baseModelIdeal M`, and deduces
     `MemBlowupBihom gens k_seg (subvarietyBlowupIdeal M gens k_seg)`.

2. **Total-to-Strict Transform Cohomology Transfer (`strictTransform_cechH1_subsingleton_of_subvarietyBlowupIdeal`):**
   - Proves that the kernel `K = strictTransformIdeal / subvarietyTotalIdeal` is annihilated by a
     power of `xEmbed(J_tr)` while `X_i ^ E' ∈ J_tr ^ E ⊔ ⟨X_0⟩`, so multiplication by `xEmbed(X_0)`
     induces an isomorphism on `CechH 2` of the kernel slice shifting the `X`-degree to the ample
     Segre diagonal `(n * k_seg, n)`, where Serre vanishing (`CechSerre.serre_vanishing`) kills
     `CechH 2` for `n ≫ 0`.

3. **Quadratic Integral-Closure `y`-Conductor Descent (`exists_X_pow_mul_mem_of_compat_pow`):**
   - Proves that for any `q ∈ FractionRing (R_EA A_c B_c m)` integral over `R_EA A_c B_c m`,
     `yGen * q ∈ R_EA A_c B_c m` (via the Galois involution `y ↦ -y` over the UFD
     `ℂ[x, X_1, ..., X_m]`, with NO discriminant hypothesis).
   - Combined with `(P lam).y₀ ≠ 0`, produces local denominators `X_i ^ M_i` on every affine chart
     `D_+(X_i)`.

4. **Subvariety Leray Edge Injection (`subvariety_leray_edge1_injective`):**
   - Builds the strict-transform bivariate Leray edge map `strictLerayEdge1`, proves its injectivity
     via `exists_X_pow_mul_mem_of_compat_pow` and Ratliff–Rush stabilization in the Noetherian domain
     `PolyRing ℂ M.N ⧸ baseModelIdeal M`, and transfers eventual `CechH 1` vanishing on
     `subvarietyBlowupIdeal` to eventual `CechH 1` vanishing on `((I_base + J₁^n) / I_base)(n)`.

5. **End-to-End Subvariety Jet Surjectivity (`canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero`):**
   - Combines `subvariety_leray_edge1_injective`, Serre vanishing for `baseModelIdeal M`, and
     factorization of `globalQuotToLocalPowTwist` through `S ⧸ (I_base ⊔ J₁^n)` to prove
     eventual surjectivity of `ev_formal n` at exact scale `n * R`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.WeightedBlowupCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.GradedBlowupCohomology
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.RelativeBlowupVanishing
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.SnapperKleimanBlowup
open EllipticLog.BivariateBlowupEuler
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.LerayEdgeInjection
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteCurveBridge
open EllipticLog.CurveBaseBlowup
open EllipticLog.ReesBlowup
open EllipticLog.EllipticCurveInequality
open EllipticLog.BivariateLerayEdge

namespace EllipticLog.SubvarietyLerayEdge

/-! ### Section 1: Subvariety Blow-Up Ideal, Strict Transform & `MemBlowupBihom` -/

section SubvarietyIdealBasics

variable {A_c B_c : ℂ} {m M_gen : ℕ}
variable {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- `baseModelIdeal M` is a graded submodule of `GradedSModule.polyModule ℂ M.N`. -/
lemma baseModelIdeal_isGradedSubmodule
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) (baseModelIdeal M) :=
  homogeneousPreimageIdeal_isGradedSubmodule M.phi ⊥

/-- `baseModelIdeal M` is a prime ideal of `PolyRing ℂ M.N`. -/
lemma baseModelIdeal_isPrime
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR) :
    (baseModelIdeal M).IsPrime := by
  have hne : baseModelIdeal M ≠ ⊤ := by
    intro htop
    have h1 : (1 : PolyRing ℂ M.N) ∈ baseModelIdeal M := htop ▸ Submodule.mem_top
    have h0 := h1 0
    have hc1 : MvPolynomial.homogeneousComponent 0 (1 : PolyRing ℂ M.N) = 1 := by
      simp
    rw [hc1, map_one, Ideal.mem_bot] at h0
    exact one_ne_zero h0
  refine ⟨hne, fun {a b} hab => ?_⟩
  by_contra h
  push Not at h
  have hna : ∃ d : ℕ, M.phi (MvPolynomial.homogeneousComponent d a) ≠ 0 := by
    by_contra hall; push Not at hall
    exact h.1 (fun d => Ideal.mem_bot.mpr (hall d))
  have hnb : ∃ d : ℕ, M.phi (MvPolynomial.homogeneousComponent d b) ≠ 0 := by
    by_contra hall; push Not at hall
    exact h.2 (fun d => Ideal.mem_bot.mpr (hall d))
  let da := Nat.find hna
  let db := Nat.find hnb
  have hda : M.phi (MvPolynomial.homogeneousComponent da a) ≠ 0 := Nat.find_spec hna
  have hdb : M.phi (MvPolynomial.homogeneousComponent db b) ≠ 0 := Nat.find_spec hnb
  have hda_min : ∀ i < da, M.phi (MvPolynomial.homogeneousComponent i a) = 0 :=
    fun i hi => Classical.not_not.mp (Nat.find_min hna hi)
  have hdb_min : ∀ j < db, M.phi (MvPolynomial.homogeneousComponent j b) = 0 :=
    fun j hj => Classical.not_not.mp (Nat.find_min hnb hj)
  have hcomp_mul : MvPolynomial.homogeneousComponent (da + db) (a * b) =
      ∑ k ∈ Finset.range (da + db + 1),
        MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent (da + db - k) b := by
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    by_cases hdeg : e.degree = da + db
    · rw [ite_eq_left_iff.mpr (fun h => absurd hdeg h), MvPolynomial.coeff_mul]
      have h1 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal e,
          a.coeff x.1 * b.coeff x.2 =
            ∑ k ∈ Finset.range (da + db + 1),
              (MvPolynomial.homogeneousComponent k a).coeff x.1 *
                (MvPolynomial.homogeneousComponent (da + db - k) b).coeff x.2 := by
        intro x hx
        have hsum_x : x.1.degree + x.2.degree = da + db := by
          rw [← hdeg, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finsupp.add_apply, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        rw [Finset.sum_eq_single x.1.degree]
        · have hsub : da + db - x.1.degree = x.2.degree := by omega
          rw [hsub, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          simp
        · intro k _ hne
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          simp [Ne.symm hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, a.coeff x.1 * b.coeff x.2
          = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, ∑ k ∈ Finset.range (da + db + 1),
              (MvPolynomial.homogeneousComponent k a).coeff x.1 *
                (MvPolynomial.homogeneousComponent (da + db - k) b).coeff x.2 :=
            Finset.sum_congr rfl h1
        _ = ∑ k ∈ Finset.range (da + db + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e,
              (MvPolynomial.homogeneousComponent k a).coeff x.1 *
                (MvPolynomial.homogeneousComponent (da + db - k) b).coeff x.2 :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range (da + db + 1),
              (MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent (da + db - k) b).coeff e := by
            refine Finset.sum_congr rfl fun k _ => (MvPolynomial.coeff_mul _ _ _).symm
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdeg)]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs with h1' h2'
      · exfalso; apply hdeg
        have hsum_x : x.1.degree + x.2.degree = e.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finsupp.add_apply, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        have hk_le : k ≤ da + db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      · simp
      · simp
      · simp
  have hphi_zero : M.phi (MvPolynomial.homogeneousComponent (da + db) (a * b)) = 0 :=
    Ideal.mem_bot.mp (hab (da + db))
  rw [hcomp_mul, map_sum] at hphi_zero
  rw [Finset.sum_eq_single da] at hphi_zero
  · rw [Nat.add_sub_cancel_left, map_mul] at hphi_zero
    exact mul_ne_zero hda hdb hphi_zero
  · intro k hk hne_k
    have hk_le : k ≤ da + db := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul]
    by_cases h1 : k < da
    · rw [hda_min k h1, zero_mul]
    · have h2 : da + db - k < db := by omega
      rw [hdb_min (da + db - k) h2, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- `baseModelIdeal M ≤ concreteCentreIdeal M P d₀ d_aff g n` for every `n : ℕ`. -/
theorem baseModelIdeal_le_concreteCentreIdeal_pow
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ) :
    baseModelIdeal M ≤ concreteCentreIdeal M P d₀ d_aff g n := by
  intro f hf d
  have h0 : M.phi (MvPolynomial.homogeneousComponent d f) = 0 := Ideal.mem_bot.mp (hf d)
  rw [h0]
  exact Submodule.zero_mem _

/-- **Required Theorem 2 (`baseModelIdeal_le_concreteCentreIdeal`):**
`baseModelIdeal M ≤ concreteCentreIdeal M P d₀ d_aff g 1`. -/
theorem baseModelIdeal_le_concreteCentreIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) :
    baseModelIdeal M ≤ concreteCentreIdeal M P d₀ d_aff g 1 :=
  baseModelIdeal_le_concreteCentreIdeal_pow M P d₀ d_aff g 1

/-- The unsaturated total-transform bihomogeneous ideal
`reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen) (baseModelIdeal M)`. -/
def subvarietyTotalIdeal (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) : Ideal (BihomRing M.N M_gen) :=
  reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen) (baseModelIdeal M)

/-- **Required Definition (`subvarietyBlowupIdeal`):**
The weighted-Segre saturated embedded subvariety blow-up ideal
`bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen) (baseModelIdeal M))`. -/
def subvarietyBlowupIdeal (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ) : Ideal (BihomRing M.N M_gen) :=
  bihomSatIdeal k_seg (reesBlowupIdeal gens ⊔ Ideal.map (xEmbed M.N M_gen) (baseModelIdeal M))

lemma bihomComponent_coeff {N M : ℕ} (d₁ d₂ : ℕ) (F : BihomRing N M)
    (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    (bihomComponent d₁ d₂ F).coeff e = if xDeg e = d₁ ∧ yDeg e = d₂ then F.coeff e else 0 := by
  unfold bihomComponent
  rw [MvPolynomial.coeff_sum]
  by_cases h : xDeg e = d₁ ∧ yDeg e = d₂
  · rw [ite_eq_left h]
    by_cases he : e ∈ F.support
    · rw [Finset.sum_eq_single e]
      · simp [MvPolynomial.coeff_monomial]
      · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, h⟩) hnot
    · have h0 : F.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      rw [h0]
      refine Finset.sum_eq_zero fun e' he' => ?_
      have hne : e' ≠ e := fun heq => he (heq ▸ (Finset.mem_filter.mp he').1)
      simp [MvPolynomial.coeff_monomial, hne]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun e' he' => ?_
    have hne : e' ≠ e := fun heq => h (heq ▸ (Finset.mem_filter.mp he').2)
    simp [MvPolynomial.coeff_monomial, hne]

lemma bihomComponent_zero {N M : ℕ} (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (0 : BihomRing N M) = 0 := by
  apply MvPolynomial.ext; intro e; simp [bihomComponent_coeff]

lemma bihomComponent_add {N M : ℕ} (d₁ d₂ : ℕ) (F G : BihomRing N M) :
    bihomComponent d₁ d₂ (F + G) = bihomComponent d₁ d₂ F + bihomComponent d₁ d₂ G := by
  apply MvPolynomial.ext; intro e
  simp only [bihomComponent_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

lemma bihomComponent_sub {N M : ℕ} (d₁ d₂ : ℕ) (F G : BihomRing N M) :
    bihomComponent d₁ d₂ (F - G) = bihomComponent d₁ d₂ F - bihomComponent d₁ d₂ G := by
  apply MvPolynomial.ext; intro e
  simp only [bihomComponent_coeff, MvPolynomial.coeff_sub]
  split_ifs <;> simp

lemma bihomComponent_sum {N M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BihomRing N M) (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (∑ i ∈ s, f i) = ∑ i ∈ s, bihomComponent d₁ d₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bihomComponent_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bihomComponent_add, ih, Finset.sum_insert ha]

lemma bihomComponent_of_mem {N M : ℕ} {d₁ d₂ e₁ e₂ : ℕ} {F : BihomRing N M}
    (hF : IsBihomogeneous F e₁ e₂) :
    bihomComponent d₁ d₂ F = if d₁ = e₁ ∧ d₂ = e₂ then F else 0 := by
  apply MvPolynomial.ext; intro e
  rw [bihomComponent_coeff]
  split_ifs with h1 h2 h2
  · rfl
  · by_contra hne
    have := hF hne
    exact h2 ⟨h1.1.symm.trans this.1, h1.2.symm.trans this.2⟩
  · by_contra hne
    have hne' : F.coeff e ≠ 0 := Ne.symm hne
    have := hF hne'
    exact h1 ⟨this.1.trans h2.1.symm, this.2.trans h2.2.symm⟩
  · simp

def bihomSupport {N M : ℕ} (F : BihomRing N M) : Finset (ℕ × ℕ) :=
  (Finset.range (F.totalDegree + 1)) ×ˢ (Finset.range (F.totalDegree + 1))

lemma sum_bihomComponent_bihomSupport {N M : ℕ} (F : BihomRing N M) :
    ∑ p ∈ bihomSupport F, bihomComponent p.1 p.2 F = F := by
  dsimp only [bihomSupport]
  rw [Finset.sum_product]
  exact sum_bihomComponent F

lemma mem_bihomSupport_of_ne_zero {N M : ℕ} {d₁ d₂ : ℕ} (F : BihomRing N M)
    (hne : bihomComponent d₁ d₂ F ≠ 0) : (d₁, d₂) ∈ bihomSupport F := by
  have hsupp : (bihomComponent d₁ d₂ F).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  rcases hsupp with ⟨e, he⟩
  have hcoeff : (bihomComponent d₁ d₂ F).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [bihomComponent_coeff] at hcoeff
  split_ifs at hcoeff with hdeg
  · have heF : e ∈ F.support := MvPolynomial.mem_support_iff.mpr hcoeff
    have hdeg_le : e.degree ≤ F.totalDegree := by
      have h1 : e.sum (fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree heF
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using h1
    have hsum : xDeg e + yDeg e = e.degree := xDeg_add_yDeg e
    rw [bihomSupport, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  · exact absurd rfl hcoeff

lemma isBihomogeneousIdeal_sup {N M : ℕ} {I J : Ideal (BihomRing N M)}
    (hI : IsBihomogeneousIdeal I) (hJ : IsBihomogeneousIdeal J) :
    IsBihomogeneousIdeal (I ⊔ J) := by
  intro F hF d₁ d₂
  rcases Submodule.mem_sup.mp hF with ⟨a, ha, b, hb, rfl⟩
  rw [bihomComponent_add]
  exact Submodule.add_mem_sup (hI a ha d₁ d₂) (hJ b hb d₁ d₂)

lemma coeff_xEmbed {N M : ℕ} (g : PolyRing ℂ N)
    (e : (Fin (N + 1) ⊕ Fin (M + 1)) →₀ ℕ) :
    (xEmbed N M g).coeff e =
      if ∀ j : Fin (M + 1), e (Sum.inr j) = 0 then
        g.coeff (Finsupp.comapDomain Sum.inl e Sum.inl_injective.injOn)
      else 0 := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    have hxe : xEmbed N M (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (Finsupp.mapDomain Sum.inl m) c := by
      simp [xEmbed, MvPolynomial.rename_monomial]
    rw [hxe, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h_eq : Finsupp.mapDomain Sum.inl m = e
    · rw [ite_eq_left h_eq]
      have h_r : ∀ j : Fin (M + 1), e (Sum.inr j) = 0 := by
        intro j
        rw [← h_eq, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi
      have hmap_inl : ∀ i : Fin (N + 1),
          (Finsupp.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1)) m) (Sum.inl i) = m i := fun i => by
        rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have h_comap : m = Finsupp.comapDomain Sum.inl e Sum.inl_injective.injOn := by
        ext i
        rw [Finsupp.comapDomain_apply, ← h_eq, hmap_inl]
      rw [ite_eq_left h_r, ite_eq_left h_comap]
    · rw [ite_eq_right h_eq]
      by_cases h_r : ∀ j : Fin (M + 1), e (Sum.inr j) = 0
      · rw [ite_eq_left h_r]
        have hmap_inl : ∀ i : Fin (N + 1),
            (Finsupp.mapDomain (Sum.inl : Fin (N + 1) → Fin (N + 1) ⊕ Fin (M + 1)) m) (Sum.inl i) = m i := fun i => by
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        have h_comap : m ≠ Finsupp.comapDomain Sum.inl e Sum.inl_injective.injOn := by
          intro heq; apply h_eq; ext x
          cases x with
          | inl i =>
            rw [hmap_inl, heq, Finsupp.comapDomain_apply]
          | inr j =>
            rw [h_r j, Finsupp.mapDomain_of_notMem_range]
            rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi
        rw [ite_eq_right h_comap]
      · rw [ite_eq_right h_r]
  | add p q ihp ihq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
    split_ifs <;> simp

lemma bihomComponent_xEmbed {N M : ℕ} (f : PolyRing ℂ N) (d₁ d₂ : ℕ) :
    bihomComponent d₁ d₂ (xEmbed N M f) =
      if d₂ = 0 then xEmbed N M (MvPolynomial.homogeneousComponent d₁ f) else 0 := by
  classical
  apply MvPolynomial.ext; intro e
  rw [bihomComponent_coeff]
  have hdeg_comap : (Finsupp.comapDomain Sum.inl e Sum.inl_injective.injOn).degree = xDeg e := by
    rw [Finsupp.degree_eq_sum]; rfl
  by_cases hd2 : d₂ = 0
  · subst hd2
    rw [ite_eq_left rfl, coeff_xEmbed, coeff_xEmbed]
    by_cases h_r : ∀ j : Fin (M + 1), e (Sum.inr j) = 0
    · have hy0 : yDeg e = 0 := Finset.sum_eq_zero fun j _ => h_r j
      rw [ite_eq_left h_r, ite_eq_left h_r, MvPolynomial.coeff_homogeneousComponent, hdeg_comap]
      by_cases hx : xDeg e = d₁
      · rw [ite_eq_left ⟨hx, hy0⟩, ite_eq_left hx]
      · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx]
    · have hy_ne : yDeg e ≠ 0 := by
        intro h0; apply h_r; intro j
        exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
      rw [ite_eq_right h_r, ite_eq_right h_r, ite_eq_right (fun h => hy_ne h.2)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hd2)]
    have h0 : (0 : BihomRing N M).coeff e = 0 := by simp
    rw [h0]
    by_cases h1 : xDeg e = d₁ ∧ yDeg e = d₂
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), coeff_xEmbed]
      have hnot_r : ¬ ∀ j : Fin (M + 1), e (Sum.inr j) = 0 := by
        intro hr; apply hd2
        rw [← h1.2]; exact Finset.sum_eq_zero fun j _ => hr j
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_r)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]

lemma isBihomogeneousIdeal_map_xEmbed {N M : ℕ} {I : Ideal (PolyRing ℂ N)}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N) I) :
    IsBihomogeneousIdeal (Ideal.map (xEmbed N M) I) := by
  have hspan : Ideal.map (xEmbed N M) I =
      Ideal.span ((xEmbed N M) '' (I : Set (PolyRing ℂ N))) := by
    rw [Ideal.map]
  rw [hspan]
  intro F hF d₁ d₂
  induction hF using Submodule.span_induction generalizing d₁ d₂ with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩
    rw [bihomComponent_xEmbed]
    split_ifs with hd₂
    · have hf' : MvPolynomial.homogeneousComponent d₁ f ∈ I := by
        have h1 := hI (d₁ : ℤ) hf
        change (if 0 ≤ (d₁ : ℤ) then MvPolynomial.homogeneousComponent (d₁ : ℤ).toNat f else 0) ∈ I at h1
        simpa using h1
      exact Ideal.subset_span ⟨_, hf', rfl⟩
    · exact Ideal.zero_mem _
  | zero => rw [bihomComponent_zero]; exact Ideal.zero_mem _
  | add x y _ _ ihx ihy => rw [bihomComponent_add]; exact Ideal.add_mem _ (ihx d₁ d₂) (ihy d₁ d₂)
  | smul a x _ ihx =>
    change bihomComponent d₁ d₂ (a * x) ∈ _
    rw [← sum_bihomComponent_bihomSupport a, Finset.sum_mul, bihomComponent_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← sum_bihomComponent_bihomSupport x, Finset.mul_sum, bihomComponent_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    have hmul := (bihomComponent_isBihomogeneous p.1 p.2 a).mul
      (bihomComponent_isBihomogeneous q.1 q.2 x)
    rw [bihomComponent_of_mem hmul]
    split_ifs with heq
    · exact Ideal.mul_mem_left _ _ (ihx q.1 q.2)
    · exact Ideal.zero_mem _

lemma isBihomogeneousIdeal_subvarietyTotalIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) :
    IsBihomogeneousIdeal (subvarietyTotalIdeal M gens) :=
  isBihomogeneousIdeal_sup (isBihomogeneousIdeal_reesBlowupIdeal gens hgens)
    (isBihomogeneousIdeal_map_xEmbed (baseModelIdeal_isGradedSubmodule M))

lemma isBihomogeneousIdeal_subvarietyBlowupIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ) :
    IsBihomogeneousIdeal (subvarietyBlowupIdeal M gens k_seg) :=
  bihomSatIdeal_isBihomogeneousIdeal k_seg (subvarietyTotalIdeal M gens)
    (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens)

/-- Strict-transform Rees evaluation `BihomRing M.N M_gen →ₐ[ℂ] Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M)`. -/
def subvarietyReesEval (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) :
    BihomRing M.N M_gen →ₐ[ℂ] Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ (baseModelIdeal M))).comp (reesEvalHom gens)

/-- The prime bihomogeneous strict-transform ideal `ker (subvarietyReesEval M gens)`. -/
def strictTransformIdeal (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) : Ideal (BihomRing M.N M_gen) :=
  RingHom.ker (subvarietyReesEval M gens).toRingHom

lemma strictTransformIdeal_isPrime (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) :
    (strictTransformIdeal M gens).IsPrime := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  have : IsDomain (Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M)) := inferInstance
  exact RingHom.ker_isPrime (subvarietyReesEval M gens).toRingHom

lemma reesEvalHom_xEmbed {N M : ℕ} (gens : Fin (M + 1) → PolyRing ℂ N) (f : PolyRing ℂ N) :
    reesEvalHom gens (xEmbed N M f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [xEmbed, MvPolynomial.rename_C, reesEvalHom_C]
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
  | mul_X p i ihp =>
    rw [map_mul, map_mul, ihp, xEmbed, MvPolynomial.rename_X, reesEvalHom_X_inl, map_mul]

lemma subvarietyReesEval_xEmbed (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (f : PolyRing ℂ M.N) :
    subvarietyReesEval M gens (xEmbed M.N M_gen f) =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) f) := by
  change Polynomial.map (Ideal.Quotient.mk (baseModelIdeal M)) (reesEvalHom gens (xEmbed M.N M_gen f)) = _
  rw [reesEvalHom_xEmbed, Polynomial.map_C]

lemma subvarietyTotalIdeal_le_strictTransformIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) :
    subvarietyTotalIdeal M gens ≤ strictTransformIdeal M gens := by
  refine sup_le ?_ ?_
  · intro F hF
    change subvarietyReesEval M gens F = 0
    have h0 : reesEvalHom gens F = 0 := hF
    simp [subvarietyReesEval, h0]
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change subvarietyReesEval M gens (xEmbed M.N M_gen f) = 0
    rw [subvarietyReesEval_xEmbed, (Ideal.Quotient.eq_zero_iff_mem).mpr hf, map_zero]

set_option maxHeartbeats 600000 in
lemma isBihomogeneousIdeal_strictTransformIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) :
    IsBihomogeneousIdeal (strictTransformIdeal M gens) := by
  intro F hF d₁ d₂
  change subvarietyReesEval M gens (bihomComponent d₁ d₂ F) = 0
  have hF0 : subvarietyReesEval M gens F = 0 := hF
  -- Decompose `F = ∑ p, bihomComponent p.1 p.2 F` and match `(T^d₂)`-coefficient and homogeneous degree `d₁ + d₂ * k₀`
  have hcoeff_T : ∀ (p : ℕ × ℕ),
      ∃ A : PolyRing ℂ M.N, A.IsHomogeneous (p.1 + p.2 * k₀) ∧
        reesEvalHom gens (bihomComponent p.1 p.2 F) = Polynomial.C A * Polynomial.X ^ p.2 := by
    intro p
    have hbh := bihomComponent_isBihomogeneous p.1 p.2 F
    have hsum : bihomComponent p.1 p.2 F =
        ∑ e ∈ (bihomComponent p.1 p.2 F).support,
          MvPolynomial.monomial e ((bihomComponent p.1 p.2 F).coeff e) :=
      (bihomComponent p.1 p.2 F).as_sum
    have hterm : ∀ e ∈ (bihomComponent p.1 p.2 F).support,
        ∃ A_e : PolyRing ℂ M.N, A_e.IsHomogeneous (p.1 + p.2 * k₀) ∧
          reesEvalHom gens (MvPolynomial.monomial e ((bihomComponent p.1 p.2 F).coeff e)) =
            Polynomial.C A_e * Polynomial.X ^ p.2 := by
      intro e he
      have hdeg := hbh (MvPolynomial.mem_support_iff.mp he)
      refine ⟨MvPolynomial.C ((bihomComponent p.1 p.2 F).coeff e) *
        (∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^ (e (Sum.inl i))) *
        (∏ j : Fin (M_gen + 1), (gens j) ^ (e (Sum.inr j))), ?_, ?_⟩
      · have hC : (MvPolynomial.C ((bihomComponent p.1 p.2 F).coeff e) : PolyRing ℂ M.N).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C _ _
        have hX : (∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^ (e (Sum.inl i))).IsHomogeneous p.1 := by
          have h := MvPolynomial.IsHomogeneous.prod Finset.univ
            (fun i : Fin (M.N + 1) => (MvPolynomial.X i : PolyRing ℂ M.N) ^ (e (Sum.inl i)))
            (fun i => e (Sum.inl i))
            (fun i _ => by simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow (e (Sum.inl i)))
          have hsum_x : ∑ i : Fin (M.N + 1), e (Sum.inl i) = p.1 := hdeg.1
          rwa [hsum_x] at h
        have hG : (∏ j : Fin (M_gen + 1), (gens j) ^ (e (Sum.inr j))).IsHomogeneous (p.2 * k₀) := by
          have h := MvPolynomial.IsHomogeneous.prod Finset.univ
            (fun j : Fin (M_gen + 1) => (gens j) ^ (e (Sum.inr j)))
            (fun j => e (Sum.inr j) * k₀)
            (fun j _ => by simpa [Nat.mul_comm] using (hgens j).pow (e (Sum.inr j)))
          have hsum_e : ∑ j : Fin (M_gen + 1), e (Sum.inr j) * k₀ = p.2 * k₀ := by
            rw [← Finset.sum_mul, ← hdeg.2]; rfl
          rwa [hsum_e] at h
        have hmul := (hC.mul hX).mul hG
        simpa [zero_add] using hmul
      · rw [MvPolynomial.monomial_eq, map_mul, reesEvalHom_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fintype.prod_sum_type, map_mul, map_prod, map_prod]
        have hL : (∏ i : Fin (M.N + 1), reesEvalHom gens (MvPolynomial.X (Sum.inl i)) ^ e (Sum.inl i)) =
            Polynomial.C (∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^ e (Sum.inl i)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [reesEvalHom, map_pow]
        have hR : (∏ j : Fin (M_gen + 1), reesEvalHom gens (MvPolynomial.X (Sum.inr j)) ^ e (Sum.inr j)) =
            Polynomial.C (∏ j : Fin (M_gen + 1), gens j ^ e (Sum.inr j)) * Polynomial.X ^ p.2 := by
          have h1 : ∀ j : Fin (M_gen + 1),
              reesEvalHom gens (MvPolynomial.X (Sum.inr j)) ^ e (Sum.inr j) =
                Polynomial.C (gens j ^ e (Sum.inr j)) * Polynomial.X ^ e (Sum.inr j) := fun j => by
            simp [reesEvalHom, mul_pow, ← map_pow]
          rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, ← map_prod,
              Finset.prod_pow_eq_pow_sum]
          have hsum_y : ∑ j : Fin (M_gen + 1), e (Sum.inr j) = p.2 := hdeg.2
          rw [hsum_y]
        simp only [map_pow]; rw [hL, hR, map_mul, map_mul]; ring
    choose A_e hAe_hom hAe_eq using hterm
    refine ⟨∑ e ∈ (bihomComponent p.1 p.2 F).support.attach, A_e e.1 e.2, ?_, ?_⟩
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => hAe_hom e.1 e.2
    · conv_lhs => rw [hsum]
      rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun e _ => hAe_eq e.1 e.2
  choose A hA_hom hA_eq using hcoeff_T
  have hmk_sum : (∑ p ∈ (bihomSupport F),
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (A p)) * Polynomial.X ^ p.2) = 0 := by
    have h1 : subvarietyReesEval M gens (∑ p ∈ bihomSupport F, bihomComponent p.1 p.2 F) = 0 := by
      rwa [sum_bihomComponent_bihomSupport]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = Polynomial.map (Ideal.Quotient.mk (baseModelIdeal M)) (reesEvalHom gens (bihomComponent p.1 p.2 F))
    rw [hA_eq p, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hd2_coeff : Ideal.Quotient.mk (baseModelIdeal M)
      (∑ p ∈ (bihomSupport F).filter (fun p => p.2 = d₂), A p) = 0 := by
    have hc := congrArg (fun q : Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) => q.coeff d₂) hmk_sum
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    rw [map_sum, Finset.sum_filter]
    rw [show (∑ x ∈ bihomSupport F, if x.2 = d₂ then (Ideal.Quotient.mk (baseModelIdeal M)) (A x) else 0) =
      ∑ b ∈ bihomSupport F, (Polynomial.C ((Ideal.Quotient.mk (baseModelIdeal M)) (A b)) * Polynomial.X ^ b.2).coeff d₂ from
      Finset.sum_congr rfl fun p _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hp : p.2 = d₂
        · simp [hp]
        · simp [hp, Ne.symm hp]]
    exact hc
  have hmem_base : (∑ p ∈ (bihomSupport F).filter (fun p => p.2 = d₂), A p) ∈ baseModelIdeal M :=
    (Ideal.Quotient.eq_zero_iff_mem).mp hd2_coeff
  have hcomp_base : MvPolynomial.homogeneousComponent (d₁ + d₂ * k₀)
      (∑ p ∈ (bihomSupport F).filter (fun p => p.2 = d₂), A p) ∈ baseModelIdeal M := by
    have h1 := baseModelIdeal_isGradedSubmodule M ((d₁ + d₂ * k₀ : ℕ) : ℤ) hmem_base
    change (if 0 ≤ ((d₁ + d₂ * k₀ : ℕ) : ℤ) then
      MvPolynomial.homogeneousComponent ((d₁ + d₂ * k₀ : ℕ) : ℤ).toNat _ else 0) ∈ baseModelIdeal M at h1
    have hnn : (0 : ℤ) ≤ ((d₁ + d₂ * k₀ : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [ite_eq_left hnn, Int.toNat_natCast] at h1
    exact h1
  have hcomp_eq : MvPolynomial.homogeneousComponent (d₁ + d₂ * k₀)
      (∑ p ∈ (bihomSupport F).filter (fun p => p.2 = d₂), A p) =
      if (d₁, d₂) ∈ bihomSupport F then A (d₁, d₂) else 0 := by
    rw [map_sum]
    by_cases hmem : (d₁, d₂) ∈ bihomSupport F
    · rw [ite_eq_left hmem, Finset.sum_eq_single (d₁, d₂)]
      · rw [MvPolynomial.homogeneousComponent_of_mem (hA_hom (d₁, d₂))]; simp
      · intro p hp hne
        have hp2 : p.2 = d₂ := (Finset.mem_filter.mp hp).2
        have hdeg_ne : d₁ + d₂ * k₀ ≠ p.1 + p.2 * k₀ := by
          intro heq; apply hne; rw [hp2] at heq; ext
          · omega
          · exact hp2
        rw [MvPolynomial.homogeneousComponent_of_mem (hA_hom p), ite_eq_right hdeg_ne]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr (show (d₁, d₂) ∈ bihomSupport F ∧ (d₁, d₂).2 = d₂ from ⟨hmem, rfl⟩)) hnot
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_mem : p ∈ bihomSupport F := (Finset.mem_filter.mp hp).1
      have hp2 : p.2 = d₂ := (Finset.mem_filter.mp hp).2
      have hne : p ≠ (d₁, d₂) := fun heq => hmem (heq ▸ hp_mem)
      have hdeg_ne : d₁ + d₂ * k₀ ≠ p.1 + p.2 * k₀ := by
        intro heq; apply hne; rw [hp2] at heq; ext
        · omega
        · exact hp2
      rw [MvPolynomial.homogeneousComponent_of_mem (hA_hom p), ite_eq_right hdeg_ne]
  rw [hcomp_eq] at hcomp_base
  change Polynomial.map (Ideal.Quotient.mk (baseModelIdeal M)) (reesEvalHom gens (bihomComponent d₁ d₂ F)) = 0
  by_cases hmem : (d₁, d₂) ∈ bihomSupport F
  · rw [ite_eq_left hmem] at hcomp_base
    rw [hA_eq (d₁, d₂), Polynomial.map_mul, Polynomial.map_C,
        (Ideal.Quotient.eq_zero_iff_mem).mpr hcomp_base, map_zero, zero_mul]
  · have hzero : bihomComponent d₁ d₂ F = 0 := by
      by_contra hne
      exact hmem (mem_bihomSupport_of_ne_zero F hne)
    rw [hzero, map_zero, Polynomial.map_zero]

lemma subvarietyBlowupIdeal_le_strictTransformIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M) :
    subvarietyBlowupIdeal M gens k_seg ≤ strictTransformIdeal M gens := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  rcases hgen_not with ⟨j₀, hj₀_not⟩
  intro F ⟨r, hr⟩
  let ν₀ := pureVertex k_seg (0 : Fin (M.N + 1)) j₀
  have hmem := subvarietyTotalIdeal_le_strictTransformIdeal M gens (hr ν₀)
  change subvarietyReesEval M gens
    ((weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν₀)) ^ r * F) = 0 at hmem
  rw [map_mul, map_pow] at hmem
  have hX0_not : (MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ∉ baseModelIdeal M := by
    intro h0
    have hphi0 : M.phi (MvPolynomial.X 0) = 0 := by
      rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥
        (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))), Ideal.mem_bot] at h0
      exact h0
    rw [M.phi_X_zero] at hphi0
    exact one_ne_zero hphi0
  have hν_ne : subvarietyReesEval M gens (weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν₀)) ≠ 0 := by
    change Polynomial.map (Ideal.Quotient.mk (baseModelIdeal M))
      (blowupProjEvalHom gens k_seg (MvPolynomial.X ν₀)) ≠ 0
    rw [blowupProjEvalHom_X, zPoly_pureVertex, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow]
    apply mul_ne_zero _ Polynomial.X_ne_zero
    rw [ne_eq, Polynomial.C_eq_zero]
    apply mul_ne_zero
    · exact pow_ne_zero k_seg (fun h => hX0_not ((Ideal.Quotient.eq_zero_iff_mem).mp h))
    · exact fun h => hj₀_not ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  exact (mul_eq_zero.mp hmem).resolve_left (pow_ne_zero r hν_ne)

/-- **Required Theorem 1 (`subvarietyBlowupIdeal_memBlowupBihom`):**
Whenever `∃ j₀, gens j₀ ∉ baseModelIdeal M`, the saturated embedded subvariety blow-up ideal
`subvarietyBlowupIdeal M gens k_seg` lies in `MemBlowupBihom gens k_seg`. -/
theorem subvarietyBlowupIdeal_memBlowupBihom
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M) :
    MemBlowupBihom gens k_seg (subvarietyBlowupIdeal M gens k_seg) := by
  refine ⟨isBihomogeneousIdeal_subvarietyBlowupIdeal M gens hgens k_seg,
    bihomSatIdeal_idem k_seg (subvarietyTotalIdeal M gens),
    le_trans le_sup_left (le_bihomSatIdeal k_seg _), ?_⟩
  intro htop
  have h1 : (1 : PolyRing ℂ (weightedSegreDim M.N M_gen k_seg)) ∈
      Ideal.comap (weightedSegreEmb M.N M_gen k_seg).toRingHom (subvarietyBlowupIdeal M gens k_seg) :=
    htop ▸ Submodule.mem_top
  have h1' : (1 : BihomRing M.N M_gen) ∈ strictTransformIdeal M gens :=
    subvarietyBlowupIdeal_le_strictTransformIdeal M gens k_seg hgen_not (by simpa using h1)
  exact (strictTransformIdeal_isPrime M gens).ne_top (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)

/-- Every coordinate basis section of `ConcreteProjectiveModel.mkCanonical` is nonzero. -/
lemma mkCanonical_basisSec_ne_zero (A B : ℂ) (m : ℕ)
    (w₀ : ℝ) (hw₀ : 0 < w₀) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (R : ℝ) (hR : 0 < R)
    (j : Fin ((ConcreteProjectiveModel.mkCanonical A B m w₀ hw₀ w hw R hR).N + 1)) :
    (ConcreteProjectiveModel.mkCanonical A B m w₀ hw₀ w hw R hR).basisSec j ≠ 0 := by
  dsimp only [ConcreteProjectiveModel.mkCanonical, polarBasisElem]
  intro h0
  set idx := (canonicalBasisEquiv (w₀ := w₀) hw hR j).1
  have hc := congrArg (fun p : R_EA A B m => p.coeff (Finsupp.equivFunOnFinite.symm idx.1)) h0
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  split_ifs at hc with hb
  · have hp := congrArg WeierstrassCoordRing.p hc
    exact pow_ne_zero idx.2.1 Polynomial.X_ne_zero hp
  · have hq := congrArg WeierstrassCoordRing.q hc
    exact pow_ne_zero idx.2.1 Polynomial.X_ne_zero hq

end SubvarietyIdealBasics

/-! ### Section 2: Total-to-Strict Transform Cohomology Transfer (`strictTransform_cechH1_subsingleton_of_subvarietyBlowupIdeal`) -/

section TotalToStrictTransfer

variable {A_c B_c : ℂ} {m M_gen : ℕ}
variable {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Exactness of Čech cohomology on the right of a short exact sequence `0 → M' → M → M'' → 0`:
if `H^1(M) = 0` and `H^2(M') = 0`, then `H^1(M'') = 0`. -/
lemma cechH1_subsingleton_of_ses_right {K : Type*} [Field K] {N : ℕ}
    {M' M M'' : GradedSModule K N}
    (f : GradedSHom M' M) (g : GradedSHom M M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : ∀ u : M.carrier, g u = 0 ↔ ∃ u' : M'.carrier, f u' = u)
    (hM : Subsingleton (CechH 1 M)) (hM' : Subsingleton (CechH 2 M')) :
    Subsingleton (CechH 1 M'') := by
  rw [cechH_succ_subsingleton_iff 0 M'']
  intro c'' hc''
  have hlift : ∀ σ : Simplex N 1, ∃ u : LocDegZero M σ, LocDegZero.map g σ u = c'' σ :=
    fun σ => locDegZero_map_surjective g hg σ (c'' σ)
  choose c hc using hlift
  have hgc : cechMap g 1 c = c'' := funext hc
  have hgdc : cechMap g 2 (cechDiff M 1 c) = 0 := by
    rw [cechMap_cechDiff, hgc, hc'']
  have hpull : ∀ σ : Simplex N 2, ∃ a : LocDegZero M' σ,
      LocDegZero.map f σ a = cechDiff M 1 c σ :=
    fun σ => locDegZero_exact f g hexact σ _ (congrFun hgdc σ)
  choose a' ha' using hpull
  have hfa' : cechMap f 2 a' = cechDiff M 1 c := funext ha'
  have hda' : cechDiff M' 2 a' = 0 := by
    funext σ
    apply locDegZero_map_injective f hf σ
    have h1 : cechMap f 3 (cechDiff M' 2 a') = 0 := by
      rw [cechMap_cechDiff, hfa']
      have hdd := LinearMap.ext_iff.mp (cechDiff_comp_cechDiff M 1) c
      simpa [LinearMap.comp_apply] using hdd
    exact (congrFun h1 σ).trans (map_zero (LocDegZero.map f σ)).symm
  rcases (cechH_succ_subsingleton_iff 1 M').mp hM' a' hda' with ⟨b', hb'⟩
  let c₁ : CechCochain M 1 := c - cechMap f 1 b'
  have hdc₁ : cechDiff M 1 c₁ = 0 := by
    simp only [c₁, map_sub, ← cechMap_cechDiff, hb', hfa', sub_self]
  rcases (cechH_succ_subsingleton_iff 0 M).mp hM c₁ hdc₁ with ⟨d, hd⟩
  refine ⟨cechMap g 0 d, ?_⟩
  rw [← cechMap_cechDiff, hd]
  funext σ
  change LocDegZero.map g σ (c σ - LocDegZero.map f σ (b' σ)) = c'' σ
  rw [map_sub]
  have hgf : LocDegZero.map g σ (LocDegZero.map f σ (b' σ)) = 0 := by
    ext
    rcases (b' σ).prop with ⟨k, m', _, hbm'⟩
    change LocDegZero.mapLoc g σ (LocDegZero.mapLoc f σ (b' σ).val) = 0
    rw [hbm', LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk]
    rw [(hexact (f m')).mpr ⟨m', rfl⟩, LocalizedModule.zero_mk]
  rw [hgf, sub_zero, hc σ]

/-- For any bihomogeneous `F ∈ strictTransformIdeal M gens` of bidegree `(d₁, d₂)` and any `j`,
`(xEmbed (gens j)) ^ d₂ * F ∈ subvarietyTotalIdeal M gens`. -/
lemma xEmbed_gen_pow_mul_mem_subvarietyTotalIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    {d₁ d₂ : ℕ} {F : BihomRing M.N M_gen}
    (hF_bh : IsBihomogeneous F d₁ d₂)
    (hF_str : F ∈ strictTransformIdeal M gens)
    (j : Fin (M_gen + 1)) :
    (xEmbed M.N M_gen (gens j)) ^ d₂ * F ∈ subvarietyTotalIdeal M gens := by
  have hrel : ∀ r : Fin (M_gen + 1),
      xEmbed M.N M_gen (gens j) * (MvPolynomial.X (Sum.inr r) : BihomRing M.N M_gen) -
        xEmbed M.N M_gen (gens r) * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ∈
        reesBlowupIdeal gens := by
    intro r
    change reesEvalHom gens _ = 0
    rw [map_sub, map_mul, map_mul, reesEvalHom_xEmbed, reesEvalHom_xEmbed]
    simp only [reesEvalHom, MvPolynomial.aeval_X]
    ring
  have hmon_cong : ∀ (e : (Fin (M.N + 1) ⊕ Fin (M_gen + 1)) →₀ ℕ) (c : ℂ),
      yDeg e = d₂ →
      ∃ A_e : PolyRing ℂ M.N,
        reesEvalHom gens (MvPolynomial.monomial e c) = Polynomial.C A_e * Polynomial.X ^ d₂ ∧
        (xEmbed M.N M_gen (gens j)) ^ d₂ * MvPolynomial.monomial e c -
          xEmbed M.N M_gen A_e * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂ ∈
          reesBlowupIdeal gens := by
    intro e c hy
    let A_e : PolyRing ℂ M.N := MvPolynomial.C c *
      (∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^ (e (Sum.inl i))) *
      (∏ r : Fin (M_gen + 1), (gens r) ^ (e (Sum.inr r)))
    have heval_m : reesEvalHom gens (MvPolynomial.monomial e c) = Polynomial.C A_e * Polynomial.X ^ d₂ := by
      rw [MvPolynomial.monomial_eq, map_mul, reesEvalHom_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fintype.prod_sum_type, map_mul, map_prod, map_prod]
      have hL : (∏ i : Fin (M.N + 1), reesEvalHom gens (MvPolynomial.X (Sum.inl i)) ^ e (Sum.inl i)) =
          Polynomial.C (∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^ e (Sum.inl i)) := by
        rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_; simp [reesEvalHom, map_pow]
      have hR : (∏ r : Fin (M_gen + 1), reesEvalHom gens (MvPolynomial.X (Sum.inr r)) ^ e (Sum.inr r)) =
          Polynomial.C (∏ r : Fin (M_gen + 1), gens r ^ e (Sum.inr r)) * Polynomial.X ^ d₂ := by
        have h1 : ∀ r : Fin (M_gen + 1),
            reesEvalHom gens (MvPolynomial.X (Sum.inr r)) ^ e (Sum.inr r) =
              Polynomial.C (gens r ^ e (Sum.inr r)) * Polynomial.X ^ e (Sum.inr r) := fun r => by
          simp [reesEvalHom, mul_pow, ← map_pow]
        rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_mul_distrib, ← map_prod,
            Finset.prod_pow_eq_pow_sum]
        have hsum : ∑ r : Fin (M_gen + 1), e (Sum.inr r) = d₂ := hy
        rw [hsum]
      simp only [map_pow]; rw [hL, hR, map_mul, map_mul]; ring
    refine ⟨A_e, heval_m, ?_⟩
    change reesEvalHom gens _ = 0
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, reesEvalHom_xEmbed, reesEvalHom_xEmbed, heval_m]
    simp only [reesEvalHom, MvPolynomial.aeval_X, mul_pow, ← map_pow]
    ring
  have hF_sum : F = ∑ e ∈ F.support, MvPolynomial.monomial e (F.coeff e) := F.as_sum
  have hterm : ∀ e : {e // e ∈ F.support},
      ∃ A_e : PolyRing ℂ M.N,
        reesEvalHom gens (MvPolynomial.monomial e.1 (F.coeff e.1)) =
          Polynomial.C A_e * Polynomial.X ^ d₂ ∧
        (xEmbed M.N M_gen (gens j)) ^ d₂ * MvPolynomial.monomial e.1 (F.coeff e.1) -
          xEmbed M.N M_gen A_e * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂ ∈
          reesBlowupIdeal gens := fun e =>
    hmon_cong e.1 (F.coeff e.1) (hF_bh (MvPolynomial.mem_support_iff.mp e.2)).2
  choose A_e hAe_eval hAe_rees using hterm
  let A : PolyRing ℂ M.N := ∑ e ∈ F.support.attach, A_e e
  have hF_eval : reesEvalHom gens F = Polynomial.C A * Polynomial.X ^ d₂ := by
    conv_lhs => rw [hF_sum]
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun e _ => hAe_eval e
  have hA_base : A ∈ baseModelIdeal M := by
    have h0 : subvarietyReesEval M gens F = 0 := hF_str
    change Polynomial.map (Ideal.Quotient.mk (baseModelIdeal M)) (reesEvalHom gens F) = 0 at h0
    rw [hF_eval, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X] at h0
    have hc := congrArg (fun q : Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) => q.coeff d₂) h0
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero] at hc
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hc
  have hdiff_rees : (xEmbed M.N M_gen (gens j)) ^ d₂ * F -
      xEmbed M.N M_gen A * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂ ∈
      reesBlowupIdeal gens := by
    have hsum_eq : (xEmbed M.N M_gen (gens j)) ^ d₂ * F -
        xEmbed M.N M_gen A * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂ =
        ∑ e ∈ F.support.attach,
          ((xEmbed M.N M_gen (gens j)) ^ d₂ * MvPolynomial.monomial e.1 (F.coeff e.1) -
            xEmbed M.N M_gen (A_e e) * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
      congr 2
      rw [Finset.sum_attach F.support (fun e => MvPolynomial.monomial e (F.coeff e)), ← hF_sum]
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun e _ => hAe_rees e
  have hsplit : (xEmbed M.N M_gen (gens j)) ^ d₂ * F =
      ((xEmbed M.N M_gen (gens j)) ^ d₂ * F -
        xEmbed M.N M_gen A * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂) +
      xEmbed M.N M_gen A * (MvPolynomial.X (Sum.inr j) : BihomRing M.N M_gen) ^ d₂ := by ring
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff_rees
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (xEmbed M.N M_gen) hA_base))

/-- There exists `E ≥ 1` such that `xEmbed(u) * F ∈ subvarietyTotalIdeal M gens` for every
`u ∈ (Ideal.span (Set.range gens)) ^ E` and every `F ∈ strictTransformIdeal M gens`. -/
lemma exists_Jtr_pow_annihilates_strict_mod_total
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ u ∈ (Ideal.span (Set.range gens)) ^ E,
      ∀ F ∈ strictTransformIdeal M gens,
        xEmbed M.N M_gen u * F ∈ subvarietyTotalIdeal M gens := by
  have hfg : (strictTransformIdeal M gens).FG :=
    IsNoetherian.noetherian (strictTransformIdeal M gens)
  rcases hfg with ⟨S_gen, hS_gen⟩
  let E₀ : ℕ := max 1 (S_gen.sup fun G => (bihomSupport G).sup fun p => p.2)
  have hE₀_ge : 1 ≤ E₀ := le_max_left _ _
  have hgen_pow : ∀ j : Fin (M_gen + 1), ∀ F ∈ strictTransformIdeal M gens,
      (xEmbed M.N M_gen (gens j)) ^ E₀ * F ∈ subvarietyTotalIdeal M gens := by
    intro j F hF
    rw [← hS_gen] at hF
    induction hF using Submodule.span_induction with
    | mem G hG =>
      have hG_str : G ∈ strictTransformIdeal M gens := by
        rw [← hS_gen]; exact Ideal.subset_span hG
      rw [← sum_bihomComponent_bihomSupport G, Finset.mul_sum]
      refine Submodule.sum_mem _ fun p hp => ?_
      have hle : p.2 ≤ E₀ := le_trans
        (le_trans (Finset.le_sup (f := fun q : ℕ × ℕ => q.2) hp)
          (Finset.le_sup (f := fun G' : BihomRing M.N M_gen => (bihomSupport G').sup fun q => q.2) hG))
        (le_max_right _ _)
      have hpow : (xEmbed M.N M_gen (gens j)) ^ E₀ =
          (xEmbed M.N M_gen (gens j)) ^ (E₀ - p.2) * (xEmbed M.N M_gen (gens j)) ^ p.2 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, mul_assoc]
      exact Ideal.mul_mem_left _ _ (xEmbed_gen_pow_mul_mem_subvarietyTotalIdeal M gens
        (bihomComponent_isBihomogeneous p.1 p.2 G)
        (isBihomogeneousIdeal_strictTransformIdeal M gens hgens G hG_str p.1 p.2) j)
    | zero => rw [mul_zero]; exact Ideal.zero_mem _
    | add x y _ _ ihx ihy => rw [mul_add]; exact Ideal.add_mem _ ihx ihy
    | smul a x _ ihx =>
      change (xEmbed M.N M_gen (gens j)) ^ E₀ * (a * x) ∈ subvarietyTotalIdeal M gens
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ ihx
  let E : ℕ := (M_gen + 1) * E₀
  have hE1 : 1 ≤ E := Nat.mul_le_mul (Nat.succ_pos M_gen) hE₀_ge
  refine ⟨E, hE1, fun u hu F hF => ?_⟩
  have hspan_pow : (Ideal.span (Set.range gens)) ^ E =
      Ideal.span (Set.range fun σ : Fin E → Fin (M_gen + 1) => ∏ r : Fin E, gens (σ r)) := by
    apply le_antisymm
    · have hrec : ∀ k : ℕ, (Ideal.span (Set.range gens)) ^ k ≤
          Ideal.span (Set.range fun σ : Fin k → Fin (M_gen + 1) => ∏ r : Fin k, gens (σ r)) := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, Ideal.one_eq_top, top_le_iff]
          exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.elim0, by simp⟩) isUnit_one
        | succ k ih =>
          rw [pow_succ, Ideal.mul_le]
          intro a ha b hb
          have ha' := ih ha
          clear ha
          induction ha' using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨σ, rfl⟩
            induction hb using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨j, rfl⟩
              let σ' : Fin (k + 1) → Fin (M_gen + 1) := Fin.snoc σ j
              have hprod : (∏ r : Fin (k + 1), gens (σ' r)) = (∏ r : Fin k, gens (σ r)) * gens j := by
                rw [Fin.prod_univ_castSucc]
                simp [σ']
              rw [← hprod]
              exact Ideal.subset_span ⟨σ', rfl⟩
            | zero => rw [mul_zero]; exact Ideal.zero_mem _
            | add y₁ y₂ _ _ ih1 ih2 => rw [mul_add]; exact Ideal.add_mem _ ih1 ih2
            | smul c y _ ihy =>
              change (∏ r : Fin k, gens (σ r)) * (c * y) ∈ _
              rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ ihy
          | zero => rw [zero_mul]; exact Ideal.zero_mem _
          | add x₁ x₂ _ _ ih1 ih2 => rw [add_mul]; exact Ideal.add_mem _ ih1 ih2
          | smul c x _ ihx =>
            change (c * x) * b ∈ _
            rw [mul_assoc]; exact Ideal.mul_mem_left _ _ ihx
      exact hrec E
    · rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      have hprod : ∀ s : Finset (Fin E), (∏ r ∈ s, gens (σ r)) ∈ (Ideal.span (Set.range gens)) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (_ ^ s.card)]
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨σ a, rfl⟩) ih
      simpa using hprod Finset.univ
  rw [hspan_pow] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨σ, rfl⟩
    have hpig : ∃ j : Fin (M_gen + 1), E₀ ≤ (Finset.univ.filter fun r : Fin E => σ r = j).card := by
      by_contra hall; push Not at hall
      have hsum : ∑ j : Fin (M_gen + 1), (Finset.univ.filter fun r : Fin E => σ r = j).card = E := by
        rw [← Finset.card_biUnion (by
          intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2))]
        have huniv : Finset.univ.biUnion (fun j : Fin (M_gen + 1) => Finset.univ.filter fun r : Fin E => σ r = j) =
            Finset.univ := by ext r; simp
        rw [huniv, Finset.card_fin]
      have hlt : ∑ j : Fin (M_gen + 1), (Finset.univ.filter fun r : Fin E => σ r = j).card <
          ∑ _j : Fin (M_gen + 1), E₀ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hall j
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt
      omega
    rcases hpig with ⟨j, hj⟩
    rcases Finset.exists_subset_card_eq hj with ⟨S, hS_sub, hS_card⟩
    have hsplit : (∏ r : Fin E, gens (σ r)) =
        (∏ r ∈ Finset.univ \ S, gens (σ r)) * (gens j) ^ E₀ := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S)]
      congr 1
      have hconst : ∀ r ∈ S, gens (σ r) = gens j := fun r hr => by
        rw [(Finset.mem_filter.mp (hS_sub hr)).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hS_card]
    dsimp only; rw [hsplit, map_mul, map_pow, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hgen_pow j F hF)
  | zero => rw [map_zero, zero_mul]; exact Ideal.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add, add_mul]; exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
    change xEmbed M.N M_gen (c * x) * F ∈ _
    rw [map_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ ihx

/-- For any `k₀` and `E ≥ 1`, there exists `E' ≥ 1` such that for every coordinate `i : Fin (M.N + 1)`,
`(X i) ^ E' = u_i + X 0 * v_i` with `u_i ∈ (idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀) ^ E`. -/
lemma exists_X_pow_eq_Jtr_pow_add_X0_mul
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (k₀ E : ℕ) (hE : 1 ≤ E) :
    ∃ E' : ℕ, 1 ≤ E' ∧ ∀ i : Fin (M.N + 1),
      ∃ u v : PolyRing ℂ M.N,
        u ∈ (idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀) ^ E ∧
        (MvPolynomial.X i : PolyRing ℂ M.N) ^ E' = u + (MvPolynomial.X 0 : PolyRing ℂ M.N) * v := by
  let J₁ := concreteCentreIdeal M P d₀ d_aff g 1
  let J_tr := idealTrunc J₁ k₀
  by_cases hΛ : Nonempty Λ
  · let d : ℕ := Fintype.card Λ
    have hd1 : 1 ≤ d := Fintype.card_pos
    let M_exp : ℕ := max 1 (Finset.univ.sup fun lam : Λ =>
      2 * d₀ lam + (∑ l : Fin m, d_aff lam l) + 1)
    have hM1 : 1 ≤ M_exp := le_max_left _ _
    have hM_ge : ∀ lam : Λ, 2 * d₀ lam + (∑ l : Fin m, d_aff lam l) + 1 ≤ M_exp := fun lam =>
      le_trans (Finset.le_sup (f := fun lam : Λ => 2 * d₀ lam + (∑ l : Fin m, d_aff lam l) + 1) (Finset.mem_univ lam)) (le_max_right _ _)
    let E_tot : ℕ := M_exp * (k₀ + 1) * E
    have hEtot1 : 1 ≤ E_tot :=
      Nat.mul_le_mul (Nat.mul_le_mul hM1 (Nat.succ_pos k₀)) hE
    refine ⟨d * E_tot, Nat.mul_le_mul hd1 hEtot1, fun i => ?_⟩
    let c : Λ → ℂ := fun lam => evalPoint (P lam) (M.basisSec i)
    let L_i : PolyRing ℂ M.N :=
      ∏ lam : Λ, ((MvPolynomial.X i : PolyRing ℂ M.N) - MvPolynomial.C (c lam) * MvPolynomial.X 0)
    have hLi_hom : L_i.IsHomogeneous d := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun lam : Λ => (MvPolynomial.X i : PolyRing ℂ M.N) - MvPolynomial.C (c lam) * MvPolynomial.X 0)
        (fun _ => 1)
        (fun lam _ => MvPolynomial.IsHomogeneous.sub (MvPolynomial.isHomogeneous_X ℂ i)
          (by
            have hmul := (MvPolynomial.isHomogeneous_C (Fin (M.N + 1)) (c lam)).mul
              (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1)))
            simpa [zero_add] using hmul))
      simpa [d] using h
    have hLi_M : L_i ^ M_exp ∈ J₁ := by
      rw [show J₁ = concreteCentreIdeal M P d₀ d_aff g 1 from rfl, concreteCentreIdeal,
          mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ (by simpa [Nat.mul_comm] using hLi_hom.pow M_exp),
          Submodule.mem_iInf]
      intro lam
      rw [pow_one, map_pow]
      have hmax : M.phi L_i ∈ maxIdeal (P lam) := by
        rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lam)]
        refine Ideal.mul_mem_right _ _ ?_
        rw [mem_maxIdeal_iff]
        simp [map_sub, map_mul, M.phi_X, M.phi_C, M.basisSec_zero, c]
      exact maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
        (Ideal.pow_le_pow_right (hM_ge lam) (Ideal.pow_mem_pow hmax M_exp))
    have hLi_tr : L_i ^ (M_exp * (k₀ + 1)) ∈ J_tr := by
      have hpow_hom : (L_i ^ (M_exp * (k₀ + 1))).IsHomogeneous (d * (M_exp * (k₀ + 1))) := by
        simpa [Nat.mul_comm] using hLi_hom.pow (M_exp * (k₀ + 1))
      have hmem_J1 : L_i ^ (M_exp * (k₀ + 1)) ∈ J₁ := by
        rw [pow_mul]
        exact Ideal.pow_mem_pow hLi_M (k₀ + 1) |> Ideal.pow_le_self (Nat.succ_ne_zero k₀)
      have hdeg_ge : k₀ ≤ d * (M_exp * (k₀ + 1)) := by
        have h1 : 1 * (1 * (k₀ + 1)) ≤ d * (M_exp * (k₀ + 1)) :=
          Nat.mul_le_mul hd1 (Nat.mul_le_mul hM1 le_rfl)
        omega
      refine ⟨hmem_J1, fun m hm => ?_⟩
      rw [MvPolynomial.homogeneousComponent_of_mem hpow_hom]
      have hne : m ≠ d * (M_exp * (k₀ + 1)) := by omega
      simp [hne]
    have hLi_Etot : L_i ^ E_tot ∈ J_tr ^ E := by
      dsimp only [E_tot]; rw [pow_mul]; exact Ideal.pow_mem_pow hLi_tr E
    -- Expand `L_i = X i ^ d - X 0 * R_i` and `L_i ^ E_tot = X i ^ (d * E_tot) - X 0 * v`
    have hLi_expand : ∃ R_i : PolyRing ℂ M.N,
        L_i = (MvPolynomial.X i : PolyRing ℂ M.N) ^ d - (MvPolynomial.X 0 : PolyRing ℂ M.N) * R_i := by
      have hgen : ∀ s : Finset Λ, ∃ R_s : PolyRing ℂ M.N,
          (∏ lam ∈ s, ((MvPolynomial.X i : PolyRing ℂ M.N) - MvPolynomial.C (c lam) * MvPolynomial.X 0)) =
            (MvPolynomial.X i : PolyRing ℂ M.N) ^ s.card - (MvPolynomial.X 0 : PolyRing ℂ M.N) * R_s := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert a s ha ih =>
          rcases ih with ⟨R_s, hRs⟩
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hRs, pow_succ]
          refine ⟨(MvPolynomial.X i : PolyRing ℂ M.N) * R_s + MvPolynomial.C (c a) *
              ((MvPolynomial.X i : PolyRing ℂ M.N) ^ s.card - (MvPolynomial.X 0 : PolyRing ℂ M.N) * R_s), ?_⟩
          ring
      simpa [L_i, d] using hgen Finset.univ
    rcases hLi_expand with ⟨R_i, hRi⟩
    have hpow_expand : ∀ k : ℕ, ∃ v : PolyRing ℂ M.N,
        (MvPolynomial.X i : PolyRing ℂ M.N) ^ (d * k) =
          L_i ^ k + (MvPolynomial.X 0 : PolyRing ℂ M.N) * v := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        rcases ih with ⟨v, hv⟩
        rw [Nat.mul_succ, pow_add, hv, pow_succ]
        refine ⟨L_i ^ k * R_i + v * (MvPolynomial.X i : PolyRing ℂ M.N) ^ d, ?_⟩
        rw [hRi]; ring
    rcases hpow_expand E_tot with ⟨v, hv⟩
    exact ⟨L_i ^ E_tot, v, hLi_Etot, hv⟩
  · have : IsEmpty Λ := not_nonempty_iff.mp hΛ
    have h1_J1 : (1 : PolyRing ℂ M.N) ∈ J₁ := by
      rw [show J₁ = concreteCentreIdeal M P d₀ d_aff g 1 from rfl, concreteCentreIdeal,
          mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ (MvPolynomial.isHomogeneous_one (Fin (M.N + 1)) ℂ),
          Submodule.mem_iInf]
      intro lam; exact IsEmpty.elim inferInstance lam
    refine ⟨max 1 (k₀ * E), le_max_left _ _, fun i => ?_⟩
    have hXi_tr : (MvPolynomial.X i : PolyRing ℂ M.N) ^ max 1 (k₀ * E) ∈ J_tr ^ E := by
      have h1 : (MvPolynomial.X i : PolyRing ℂ M.N) ^ (k₀ * E) ∈ J_tr ^ E := by
        rw [pow_mul]
        have hXi : (MvPolynomial.X i : PolyRing ℂ M.N) ^ k₀ ∈ J_tr := by
          simpa using X_pow_mul_mem_idealTrunc J₁ k₀ h1_J1 i
        exact Ideal.pow_mem_pow hXi E
      have hle : k₀ * E ≤ max 1 (k₀ * E) := le_max_right _ _
      rw [← Nat.sub_add_cancel hle, pow_add]
      exact Ideal.mul_mem_left _ _ h1
    exact ⟨(MvPolynomial.X i : PolyRing ℂ M.N) ^ max 1 (k₀ * E), 0, hXi_tr, by simp⟩

/-- Kernel submodule `ker (bihomSliceModule I_tot → bihomSliceModule I_str)` at bidegree `(p, q)`. -/
def subvarietyKernelSubmodule
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ) (p q : ℤ) :
    Submodule (PolyRing ℂ (weightedSegreDim M.N M_gen k_seg))
      (bihomSliceModule (subvarietyTotalIdeal M gens)
        (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens) k_seg p q).carrier where
  carrier := { u | Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens) u.1 = 0 }
  zero_mem' := map_zero _
  add_mem' := fun {a b} ha hb => by
    change Ideal.Quotient.factor _ (a.1 + b.1) = 0
    rw [map_add, ha, hb, add_zero]
  smul_mem' := fun P {u} hu => by
    change Ideal.Quotient.factor _
      (Ideal.Quotient.mk (subvarietyTotalIdeal M gens) (weightedSegreEmb M.N M_gen k_seg P) * u.1) = 0
    rw [map_mul, hu, mul_zero]

lemma subvarietyKernelSubmodule_isGraded
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ) (p q : ℤ) :
    IsGradedSubmodule
      (bihomSliceModule (subvarietyTotalIdeal M gens)
        (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens) k_seg p q)
      (subvarietyKernelSubmodule M gens hgens k_seg p q) := by
  intro n u hu
  let u' : ↥(bihomSliceSubmodule (subvarietyTotalIdeal M gens)
      (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens) k_seg p q) := u
  change Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens)
    (bihomSliceProjFun (subvarietyTotalIdeal M gens) (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens) k_seg p q n u').1 = 0
  rw [bihomSliceProjFun_val]
  split_ifs with hnn
  · rcases Ideal.Quotient.mk_surjective u'.1 with ⟨G, hG⟩
    have hu' : Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens) u'.1 = 0 := hu
    rw [← hG] at hu' ⊢
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hu'
    rw [bihomQuotProj_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact isBihomogeneousIdeal_strictTransformIdeal M gens hgens G hu' _ _
  · exact map_zero _

/-- The graded kernel slice module `K(p, q)` of `bihomSliceModule I_tot → bihomSliceModule I_str`. -/
def subvarietyKernelSlice
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ) (p q : ℤ) :
    GradedSModule ℂ (weightedSegreDim M.N M_gen k_seg) :=
  gradedSubmodule
    (bihomSliceModule (subvarietyTotalIdeal M gens)
      (isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens) k_seg p q)
    (subvarietyKernelSubmodule M gens hgens k_seg p q)
    (subvarietyKernelSubmodule_isGraded M gens hgens k_seg p q)

set_option maxHeartbeats 600000 in
/-- Multiplication by `xEmbed(X 0)` as a `GradedSHom : K(p, q) → K(p + 1, q)`. -/
def subvarietyKernelMulX0
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg : ℕ) (p q : ℤ) :
    GradedSHom (subvarietyKernelSlice M gens hgens k_seg p q)
      (subvarietyKernelSlice M gens hgens k_seg (p + 1) q) := by
  let I_tot := subvarietyTotalIdeal M gens
  let hI_tot := isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens
  let x0 : BihomRing M.N M_gen := MvPolynomial.X (Sum.inl (0 : Fin (M.N + 1)))
  have hx0_bh : IsBihomogeneous x0 1 0 := by
    intro e he
    rw [MvPolynomial.coeff_X] at he
    have heq : e = Finsupp.single (Sum.inl (0 : Fin (M.N + 1))) 1 := by
      by_contra hne; exact he (ite_eq_right (Ne.symm hne))
    subst heq
    constructor
    · simp [xDeg, Finsupp.single_apply]
    · simp [yDeg]
  refine
    { toLinearMap :=
        { toFun := fun u =>
            ⟨⟨Ideal.Quotient.mk I_tot x0 * u.1.1, fun d₁ d₂ hne => by
              rcases Ideal.Quotient.mk_surjective u.1.1 with ⟨G, hG⟩
              rw [← hG, ← map_mul, bihomQuotProj_mk] at hne
              have hcomp : bihomComponent d₁ d₂ (x0 * G) =
                  if 1 ≤ d₁ then x0 * bihomComponent (d₁ - 1) d₂ G else 0 := by
                conv_lhs => rw [← sum_bihomComponent_bihomSupport G]
                rw [Finset.mul_sum, bihomComponent_sum]
                by_cases hd₁ : 1 ≤ d₁
                · rw [ite_eq_left hd₁]
                  by_cases hmem : (d₁ - 1, d₂) ∈ bihomSupport G
                  · rw [Finset.sum_eq_single (d₁ - 1, d₂)]
                    · have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous (d₁ - 1) d₂ G)
                      have h1 : 1 + (d₁ - 1) = d₁ := by omega
                      have h2 : 0 + d₂ = d₂ := zero_add d₂
                      rw [h1, h2] at hmul
                      simpa using bihomComponent_of_mem (d₁ := d₁) (d₂ := d₂) hmul
                    · intro r _ hne_r
                      have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous r.1 r.2 G)
                      rw [bihomComponent_of_mem hmul]
                      have hneq : ¬ (d₁ = 1 + r.1 ∧ d₂ = 0 + r.2) := by
                        rintro ⟨h1, h2⟩; apply hne_r; ext <;> omega
                      exact ite_eq_right hneq
                    · intro hnot; exact absurd hmem hnot
                  · have h0 : bihomComponent (d₁ - 1) d₂ G = 0 := by
                      by_contra hnz; exact hmem (mem_bihomSupport_of_ne_zero G hnz)
                    rw [h0, mul_zero]
                    refine Finset.sum_eq_zero fun r hr => ?_
                    have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous r.1 r.2 G)
                    rw [bihomComponent_of_mem hmul]
                    have hneq : ¬ (d₁ = 1 + r.1 ∧ d₂ = 0 + r.2) := by
                      rintro ⟨h1, h2⟩; apply hmem
                      have : r = (d₁ - 1, d₂) := by ext <;> omega
                      rwa [← this]
                    exact ite_eq_right hneq
                · rw [ite_eq_right hd₁]
                  refine Finset.sum_eq_zero fun r _ => ?_
                  have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous r.1 r.2 G)
                  rw [bihomComponent_of_mem hmul]
                  have hneq : ¬ (d₁ = 1 + r.1 ∧ d₂ = 0 + r.2) := by rintro ⟨h1, _⟩; omega
                  exact ite_eq_right hneq
              rw [hcomp] at hne
              split_ifs at hne with hd₁
              · have hne' : bihomQuotProj I_tot hI_tot (d₁ - 1) d₂ u.1.1 ≠ 0 := by
                  intro h0
                  rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
                  exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_left _ _ h0))
                rcases u.1.2 (d₁ - 1) d₂ hne' with ⟨n, hn1, hn2⟩
                exact ⟨n, by omega, hn2⟩
              · exact absurd (map_zero _) hne⟩, by
              change Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens)
                (Ideal.Quotient.mk I_tot x0 * u.1.1) = 0
              rw [map_mul, u.2, mul_zero]⟩
          map_add' := fun a b => Subtype.ext (Subtype.ext (mul_add _ a.1.1 b.1.1))
          map_smul' := fun P u => Subtype.ext (Subtype.ext (by
            change Ideal.Quotient.mk I_tot x0 *
              (Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg P) * u.1.1) =
              Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg P) *
              (Ideal.Quotient.mk I_tot x0 * u.1.1)
            ring)) }
      map_piece := fun n u hu => by
        refine ⟨fun hnn => ?_, fun hneg => ?_⟩
        · by_cases hp : 0 ≤ p + (n : ℤ) * (k_seg : ℤ)
          · have hnn' : 0 ≤ p + (n : ℤ) * (k_seg : ℤ) ∧ 0 ≤ q + n := ⟨hp, hnn.2⟩
            rcases Ideal.Quotient.mk_surjective u.1.1 with ⟨G, hG⟩
            have hproj : bihomQuotProj I_tot hI_tot (p + n * (k_seg : ℤ)).toNat (q + n).toNat u.1.1 = u.1.1 := hu.1 hnn'
            rw [← hG, bihomQuotProj_mk] at hproj
            have hdiff : bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G ∈ I_tot :=
              (Ideal.Quotient.eq).mp hproj
            change bihomQuotProj I_tot hI_tot (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat
              (Ideal.Quotient.mk I_tot x0 * u.1.1) = Ideal.Quotient.mk I_tot x0 * u.1.1
            rw [← hG, ← map_mul, bihomQuotProj_mk]
            have hmul_comp : bihomComponent (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat
                (x0 * bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G) =
                x0 * bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G := by
              have hbh := hx0_bh.mul (bihomComponent_isBihomogeneous
                (p + n * (k_seg : ℤ)).toNat (q + n).toNat G)
              have h1 : 1 + (p + n * (k_seg : ℤ)).toNat = (p + 1 + n * (k_seg : ℤ)).toNat := by omega
              have h2 : 0 + (q + n).toNat = (q + n).toNat := zero_add _
              rw [h1, h2] at hbh
              simpa using bihomComponent_of_mem (d₁ := (p + 1 + n * (k_seg : ℤ)).toNat)
                (d₂ := (q + n).toNat) hbh
            have hdiff2 : bihomComponent (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat (x0 * G) - x0 * G ∈ I_tot := by
              have hsub := hI_tot (x0 * (bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G))
                (Ideal.mul_mem_left _ _ hdiff) (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat
              rw [mul_sub, bihomComponent_sub, hmul_comp] at hsub
              have h3 : bihomComponent (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat (x0 * G) - x0 * G =
                  x0 * (bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G - G) -
                  (x0 * bihomComponent (p + n * (k_seg : ℤ)).toNat (q + n).toNat G -
                    bihomComponent (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat (x0 * G)) := by ring
              rw [h3]
              exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hdiff) hsub
            exact (Ideal.Quotient.eq).mpr hdiff2
          · have h0 : u.1.1 = 0 := hu.2 (fun h => hp h.1)
            change bihomQuotProj I_tot hI_tot (p + 1 + n * (k_seg : ℤ)).toNat (q + n).toNat
              (Ideal.Quotient.mk I_tot x0 * u.1.1) = Ideal.Quotient.mk I_tot x0 * u.1.1
            rw [h0, mul_zero, map_zero]
        · have hneg' : ¬ (0 ≤ p + (n : ℤ) * (k_seg : ℤ) ∧ 0 ≤ q + n) := fun h => hneg ⟨by omega, h.2⟩
          have h0 : u.1.1 = 0 := hu.2 hneg'
          change Ideal.Quotient.mk I_tot x0 * u.1.1 = 0
          rw [h0, mul_zero] }

/-- Multiplication by `xEmbed(X 0)` on `subvarietyKernelSlice` induces an isomorphism on
`CechH i` for every `i`, because `X_i ^ E' ∈ J_tr ^ E ⊔ ⟨X 0⟩` and `J_tr ^ E` annihilates `K`. -/
def subvarietyKernelMulX0_cechH_equiv
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)
    (p q : ℤ) (i : ℕ) :
    CechH i (subvarietyKernelSlice M gens hgens k_seg p q) ≃ₗ[ℂ]
      CechH i (subvarietyKernelSlice M gens hgens k_seg (p + 1) q) := by
  let I_tot := subvarietyTotalIdeal M gens
  let hI_tot := isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens
  let K₁ := subvarietyKernelSlice M gens hgens k_seg p q
  let K₂ := subvarietyKernelSlice M gens hgens k_seg (p + 1) q
  let φ : GradedSHom K₁ K₂ := subvarietyKernelMulX0 M gens hgens k_seg p q
  let x0 : BihomRing M.N M_gen := MvPolynomial.X (Sum.inl (0 : Fin (M.N + 1)))
  -- On every simplex `σ`, `LocDegZero.map φ σ` is bijective!
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim M.N M_gen k_seg) s),
      Function.Bijective (LocDegZero.map φ σ) := by
    rcases exists_Jtr_pow_annihilates_strict_mod_total M gens hgens with ⟨E, hE1, hE_ann⟩
    rcases exists_X_pow_eq_Jtr_pow_add_X0_mul M P d₀ d_aff g hg k₀ E hE1 with ⟨E', hE'1, hXi_all⟩
    have hX_eq_x0 : ∀ (j : Fin (M.N + 1)), ∃ v : PolyRing ℂ M.N,
        ∀ (G : BihomRing M.N M_gen), G ∈ strictTransformIdeal M gens →
          Ideal.Quotient.mk I_tot ((xEmbed M.N M_gen (MvPolynomial.X j)) ^ E' * G) =
            Ideal.Quotient.mk I_tot (x0 * (xEmbed M.N M_gen v * G)) := by
      intro j
      rcases hXi_all j with ⟨u_j, v_j, hu_j, hXj⟩
      refine ⟨v_j, fun G hG => ?_⟩
      apply Ideal.Quotient.eq.mpr
      have hu_span : u_j ∈ (Ideal.span (Set.range gens)) ^ E := by rwa [hspan]
      have hdiff : (xEmbed M.N M_gen (MvPolynomial.X j)) ^ E' * G -
          x0 * (xEmbed M.N M_gen v_j * G) = xEmbed M.N M_gen u_j * G := by
        have hx : (xEmbed M.N M_gen (MvPolynomial.X j)) ^ E' =
            xEmbed M.N M_gen u_j + x0 * xEmbed M.N M_gen v_j := by
          rw [← map_pow, hXj, map_add, map_mul]; simp [x0, xEmbed]
        rw [hx]; ring
      rw [hdiff]
      exact hE_ann u_j hu_span G hG
    intro s σ
    let ν₀ := σ 0
    let j₀ : Fin (M.N + 1) := projVertex hk_seg ν₀
    rcases hX_eq_x0 j₀ with ⟨v₀, hv₀⟩
    have hdiv_prod : ∃ Q : BihomRing M.N M_gen,
        weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) =
          xEmbed M.N M_gen (MvPolynomial.X j₀) * Q := by
      have hsp : ∃ Q₀ : PolyRing ℂ (weightedSegreDim M.N M_gen k_seg),
          simplexProd ℂ σ = MvPolynomial.X ν₀ * Q₀ := by
        refine ⟨∏ l ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ l), ?_⟩
        unfold simplexProd
        rw [← Finset.mul_prod_erase Finset.univ (fun l => (MvPolynomial.X (σ l) : PolyRing ℂ _))
          (Finset.mem_univ 0)]
      rcases hsp with ⟨Q₀, hQ₀⟩
      have hν_emb : ∃ Q₁ : BihomRing M.N M_gen,
          weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν₀) =
            xEmbed M.N M_gen (MvPolynomial.X j₀) * Q₁ := by
        let e := (weightedSegreEquiv M.N M_gen k_seg ν₀).1.1
        let r := (weightedSegreEquiv M.N M_gen k_seg ν₀).2
        have he_pos : 1 ≤ e j₀ := by
          have := projVertex_pos hk_seg ν₀
          omega
        refine ⟨xEmbed M.N M_gen (MvPolynomial.monomial (e - Finsupp.single j₀ 1) (1 : ℂ)) *
          MvPolynomial.X (Sum.inr r), ?_⟩
        have hwse : weightedSegreEmb M.N M_gen k_seg (MvPolynomial.X ν₀) =
            xMonomial ℂ e * MvPolynomial.X (Sum.inr r) := by
          simp [weightedSegreEmb, weightedSegreHom, e, r]
        rw [hwse]
        have hmon : MvPolynomial.X j₀ * MvPolynomial.monomial (e - Finsupp.single j₀ 1) (1 : ℂ) =
            MvPolynomial.monomial e (1 : ℂ) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
          ext j
          by_cases hj : j = j₀
          · subst hj; simp; omega
          · simp [hj]
        rw [← mul_assoc, ← map_mul, hmon]
        congr 1
        simp [xEmbed, xMonomial, MvPolynomial.rename_monomial]
      rcases hν_emb with ⟨Q₁, hQ₁⟩
      refine ⟨Q₁ * weightedSegreEmb M.N M_gen k_seg Q₀, ?_⟩
      rw [hQ₀, map_mul, hQ₁, mul_assoc]
    rcases hdiv_prod with ⟨Q_σ, hQ_σ⟩
    constructor
    · -- Injectivity of `LocDegZero.map φ σ`
      intro x y hxy
      have h0 : LocDegZero.map φ σ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      apply sub_eq_zero.mp
      rcases (x - y).prop with ⟨k, u, _, hval⟩
      have hmap0 : LocDegZero.mapLoc φ σ (x - y).val = 0 := congrArg LocDegZero.val h0
      rw [hval, LocDegZero.mapLoc_mk] at hmap0
      have hmk0 : LocalizedModule.mk (φ u) (simplexPow ℂ σ k) =
          (LocalizedModule.mk 0 1 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) K₂.carrier) := by
        simpa using hmap0
      rw [LocalizedModule.mk_eq] at hmk0
      rcases hmk0 with ⟨⟨_, t, rfl⟩, ht⟩
      simp only [Submonoid.smul_def, smul_zero, one_smul] at ht
      rcases Ideal.Quotient.mk_surjective u.1.1 with ⟨G, hG⟩
      have hG_str : G ∈ strictTransformIdeal M gens := by
        have h1 : Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens) u.1.1 = 0 := u.2
        rw [← hG, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
        exact h1
      have ht_mem : (weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ)) ^ t * (x0 * G) ∈ I_tot := by
        have h1 : ((simplexProd ℂ σ) ^ t • φ u).1.1 = 0 := congrArg (fun z : K₂.carrier => z.1.1) ht
        change Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ t)) *
          (Ideal.Quotient.mk I_tot x0 * u.1.1) = 0 at h1
        rw [← hG, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, map_pow] at h1
        exact h1
      have hkill : (simplexProd ℂ σ) ^ (E' + t) • u = 0 := by
        apply Subtype.ext; apply Subtype.ext
        change Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ (E' + t))) * u.1.1 = 0
        rw [← hG, pow_add, map_mul, map_pow, map_pow, ← map_mul]
        have h1 : Ideal.Quotient.mk I_tot
            (weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) ^ E' *
              weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) ^ t * G) =
            Ideal.Quotient.mk I_tot Q_σ ^ E' *
              Ideal.Quotient.mk I_tot (xEmbed M.N M_gen (MvPolynomial.X j₀) ^ E' *
                (weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) ^ t * G)) := by
          conv_lhs => arg 2; arg 1; arg 1; rw [hQ_σ, mul_pow]
          simp only [map_mul, map_pow]; ring
        rw [h1, hv₀ _ (Ideal.mul_mem_left _ _ hG_str), ← map_pow, ← map_mul]
        apply (Ideal.Quotient.eq_zero_iff_mem).mpr
        have h2 : Q_σ ^ E' * (x0 * (xEmbed M.N M_gen v₀ *
            (weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) ^ t * G))) =
            (Q_σ ^ E' * xEmbed M.N M_gen v₀) *
              (weightedSegreEmb M.N M_gen k_seg (simplexProd ℂ σ) ^ t * (x0 * G)) := by ring
        rw [h2]
        exact Ideal.mul_mem_left _ _ ht_mem
      apply LocDegZero.ext
      rw [hval]
      change LocalizedModule.mk u (simplexPow ℂ σ k) =
        (0 : LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) K₁.carrier)
      rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (simplexProd ℂ σ)), LocalizedModule.mk_eq]
      exact ⟨simplexPow ℂ σ (E' + t), by simp [simplexPow]; exact hkill⟩
    · -- Surjectivity of `LocDegZero.map φ σ`
      intro y
      rcases y.prop with ⟨k₀_y, u₀, hu₀, hval₀⟩
      -- Shift exponent by `sh = (-p).toNat + (-q).toNat` so both bidegree coordinates are ≥ 0
      let sh : ℕ := (-p).toNat + (-q).toNat
      let k : ℕ := k₀_y + sh
      let u : K₂.carrier := (simplexProd ℂ σ ^ sh) • u₀
      have hu : u ∈ K₂.piece ((k : ℤ) * (s + 1)) := by
        have hsm := LocDegZero.smul_simplexProd_pow (M := K₂) (σ := σ) sh ((k₀_y : ℤ) * (s + 1)) hu₀
        have hcast : (k₀_y : ℤ) * (s + 1) + (sh : ℤ) * (s + 1) = (k : ℤ) * (s + 1) := by
          dsimp only [k]; push_cast; ring
        rwa [hcast] at hsm
      have hval : y.val = LocalizedModule.mk u (simplexPow ℂ σ k) := by
        rw [hval₀, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp [Submonoid.smul_def, u, k, pow_add, smul_smul]
      rcases Ideal.Quotient.mk_surjective u.1.1 with ⟨G, hG⟩
      have hG_str : G ∈ strictTransformIdeal M gens := by
        have h1 : Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens) u.1.1 = 0 := u.2
        rw [← hG, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
        exact h1
      let d'_deg : ℤ := ((k + E' : ℕ) : ℤ) * (s + 1)
      have hd'_ge : (sh : ℤ) ≤ d'_deg := by
        have h1 : sh ≤ (k + E') * (s + 1) :=
          le_trans (Nat.le_add_left sh k₀_y)
            (le_trans (Nat.le_add_right k E') (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)))
        dsimp only [d'_deg]; exact_mod_cast h1
      have hnn_p : 0 ≤ p + d'_deg * (k_seg : ℤ) := by
        have h1 : (sh : ℤ) ≤ d'_deg * (k_seg : ℤ) :=
          le_trans hd'_ge (le_mul_of_one_le_right (by omega) (by exact_mod_cast hk_seg))
        omega
      have hnn_q : 0 ≤ q + d'_deg := by omega
      let d₁' : ℕ := (p + d'_deg * (k_seg : ℤ)).toNat
      let d₂' : ℕ := (q + d'_deg).toNat
      let W : BihomRing M.N M_gen := Q_σ ^ E' * (xEmbed M.N M_gen v₀ * G)
      have hW_str : W ∈ strictTransformIdeal M gens := Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hG_str)
      have h_eq_x0 : Ideal.Quotient.mk I_tot (x0 * W) =
          Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ E') * G) := by
        rw [map_pow, hQ_σ, mul_pow]
        have h1 : Ideal.Quotient.mk I_tot ((xEmbed M.N M_gen (MvPolynomial.X j₀) ^ E' * Q_σ ^ E') * G) =
            Ideal.Quotient.mk I_tot Q_σ ^ E' *
              Ideal.Quotient.mk I_tot (xEmbed M.N M_gen (MvPolynomial.X j₀) ^ E' * G) := by
          simp only [map_mul, map_pow]; ring
        rw [h1, hv₀ G hG_str, ← map_pow, ← map_mul]
        congr 1; dsimp only [W]; ring
      let Wc : BihomRing M.N M_gen := bihomComponent d₁' d₂' W
      have hWc_str : Wc ∈ strictTransformIdeal M gens :=
        isBihomogeneousIdeal_strictTransformIdeal M gens hgens W hW_str d₁' d₂'
      have hWc_eq_x0 : Ideal.Quotient.mk I_tot (x0 * Wc) =
          Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ E') * G) := by
        have hsm := LocDegZero.smul_simplexProd_pow (M := K₂) (σ := σ) E' ((k : ℤ) * (s + 1)) hu
        have hcast : (k : ℤ) * (s + 1) + (E' : ℤ) * (s + 1) = d'_deg := by
          dsimp only [d'_deg]; push_cast; ring
        rw [hcast] at hsm
        have hproj := hsm.1 ⟨by omega, hnn_q⟩
        change bihomQuotProj I_tot hI_tot (p + 1 + d'_deg * (k_seg : ℤ)).toNat (q + d'_deg).toNat
          (Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ E')) * u.1.1) =
          Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ E')) * u.1.1 at hproj
        rw [← hG, ← map_mul, ← h_eq_x0, bihomQuotProj_mk] at hproj
        have hx0_bh : IsBihomogeneous x0 1 0 := by
          intro e he
          rw [MvPolynomial.coeff_X] at he
          have heq : e = Finsupp.single (Sum.inl (0 : Fin (M.N + 1))) 1 := by
            by_contra hne; exact he (ite_eq_right (Ne.symm hne))
          subst heq
          exact ⟨by simp [xDeg, Finsupp.single_apply], by simp [yDeg]⟩
        have hcomp_x0W : bihomComponent (p + 1 + d'_deg * (k_seg : ℤ)).toNat (q + d'_deg).toNat (x0 * W) =
            x0 * Wc := by
          have hd1_eq : (p + 1 + d'_deg * (k_seg : ℤ)).toNat = 1 + d₁' := by dsimp only [d₁']; omega
          have hd2_eq : (q + d'_deg).toNat = d₂' := rfl
          rw [hd1_eq, hd2_eq]
          conv_lhs => rw [← sum_bihomComponent_bihomSupport W]
          rw [Finset.mul_sum, bihomComponent_sum]
          by_cases hmem : (d₁', d₂') ∈ bihomSupport W
          · rw [Finset.sum_eq_single (d₁', d₂')]
            · have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous d₁' d₂' W)
              rw [zero_add] at hmul
              simpa [Wc] using bihomComponent_of_mem (d₁ := 1 + d₁') (d₂ := d₂') hmul
            · intro r _ hne_r
              have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous r.1 r.2 W)
              rw [bihomComponent_of_mem hmul]
              have hneq : ¬ (1 + d₁' = 1 + r.1 ∧ d₂' = 0 + r.2) := by
                rintro ⟨h1, h2⟩; apply hne_r; ext <;> omega
              exact ite_eq_right hneq
            · intro hnot; exact absurd hmem hnot
          · have h0 : Wc = 0 := by
              by_contra hnz; exact hmem (mem_bihomSupport_of_ne_zero W hnz)
            rw [h0, mul_zero]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hmul := hx0_bh.mul (bihomComponent_isBihomogeneous r.1 r.2 W)
            rw [bihomComponent_of_mem hmul]
            have hneq : ¬ (1 + d₁' = 1 + r.1 ∧ d₂' = 0 + r.2) := by
              rintro ⟨h1, h2⟩; apply hmem
              have : r = (d₁', d₂') := by ext <;> omega
              rwa [← this]
            exact ite_eq_right hneq
        rw [hcomp_x0W] at hproj
        exact hproj.trans h_eq_x0
      let w_el : K₁.carrier :=
        ⟨⟨Ideal.Quotient.mk I_tot Wc, fun e₁ e₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · refine ⟨d'_deg, ?_, ?_⟩
            · have : e₁ = d₁' := heq.1; omega
            · have : e₂ = d₂' := heq.2; omega
          · exact absurd (map_zero _) hne⟩, by
          change Ideal.Quotient.factor (subvarietyTotalIdeal_le_strictTransformIdeal M gens)
            (Ideal.Quotient.mk I_tot Wc) = 0
          rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hWc_str⟩
      have hw_piece : w_el ∈ K₁.piece (((k + E' : ℕ) : ℤ) * (s + 1)) := by
        refine ⟨fun _ => ?_, fun hneg => absurd ⟨hnn_p, hnn_q⟩ hneg⟩
        change bihomQuotProj I_tot hI_tot d₁' d₂' (Ideal.Quotient.mk I_tot Wc) =
          Ideal.Quotient.mk I_tot Wc
        rw [bihomQuotProj_mk]
        simp [Wc, bihomComponent_bihomComponent]
      refine ⟨LocDegZero.mkFrac (M := K₁) (k + E') w_el hw_piece, ?_⟩
      ext
      change LocDegZero.mapLoc φ σ (LocalizedModule.mk w_el (simplexPow ℂ σ (k + E'))) = y.val
      rw [LocDegZero.mapLoc_mk, hval, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
      apply Subtype.ext; apply Subtype.ext
      change Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ k)) *
          (Ideal.Quotient.mk I_tot x0 * Ideal.Quotient.mk I_tot Wc) =
        Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg ((simplexProd ℂ σ) ^ (k + E'))) * u.1.1
      rw [← map_mul, hWc_eq_x0, ← hG, ← map_mul, ← map_mul]
      refine congrArg (Ideal.Quotient.mk I_tot) ?_
      rw [← mul_assoc, ← map_mul, ← pow_add]
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap φ s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map φ σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  have hH_bij : Function.Bijective (cechHMap φ i) := by
    cases i with
    | zero =>
      constructor
      · intro x y hxy; exact Subtype.ext ((hcm_bij 0).1 (congrArg Subtype.val hxy))
      · intro y
        rcases (hcm_bij 0).2 y.1 with ⟨c, hc⟩
        have hcoc : cechDiff K₁ 0 c = 0 := by
          apply (hcm_bij 1).1; rw [cechMap_cechDiff, hc, y.2, map_zero]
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
        rw [cechMap_cechDiff, ha, hb, map_sub]; rfl
      · intro y
        induction y using cechH_succ_ind with
        | h cy =>
        rcases (hcm_bij (q' + 1)).2 cy.1 with ⟨c, hc⟩
        have hcoc : cechDiff K₁ (q' + 1) c = 0 := by
          apply (hcm_bij (q' + 2)).1; rw [cechMap_cechDiff, hc, cy.2, map_zero]
        exact ⟨cechHMk ⟨c, hcoc⟩, by rw [cechHMap_succ_mk]; congr 1; exact Subtype.ext hc⟩
  exact LinearEquiv.ofBijective (cechHMap φ i) hH_bij

/-- Shifting the first bidegree coordinate of `subvarietyKernelSlice` by any `d : ℕ` induces a
`ℂ`-linear equivalence on `CechH i`. -/
def subvarietyKernelShift_cechH_equiv
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)
    (p q : ℤ) (i : ℕ) :
    ∀ d : ℕ,
      CechH i (subvarietyKernelSlice M gens hgens k_seg p q) ≃ₗ[ℂ]
        CechH i (subvarietyKernelSlice M gens hgens k_seg (p + (d : ℤ)) q)
  | 0 => by
    rw [Nat.cast_zero, add_zero]
  | d + 1 =>
    have h : p + ((d + 1 : ℕ) : ℤ) = (p + (d : ℤ)) + 1 := by push_cast; ring
    h ▸ (subvarietyKernelShift_cechH_equiv M P d₀ d_aff g hg hk_seg gens hgens hspan p q i d).trans
      (subvarietyKernelMulX0_cechH_equiv M P d₀ d_aff g hg hk_seg gens hgens hspan (p + (d : ℤ)) q i)

/-- The diagonal kernel slice `K(n * k_seg, n)` is isomorphic as a graded `S`-module to
`K(0, 0).twist n`, inducing a `ℂ`-linear equivalence on `CechH i`. -/
def subvarietyKernelSlice_diag_cechH_equiv
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (n : ℤ) (i : ℕ) :
    CechH i (subvarietyKernelSlice M gens hgens k_seg (n * (k_seg : ℤ)) n) ≃ₗ[ℂ]
      CechH i ((subvarietyKernelSlice M gens hgens k_seg 0 0).twist n) := by
  let I_tot := subvarietyTotalIdeal M gens
  let hI_tot := isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens
  let K_diag := subvarietyKernelSlice M gens hgens k_seg (n * (k_seg : ℤ)) n
  let K_tw := (subvarietyKernelSlice M gens hgens k_seg 0 0).twist n
  let fwd : GradedSHom K_diag K_tw :=
    { toLinearMap :=
        { toFun := fun u =>
            ⟨⟨u.1.1, fun d₁ d₂ hne => by
              rcases u.1.2 d₁ d₂ hne with ⟨r, hr1, hr2⟩
              exact ⟨r + n, by linarith, by omega⟩⟩, u.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_piece := fun r u hu => by
        refine ⟨fun hnn => ?_, fun hneg => ?_⟩
        · have h1 : 0 ≤ n * (k_seg : ℤ) + r * (k_seg : ℤ) ∧ 0 ≤ n + r := ⟨by linarith [hnn.1], by omega⟩
          have hp := hu.1 h1
          have heq1 : (n * (k_seg : ℤ) + r * (k_seg : ℤ)).toNat = (0 + (r + n) * (k_seg : ℤ)).toNat := by
            congr 1; ring
          have heq2 : (n + r).toNat = (0 + (r + n)).toNat := by congr 1; omega
          rwa [heq1, heq2] at hp
        · exact hu.2 (fun h => hneg ⟨by linarith [h.1], by omega⟩) }
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : K_tw.carrier => z.1.1) hxy)),
      fun y => ⟨⟨⟨y.1.1, fun d₁ d₂ hne => by
        rcases y.1.2 d₁ d₂ hne with ⟨r, hr1, hr2⟩
        exact ⟨r - n, by linarith, by omega⟩⟩, y.2⟩, rfl⟩⟩
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex (weightedSegreDim M.N M_gen k_seg) s),
      Function.Bijective (LocDegZero.map fwd σ) := fun s σ =>
    ⟨locDegZero_map_injective fwd hfwd_bij.1 σ, locDegZero_map_surjective fwd hfwd_bij.2 σ⟩
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap fwd s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map fwd σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  have hH_bij : Function.Bijective (cechHMap fwd i) := by
    cases i with
    | zero =>
      constructor
      · intro x y hxy; exact Subtype.ext ((hcm_bij 0).1 (congrArg Subtype.val hxy))
      · intro y
        rcases (hcm_bij 0).2 y.1 with ⟨c, hc⟩
        have hcoc : cechDiff K_diag 0 c = 0 := by
          apply (hcm_bij 1).1; rw [cechMap_cechDiff, hc, y.2, map_zero]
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
        rw [cechMap_cechDiff, ha, hb, map_sub]; rfl
      · intro y
        induction y using cechH_succ_ind with
        | h cy =>
        rcases (hcm_bij (q' + 1)).2 cy.1 with ⟨c, hc⟩
        have hcoc : cechDiff K_diag (q' + 1) c = 0 := by
          apply (hcm_bij (q' + 2)).1; rw [cechMap_cechDiff, hc, cy.2, map_zero]
        exact ⟨cechHMk ⟨c, hcoc⟩, by rw [cechHMap_succ_mk]; congr 1; exact Subtype.ext hc⟩
  exact LinearEquiv.ofBijective (cechHMap fwd i) hH_bij

/-- **Total-to-Strict Transform Cohomology Transfer (`strictTransform_cechH1_subsingleton_of_subvarietyBlowupIdeal`):**
Eventual `CechH 1` vanishing on `bihomSliceModule (subvarietyBlowupIdeal M gens k_seg) _ k_seg (n*(1-k₀)) n`
implies eventual `CechH 1` vanishing on `bihomSliceModule (strictTransformIdeal M gens) _ k_seg (n*(1-k₀)) n`. -/
theorem strictTransform_cechH1_subsingleton_of_subvarietyBlowupIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀_gen k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hH1_sub : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule (subvarietyBlowupIdeal M gens k_seg)
        (isBihomogeneousIdeal_subvarietyBlowupIdeal M gens hgens k_seg)
        k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁,
      Subsingleton (CechH 1 (bihomSliceModule (strictTransformIdeal M gens)
        (isBihomogeneousIdeal_strictTransformIdeal M gens hgens)
        k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) := by
  let I_tot := subvarietyTotalIdeal M gens
  let I_str := strictTransformIdeal M gens
  let hI_tot := isBihomogeneousIdeal_subvarietyTotalIdeal M gens hgens
  let hI_str := isBihomogeneousIdeal_strictTransformIdeal M gens hgens
  let K₀ := subvarietyKernelSlice M gens hgens k_seg 0 0
  have : Module.Finite (PolyRing ℂ (weightedSegreDim M.N M_gen k_seg))
      (bihomSliceModule I_tot hI_tot k_seg 0 0).carrier :=
    bihomSliceModule_finite hk_seg I_tot hI_tot 0 0
  have : IsNoetherian (PolyRing ℂ (weightedSegreDim M.N M_gen k_seg))
      (bihomSliceModule I_tot hI_tot k_seg 0 0).carrier :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite (PolyRing ℂ (weightedSegreDim M.N M_gen k_seg)) K₀.carrier :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (subvarietyKernelSubmodule M gens hgens k_seg 0 0))
  rcases serre_vanishing K₀ with ⟨n_K, hn_K⟩
  rcases hH1_sub with ⟨n₀, hn₀⟩
  refine ⟨max n₀ n_K.toNat, fun n hn => ?_⟩
  have hn_sub : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_K' : n_K ≤ (n : ℤ) := by
    have := le_trans (le_max_right n₀ n_K.toNat) hn; omega
  -- Step 1: Saturation equivalence from `subvarietyBlowupIdeal` to `subvarietyTotalIdeal`
  have hH1_sat := hn₀ n hn_sub
  let e_sat := bihomSliceModule_sat_cechH_equiv I_tot hI_tot k_seg
    ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ) 1
  have hH1_tot : Subsingleton (CechH 1 (bihomSliceModule I_tot hI_tot k_seg
      ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) :=
    ⟨fun a b => e_sat.injective (@Subsingleton.elim _ hH1_sat _ _)⟩
  -- Step 2: `H^2` of the kernel slice vanishes by X₀-shift to the diagonal + Serre vanishing
  have hH2_tw : Subsingleton (CechH 2 (K₀.twist (n : ℤ))) := hn_K (n : ℤ) hn_K' 2 (by omega)
  let d_sh : ℕ := n * (k_seg + k₀_gen - 1)
  have hshift_eq : (n : ℤ) * (1 - (k₀_gen : ℤ)) + (d_sh : ℤ) = (n : ℤ) * (k_seg : ℤ) := by
    have h1 : 1 ≤ k_seg + k₀_gen := le_trans hk_seg (Nat.le_add_right _ _)
    dsimp only [d_sh]; zify [h1]; ring
  let e_sh := subvarietyKernelShift_cechH_equiv M P d₀ d_aff g hg hk_seg gens hgens hspan
    ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ) 2 d_sh
  let e_diag := subvarietyKernelSlice_diag_cechH_equiv (k_seg := k_seg) M gens hgens (n : ℤ) 2
  have hH2_ker : Subsingleton (CechH 2 (subvarietyKernelSlice M gens hgens k_seg
      ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ))) := by
    have hH2_diag : Subsingleton (CechH 2 (subvarietyKernelSlice M gens hgens k_seg
        ((n : ℤ) * (k_seg : ℤ)) (n : ℤ))) :=
      ⟨fun a b => e_diag.injective (@Subsingleton.elim _ hH2_tw _ _)⟩
    have hH2_sh : Subsingleton (CechH 2 (subvarietyKernelSlice M gens hgens k_seg
        ((n : ℤ) * (1 - (k₀_gen : ℤ)) + (d_sh : ℤ)) (n : ℤ))) :=
      hshift_eq.symm ▸ hH2_diag
    exact ⟨fun a b => e_sh.injective (@Subsingleton.elim _ hH2_sh _ _)⟩
  -- Step 3: Short exact sequence `0 → K → bihomSliceModule I_tot → bihomSliceModule I_str → 0`
  let M' := subvarietyKernelSlice M gens hgens k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)
  let M_mid := bihomSliceModule I_tot hI_tot k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)
  let M'' := bihomSliceModule I_str hI_str k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)
  let hle := subvarietyTotalIdeal_le_strictTransformIdeal M gens
  let f_inc : GradedSHom M' M_mid :=
    { toLinearMap := Submodule.subtype _
      map_piece := fun _ _ hx => hx }
  let g_quot : GradedSHom M_mid M'' :=
    { toLinearMap :=
        { toFun := fun u =>
            ⟨Ideal.Quotient.factor hle u.1, fun d₁ d₂ hne => by
              rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
              have hne' : bihomQuotProj I_tot hI_tot d₁ d₂ u.1 ≠ 0 := by
                intro h0
                rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
                rw [← hG] at hne
                change bihomQuotProj I_str hI_str d₁ d₂ (Ideal.Quotient.mk I_str G) ≠ 0 at hne
                rw [bihomQuotProj_mk] at hne
                exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (hle h0))
              exact u.2 d₁ d₂ hne'⟩
          map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
          map_smul' := fun P u => by
            apply Subtype.ext
            rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
            change Ideal.Quotient.factor hle
              (Ideal.Quotient.mk I_tot (weightedSegreEmb M.N M_gen k_seg P) * u.1) =
              Ideal.Quotient.mk I_str (weightedSegreEmb M.N M_gen k_seg P) *
              Ideal.Quotient.factor hle u.1
            rw [← hG, ← map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul] }
      map_piece := fun r u hu => by
        refine ⟨fun hnn => ?_, fun hneg => by
          change Ideal.Quotient.factor hle u.1 = 0
          rw [hu.2 hneg, map_zero]⟩
        rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
        have hproj := hu.1 hnn
        rw [← hG, bihomQuotProj_mk] at hproj
        have hdiff := (Ideal.Quotient.eq).mp hproj
        change bihomQuotProj I_str hI_str _ _ (Ideal.Quotient.factor hle u.1) =
          Ideal.Quotient.factor hle u.1
        rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
        exact (Ideal.Quotient.eq).mpr (hle hdiff) }
  have hg_surj : Function.Surjective g_quot := by
    intro y
    have hpiece : ∀ r : ℤ, ∃ u, g_quot u = M''.proj r y := by
      intro r
      by_cases hnn : 0 ≤ (n : ℤ) * (1 - (k₀_gen : ℤ)) + r * (k_seg : ℤ) ∧ 0 ≤ (n : ℤ) + r
      · rcases Ideal.Quotient.mk_surjective y.1 with ⟨G, hG⟩
        let Gc := bihomComponent ((n : ℤ) * (1 - (k₀_gen : ℤ)) + r * (k_seg : ℤ)).toNat
          ((n : ℤ) + r).toNat G
        refine ⟨⟨Ideal.Quotient.mk I_tot Gc, fun d₁ d₂ hne => by
          rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
          split_ifs at hne with heq
          · exact ⟨r, by omega, by omega⟩
          · exact absurd (map_zero _) hne⟩, Subtype.ext ?_⟩
        let y' : ↥(bihomSliceSubmodule I_str hI_str k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)) := y
        change Ideal.Quotient.mk I_str Gc = (bihomSliceProjFun I_str hI_str k_seg _ _ r y').1
        rw [bihomSliceProjFun_val, ite_eq_left_iff.mpr (fun hn => absurd hnn hn)]
        have hG' : Ideal.Quotient.mk I_str G = y'.1 := hG
        rw [← hG', bihomQuotProj_mk]
      · refine ⟨0, Subtype.ext ?_⟩
        let y' : ↥(bihomSliceSubmodule I_str hI_str k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)) := y
        change (0 : BihomRing M.N M_gen ⧸ I_str) = (bihomSliceProjFun I_str hI_str k_seg _ _ r y').1
        rw [bihomSliceProjFun_val, ite_eq_right_iff.mpr (fun h => absurd h hnn)]
    choose f hf using hpiece
    refine ⟨∑ r ∈ (M''.proj_support y).toFinset, f r, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← M''.sum_proj y (M''.proj_support y).toFinset
      (fun _ hr => (M''.proj_support y).mem_toFinset.mpr hr)]
    exact Finset.sum_congr rfl fun r _ => hf r
  exact cechH1_subsingleton_of_ses_right f_inc g_quot Subtype.val_injective hg_surj
    (fun u => ⟨fun h0 => ⟨⟨u, congrArg Subtype.val h0⟩, rfl⟩,
      fun ⟨u', hu'⟩ => Subtype.ext (hu' ▸ u'.2)⟩)
    hH1_tot hH2_ker

end TotalToStrictTransfer

/-! ### Section 3: Quadratic Integral-Closure `y`-Conductor Descent (`exists_X_pow_mul_mem_of_compat_pow`) -/

section YConductorDescent

variable {A_c B_c : ℂ} {m M_gen : ℕ}
variable {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- Galois involution `p(x) + y q(x) ↦ p(x) - y q(x)` on `WeierstrassCoordRing ℂ A B`. -/
def weierstrassConj (A B : ℂ) : WeierstrassCoordRing ℂ A B →+* WeierstrassCoordRing ℂ A B where
  toFun u := ⟨u.p, -u.q⟩
  map_one' := by apply WeierstrassCoordRing.ext <;> simp
  map_mul' u v := by
    apply WeierstrassCoordRing.ext
    · simp only [WeierstrassCoordRing.mul_p, neg_mul, mul_neg, neg_neg]
    · simp only [WeierstrassCoordRing.mul_q]; ring
  map_zero' := by apply WeierstrassCoordRing.ext <;> simp
  map_add' u v := by apply WeierstrassCoordRing.ext <;> simp [add_comm]

/-- Embedding `Polynomial ℂ →+* WeierstrassCoordRing ℂ A B` sending `p(x) ↦ ⟨p(x), 0⟩`. -/
def weierstrassOfPoly (A B : ℂ) : Polynomial ℂ →+* WeierstrassCoordRing ℂ A B where
  toFun p := ⟨p, 0⟩
  map_one' := by apply WeierstrassCoordRing.ext <;> simp
  map_mul' p q := by apply WeierstrassCoordRing.ext <;> simp
  map_zero' := by apply WeierstrassCoordRing.ext <;> simp
  map_add' p q := by apply WeierstrassCoordRing.ext <;> simp

/-- Galois involution `σ : R_EA A B m →+* R_EA A B m` sending `y ↦ -y` and fixing `ℂ[x, X_1, ..., X_m]`. -/
def rEAConj (A B : ℂ) (m : ℕ) : R_EA A B m →+* R_EA A B m :=
  MvPolynomial.map (weierstrassConj A B)

lemma rEAConj_invol (A B : ℂ) (m : ℕ) (f : R_EA A B m) :
    rEAConj A B m (rEAConj A B m f) = f := by
  dsimp only [rEAConj]
  rw [MvPolynomial.map_map]
  have hid : (weierstrassConj A B).comp (weierstrassConj A B) = RingHom.id _ := by
    ext u
    · simp [weierstrassConj]
    · simp [weierstrassConj]
  rw [hid, MvPolynomial.map_id]

/-- Embedding of the UFD `U := MvPolynomial (Fin m) (Polynomial ℂ)` into `R_EA A B m`. -/
def inclU (A B : ℂ) (m : ℕ) : MvPolynomial (Fin m) (Polynomial ℂ) →+* R_EA A B m :=
  MvPolynomial.map (weierstrassOfPoly A B)

lemma inclU_injective (A B : ℂ) (m : ℕ) : Function.Injective (inclU A B m) := by
  apply MvPolynomial.map_injective
  intro p q hpq
  exact congrArg WeierstrassCoordRing.p hpq

lemma rEAConj_inclU (A B : ℂ) (m : ℕ) (u : MvPolynomial (Fin m) (Polynomial ℂ)) :
    rEAConj A B m (inclU A B m u) = inclU A B m u := by
  dsimp only [rEAConj, inclU]
  rw [MvPolynomial.map_map]
  have hcomp : (weierstrassConj A B).comp (weierstrassOfPoly A B) = weierstrassOfPoly A B := by
    apply RingHom.ext; intro p
    apply WeierstrassCoordRing.ext <;> simp [weierstrassConj, weierstrassOfPoly]
  rw [hcomp]

/-- Even (`p`) part of `f ∈ R_EA A B m` in `U = MvPolynomial (Fin m) (Polynomial ℂ)`. -/
def rEAEvenPart (A B : ℂ) (m : ℕ) (f : R_EA A B m) : MvPolynomial (Fin m) (Polynomial ℂ) :=
  ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e).p

/-- Odd (`q`) part of `f ∈ R_EA A B m` in `U = MvPolynomial (Fin m) (Polynomial ℂ)`. -/
def rEAOddPart (A B : ℂ) (m : ℕ) (f : R_EA A B m) : MvPolynomial (Fin m) (Polynomial ℂ) :=
  ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e).q

lemma coeff_rEAEvenPart (A B : ℂ) (m : ℕ) (f : R_EA A B m) (e : Fin m →₀ ℕ) :
    (rEAEvenPart A B m f).coeff e = (f.coeff e).p := by
  dsimp only [rEAEvenPart]
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd he hnot
  · have h0 : f.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [h0, WeierstrassCoordRing.zero_p]
    refine Finset.sum_eq_zero fun e' he' => ?_
    have hne : e' ≠ e := fun h => he (h ▸ he')
    simp [MvPolynomial.coeff_monomial, hne]

lemma coeff_rEAOddPart (A B : ℂ) (m : ℕ) (f : R_EA A B m) (e : Fin m →₀ ℕ) :
    (rEAOddPart A B m f).coeff e = (f.coeff e).q := by
  dsimp only [rEAOddPart]
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd he hnot
  · have h0 : f.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [h0, WeierstrassCoordRing.zero_q]
    refine Finset.sum_eq_zero fun e' he' => ?_
    have hne : e' ≠ e := fun h => he (h ▸ he')
    simp [MvPolynomial.coeff_monomial, hne]

lemma rEA_decomp (A B : ℂ) (m : ℕ) (f : R_EA A B m) :
    f = inclU A B m (rEAEvenPart A B m f) +
      MvPolynomial.C (WeierstrassCoordRing.yGen A B) * inclU A B m (rEAOddPart A B m f) := by
  apply MvPolynomial.ext; intro e
  simp only [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  dsimp only [inclU]
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_rEAEvenPart, coeff_rEAOddPart]
  apply WeierstrassCoordRing.ext <;> simp [weierstrassOfPoly, WeierstrassCoordRing.yGen]

lemma rEA_eq_inclU_of_conj_eq (A B : ℂ) (m : ℕ) (f : R_EA A B m)
    (hconj : rEAConj A B m f = f) :
    f = inclU A B m (rEAEvenPart A B m f) := by
  apply MvPolynomial.ext; intro e
  dsimp only [inclU]
  rw [MvPolynomial.coeff_map, coeff_rEAEvenPart]
  have hc := congrArg (fun g : R_EA A B m => g.coeff e) hconj
  dsimp only [rEAConj] at hc
  rw [MvPolynomial.coeff_map] at hc
  have hq : -(f.coeff e).q = (f.coeff e).q :=
    congrArg WeierstrassCoordRing.q hc
  have hq0 : (f.coeff e).q = 0 := by
    have h2 : (2 : Polynomial ℂ) * (f.coeff e).q = 0 := by
      have : (f.coeff e).q + (f.coeff e).q = 0 := by
        calc (f.coeff e).q + (f.coeff e).q
            = (f.coeff e).q + -(f.coeff e).q := by rw [hq]
          _ = 0 := add_neg_cancel _
      rw [two_mul]; exact this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply WeierstrassCoordRing.ext
  · simp [weierstrassOfPoly]
  · simp [weierstrassOfPoly, hq0]

lemma rEA_yGen_sq (A B : ℂ) (m : ℕ) :
    (MvPolynomial.C (WeierstrassCoordRing.yGen A B) : R_EA A B m) ^ 2 =
      inclU A B m (MvPolynomial.C (weierstrassCubic A B)) := by
  apply MvPolynomial.ext; intro e
  rw [sq, ← map_mul, MvPolynomial.coeff_C]
  dsimp only [inclU]
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C]
  split_ifs with he
  · apply WeierstrassCoordRing.ext <;> simp [weierstrassOfPoly, WeierstrassCoordRing.yGen]
  · rfl

lemma rEAConj_yGen (A B : ℂ) (m : ℕ) :
    rEAConj A B m (MvPolynomial.C (WeierstrassCoordRing.yGen A B)) =
      -MvPolynomial.C (WeierstrassCoordRing.yGen A B) := by
  dsimp only [rEAConj]
  rw [MvPolynomial.map_C, ← map_neg]
  congr 1
  apply WeierstrassCoordRing.ext <;> simp [weierstrassConj, WeierstrassCoordRing.yGen]

/-- Ideal binomial power bound `(I ⊔ J) ^ k ≤ I ⊔ J ^ k`. -/
lemma ideal_sup_pow_le {R : Type*} [CommRing R] (I J : Ideal R) (k : ℕ) :
    (I ⊔ J) ^ k ≤ I ⊔ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    have ha' := ih ha
    rcases Submodule.mem_sup.mp ha' with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have hsplit : (a₁ + a₂) * (b₁ + b₂) = (a₁ * (b₁ + b₂) + a₂ * b₁) + a₂ * b₂ := by ring
    rw [hsplit]
    refine Submodule.add_mem_sup (I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_left _ hb₁)) ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul ha₂ hb₂

/-- In a UFD `U`, if `a / b ∈ FractionRing U` is integral over `U`, then `b ∣ a` in `U`. -/
lemma ufd_dvd_of_isIntegral_div {U : Type*} [CommRing U] [IsDomain U]
    [UniqueFactorizationMonoid U] {a b : U} (hb : b ≠ 0)
    (hint : IsIntegral U (algebraMap U (FractionRing U) a / algebraMap U (FractionRing U) b)) :
    b ∣ a := by
  have : IsIntegrallyClosed U := UniqueFactorizationMonoid.instIsIntegrallyClosed
  rcases IsIntegrallyClosed.isIntegral_iff.mp hint with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  apply IsFractionRing.injective U (FractionRing U)
  have hbK : algebraMap U (FractionRing U) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective U (FractionRing U))).mpr hb
  rw [map_mul, hr, mul_div_cancel₀ _ hbK]

lemma prod_gens_mem_pow {A : Type*} [CommRing A] {M_gen E : ℕ}
    (gens : Fin (M_gen + 1) → A) {J : Ideal A}
    (hspan : Ideal.span (Set.range gens) = J)
    (σ : Fin E → Fin (M_gen + 1)) (s : Finset (Fin E)) :
    (∏ r ∈ s, gens (σ r)) ∈ J ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (J ^ s.card)]
    exact Ideal.mul_mem_mul (by rw [← hspan]; exact Ideal.subset_span ⟨σ a, rfl⟩) ih

lemma ideal_pow_eq_span_prods {A : Type*} [CommRing A] {M_gen : ℕ}
    (gens : Fin (M_gen + 1) → A) {J : Ideal A}
    (hspan : Ideal.span (Set.range gens) = J) (k : ℕ) :
    J ^ k = Ideal.span (Set.range fun σ : Fin k → Fin (M_gen + 1) => ∏ r : Fin k, gens (σ r)) := by
  apply le_antisymm
  · induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.elim0, by simp⟩) isUnit_one
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro a ha b hb
      rw [← hspan] at hb
      have hmul_step : ∀ x ∈ Ideal.span (Set.range fun σ : Fin k → Fin (M_gen + 1) => ∏ r : Fin k, gens (σ r)),
          x * b ∈ Ideal.span (Set.range fun σ : Fin (k + 1) → Fin (M_gen + 1) => ∏ r : Fin (k + 1), gens (σ r)) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨σ, rfl⟩
          induction hb using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨j, rfl⟩
            let σ' : Fin (k + 1) → Fin (M_gen + 1) := Fin.snoc σ j
            have hprod : (∏ r : Fin (k + 1), gens (σ' r)) = (∏ r : Fin k, gens (σ r)) * gens j := by
              rw [Fin.prod_univ_castSucc]; simp [σ']
            rw [← hprod]; exact Ideal.subset_span ⟨σ', rfl⟩
          | zero => rw [mul_zero]; exact Ideal.zero_mem _
          | add y₁ y₂ _ _ ih1 ih2 => rw [mul_add]; exact Ideal.add_mem _ ih1 ih2
          | smul c y _ ihy =>
            change (∏ r : Fin k, gens (σ r)) * (c * y) ∈ _
            rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ ihy
        | zero => rw [zero_mul]; exact Ideal.zero_mem _
        | add x₁ x₂ _ _ ih1 ih2 => rw [add_mul]; exact Ideal.add_mem _ ih1 ih2
        | smul c x _ ihx =>
          change (c * x) * b ∈ _
          rw [mul_assoc]; exact Ideal.mul_mem_left _ _ ihx
      exact hmul_step a (ih ha)
  · rw [Ideal.span_le]
    rintro _ ⟨σ, rfl⟩
    simpa using prod_gens_mem_pow gens hspan σ Finset.univ

set_option maxHeartbeats 600000 in
/-- **Unconditional Quadratic `y`-Conductor Lemma (`rEA_y_mul_mem_of_monic_eq_zero`):**
For ANY `A B : ℂ` (no discriminant condition needed!) and `a, b ∈ R_EA A B m` with `b ≠ 0`,
if `a / b ∈ FractionRing (R_EA A B m)` satisfies a monic polynomial equation over `R_EA A B m`,
then there exists `r ∈ R_EA A B m` such that `yGen * a = r * b`. -/
theorem rEA_y_mul_mem_of_monic_eq_zero (A B : ℂ) (m : ℕ)
    (a b : R_EA A B m) (hb : b ≠ 0)
    (d : ℕ) (c : Fin d → R_EA A B m)
    (hrel : a ^ d + ∑ k : Fin d, c k * a ^ k.val * b ^ (d - k.val) = 0) :
    ∃ r : R_EA A B m, MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a = r * b := by
  let U := MvPolynomial (Fin m) (Polynomial ℂ)
  let R := R_EA A B m
  let K := FractionRing R
  let KU := FractionRing U
  let ι : U →+* R := inclU A B m
  let _ : Algebra U R := ι.toAlgebra
  have hι_inj : Function.Injective ι := inclU_injective A B m
  -- Every element of `R` is integral over `U` (quadratic over `U`)
  have hR_int : Algebra.IsIntegral U R := by
    refine ⟨fun x => ?_⟩
    let p_u : U := rEAEvenPart A B m x
    let q_u : U := rEAOddPart A B m x
    let poly : Polynomial U :=
      Polynomial.X ^ 2 - Polynomial.C (2 * p_u) * Polynomial.X +
        Polynomial.C (p_u ^ 2 - q_u ^ 2 * MvPolynomial.C (weierstrassCubic A B))
    refine ⟨poly, ?_, ?_⟩
    · have hmon : poly.Monic := by
        have hdeg : (Polynomial.C (2 * p_u) * Polynomial.X -
            Polynomial.C (p_u ^ 2 - q_u ^ 2 * MvPolynomial.C (weierstrassCubic A B))).degree <
            (Polynomial.X ^ 2 : Polynomial U).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
            (max_lt
              (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num))
              (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
        have hrew : poly = Polynomial.X ^ 2 - (Polynomial.C (2 * p_u) * Polynomial.X -
            Polynomial.C (p_u ^ 2 - q_u ^ 2 * MvPolynomial.C (weierstrassCubic A B))) := by
          dsimp only [poly]; ring
        rw [hrew]
        exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
      exact hmon
    · dsimp only [poly]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change x ^ 2 - ι (2 * p_u) * x + ι (p_u ^ 2 - q_u ^ 2 * MvPolynomial.C (weierstrassCubic A B)) = 0
      conv_lhs => rw [rEA_decomp A B m x]
      simp only [map_mul, map_sub, map_pow, map_ofNat]
      have hysq := rEA_yGen_sq A B m
      change (ι p_u + MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι q_u) ^ 2 -
        2 * ι p_u * (ι p_u + MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι q_u) +
        (ι p_u ^ 2 - ι q_u ^ 2 * ι (MvPolynomial.C (weierstrassCubic A B))) = 0
      rw [← hysq]; ring
  -- Define `z = a / b ∈ K` and show `z` is integral over `R`, hence over `U`
  let z : K := algebraMap R K a / algebraMap R K b
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb
  have hz_int_R : IsIntegral R z := by
    let P_z : Polynomial R := Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val
    refine ⟨P_z, ?_, ?_⟩
    · dsimp only [P_z]
      have hdeg : (∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ k.val).degree <
          (Polynomial.X ^ d : Polynomial R).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k _ => ?_)
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k.val (c k)) (WithBot.coe_lt_coe.mpr k.isLt)
      exact (Polynomial.monic_X_pow d).add_of_left hdeg
    · dsimp only [P_z]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      apply mul_right_cancel₀ (pow_ne_zero d hbK)
      rw [zero_mul, add_mul, Finset.sum_mul]
      have h1 : z ^ d * algebraMap R K b ^ d = algebraMap R K (a ^ d) := by
        dsimp only [z]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hbK), map_pow]
      have h2 : ∀ k : Fin d,
          algebraMap R K (c k) * z ^ k.val * algebraMap R K b ^ d =
            algebraMap R K (c k * a ^ k.val * b ^ (d - k.val)) := by
        intro k
        dsimp only [z]
        have hexp : algebraMap R K b ^ d = algebraMap R K b ^ k.val * algebraMap R K b ^ (d - k.val) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt)]
        rw [div_pow, hexp, map_mul, map_mul, map_pow, map_pow]
        have hcan : (algebraMap R K a ^ k.val / algebraMap R K b ^ k.val) * algebraMap R K b ^ k.val =
            algebraMap R K a ^ k.val := div_mul_cancel₀ _ (pow_ne_zero k.val hbK)
        calc algebraMap R K (c k) * (algebraMap R K a ^ k.val / algebraMap R K b ^ k.val) *
              (algebraMap R K b ^ k.val * algebraMap R K b ^ (d - k.val))
            = algebraMap R K (c k) *
              ((algebraMap R K a ^ k.val / algebraMap R K b ^ k.val) * algebraMap R K b ^ k.val) *
              algebraMap R K b ^ (d - k.val) := by ring
          _ = algebraMap R K (c k) * algebraMap R K a ^ k.val * algebraMap R K b ^ (d - k.val) := by
              rw [hcan]
      rw [h1, Finset.sum_congr rfl (fun k _ => h2 k), ← map_sum, ← map_add, hrel, map_zero]
  -- `Algebra U K` and `IsScalarTower U R K` are inferred automatically from `FractionRing R`
  have hz_int_U : IsIntegral U z := isIntegral_trans (R := U) (A := R) (B := K) z hz_int_R
  -- Lift `rEAConj A B m` to `K = FractionRing R`
  let σR : R →+* R := rEAConj A B m
  have hσR_inj : Function.Injective σR := fun x y hxy => by
    have h1 := congrArg σR hxy
    dsimp only [σR] at h1
    rw [rEAConj_invol, rEAConj_invol] at h1
    exact h1
  let σK : K →+* K := IsFractionRing.lift (g := (algebraMap R K).comp σR)
    ((IsFractionRing.injective R K).comp hσR_inj)
  have hσK_alg : ∀ x : R, σK (algebraMap R K x) = algebraMap R K (σR x) := fun x =>
    IsFractionRing.lift_algebraMap _ x
  have hσK_U : ∀ u : U, σK (algebraMap U K u) = algebraMap U K u := fun u => by
    change σK (algebraMap R K (ι u)) = algebraMap R K (ι u)
    rw [hσK_alg, rEAConj_inclU]
  have hσz_int_U : IsIntegral U (σK z) := by
    rcases hz_int_U with ⟨P_u, hPu_monic, hPu_eval⟩
    refine ⟨P_u, hPu_monic, ?_⟩
    have h1 := congrArg σK hPu_eval
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp : σK.comp (algebraMap U K) = algebraMap U K := RingHom.ext hσK_U
    rwa [hcomp] at h1
  -- Show `z + σK z` and `yGen * (z - σK z)` are integral over `U`
  let yK : K := algebraMap R K (MvPolynomial.C (WeierstrassCoordRing.yGen A B))
  have hy_int_U : IsIntegral U yK :=
    (hR_int.isIntegral (MvPolynomial.C (WeierstrassCoordRing.yGen A B))).map (IsScalarTower.toAlgHom U R K)
  have htr_int : IsIntegral U (z + σK z) := hz_int_U.add hσz_int_U
  have hdiff_int : IsIntegral U (yK * (z - σK z)) := hy_int_U.mul (hz_int_U.sub hσz_int_U)
  -- Express `z + σK z` and `yK * (z - σK z)` as fractions in `KU = FractionRing U`
  let N_b : R := b * σR b
  have hNb_conj : σR N_b = N_b := by
    dsimp only [N_b, σR]; rw [map_mul, rEAConj_invol, mul_comm]
  let b_u : U := rEAEvenPart A B m N_b
  have hNb_eq : N_b = ι b_u := rEA_eq_inclU_of_conj_eq A B m N_b hNb_conj
  have hbu_ne : b_u ≠ 0 := by
    intro h0
    have hNb0 : N_b = 0 := by rw [hNb_eq, h0, map_zero]
    exact mul_ne_zero hb (fun h => hb (hσR_inj (h.trans (map_zero σR).symm))) hNb0
  let num1 : R := a * σR b + σR a * b
  have hnum1_conj : σR num1 = num1 := by
    dsimp only [num1, σR]; rw [map_add, map_mul, map_mul, rEAConj_invol, rEAConj_invol]; ring
  let n1_u : U := rEAEvenPart A B m num1
  have hnum1_eq : num1 = ι n1_u := rEA_eq_inclU_of_conj_eq A B m num1 hnum1_conj
  let num2 : R := MvPolynomial.C (WeierstrassCoordRing.yGen A B) * (a * σR b - σR a * b)
  have hnum2_conj : σR num2 = num2 := by
    dsimp only [num2, σR]
    rw [map_mul, rEAConj_yGen, map_sub, map_mul, map_mul, rEAConj_invol, rEAConj_invol]
    ring
  let n2_u : U := rEAEvenPart A B m num2
  have hnum2_eq : num2 = ι n2_u := rEA_eq_inclU_of_conj_eq A B m num2 hnum2_conj
  -- Embed `KU = FractionRing U` into `K`
  let jKU : KU →+* K := IsFractionRing.lift (g := algebraMap U K)
    ((IsFractionRing.injective R K).comp hι_inj)
  have hjKU_inj : Function.Injective jKU := RingHom.injective jKU
  have hjKU_alg : ∀ u : U, jKU (algebraMap U KU u) = algebraMap U K u := fun u =>
    IsFractionRing.lift_algebraMap _ u
  have hjKU_div : ∀ u₁ u₂ : U,
      jKU (algebraMap U KU u₁ / algebraMap U KU u₂) =
        algebraMap U K u₁ / algebraMap U K u₂ := fun u₁ u₂ => by
    rw [map_div₀, hjKU_alg, hjKU_alg]
  have hσbK_ne : algebraMap R K (σR b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      (fun h => hb (hσR_inj (h.trans (map_zero σR).symm)))
  have htr_eq : z + σK z = jKU (algebraMap U KU n1_u / algebraMap U KU b_u) := by
    rw [hjKU_div]
    change algebraMap R K a / algebraMap R K b + σK (algebraMap R K a / algebraMap R K b) =
      algebraMap R K (ι n1_u) / algebraMap R K (ι b_u)
    rw [map_div₀, hσK_alg, hσK_alg, ← hnum1_eq, ← hNb_eq]
    dsimp only [num1, N_b]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hbK hσbK_ne]; ring
  have hdiff_eq : yK * (z - σK z) = jKU (algebraMap U KU n2_u / algebraMap U KU b_u) := by
    rw [hjKU_div]
    change yK * (algebraMap R K a / algebraMap R K b - σK (algebraMap R K a / algebraMap R K b)) =
      algebraMap R K (ι n2_u) / algebraMap R K (ι b_u)
    rw [map_div₀, hσK_alg, hσK_alg, ← hnum2_eq, ← hNb_eq]
    dsimp only [num2, N_b, yK]
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hbK hσbK_ne, mul_div_assoc']; ring
  -- Pull back integrality along injective `jKU : KU →+* K`
  have hint_pull : ∀ w : KU, IsIntegral U (jKU w) → IsIntegral U w := by
    intro w ⟨P_u, hPu_monic, hPu_eval⟩
    refine ⟨P_u, hPu_monic, ?_⟩
    apply hjKU_inj
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : jKU.comp (algebraMap U KU) = algebraMap U K := RingHom.ext hjKU_alg
    rwa [hcomp]
  have hdvd1 : b_u ∣ n1_u := ufd_dvd_of_isIntegral_div hbu_ne (hint_pull _ (htr_eq ▸ htr_int))
  have hdvd2 : b_u ∣ n2_u := ufd_dvd_of_isIntegral_div hbu_ne (hint_pull _ (hdiff_eq ▸ hdiff_int))
  rcases hdvd1 with ⟨u1, hu1⟩
  rcases hdvd2 with ⟨u2, hu2⟩
  -- Assemble `2 * yGen * a = (yGen * ι u1 + ι u2) * b`, then divide by `2 ∈ ℂˣ`
  let half : R := MvPolynomial.C (WeierstrassCoordRing.ofBase A B ((2 : ℂ)⁻¹))
  refine ⟨half * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι u1 + ι u2), ?_⟩
  have h2_half : (2 : R) * half = 1 := by
    have h2 : (2 : R) = MvPolynomial.C (WeierstrassCoordRing.ofBase A B 2) := by
      rw [map_ofNat, map_ofNat]
    rw [h2]
    dsimp only [half]
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, map_one]
  have h2_eq : (2 : R) * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a) =
      (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι u1 + ι u2) * b := by
    apply mul_right_cancel₀ (fun h => hb (hσR_inj (h.trans (map_zero σR).symm)))
    have hL : (2 : R) * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a) * σR b =
        MvPolynomial.C (WeierstrassCoordRing.yGen A B) * num1 + num2 := by
      dsimp only [num1, num2]; ring
    have hR : (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι u1 + ι u2) * b * σR b =
        MvPolynomial.C (WeierstrassCoordRing.yGen A B) * num1 + num2 := by
      rw [hnum1_eq, hnum2_eq, hu1, hu2, map_mul, map_mul, mul_assoc, show b * σR b = N_b from rfl, hNb_eq]
      ring
    exact hL.trans hR.symm
  calc MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a
      = ((2 : R) * half) * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a) := by rw [h2_half, one_mul]
    _ = half * ((2 : R) * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * a)) := by ring
    _ = half * ((MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι u1 + ι u2) * b) := by rw [h2_eq]
    _ = half * (MvPolynomial.C (WeierstrassCoordRing.yGen A B) * ι u1 + ι u2) * b := by ring

set_option maxHeartbeats 600000 in
/-- **Subvariety `y`-Conductor Descent (`exists_X_pow_mul_mem_of_compat_pow`):**
In the quotient domain `R_bar := PolyRing ℂ M.N ⧸ baseModelIdeal M`, given compatible homogeneous
numerators `A j ∈ J_bar ^ (a + n)` of degree `a * (k_seg + k₀) + n` satisfying
`(gens_bar j₁) ^ a * A j₂ = (gens_bar j₂) ^ a * A j₁`, for EVERY coordinate `i : Fin (M.N + 1)`
there exist `M_i : ℕ` and `m_i : R_bar` such that
`m_i * (gens_bar j) ^ a = (mk (X i)) ^ M_i * A j` for all `j : Fin (M_gen + 1)`. -/
theorem exists_X_pow_mul_mem_of_compat_pow
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀ k_seg a n : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M)
    (A : Fin (M_gen + 1) → PolyRing ℂ M.N ⧸ baseModelIdeal M)
    (hA_mem : ∀ j, A j ∈ Ideal.map (Ideal.Quotient.mk (baseModelIdeal M))
      (Ideal.span (Set.range gens)) ^ (a + n))
    (hA_hom : ∀ j, ∃ F : PolyRing ℂ M.N, F.IsHomogeneous (a * (k_seg + k₀) + n) ∧
      Ideal.Quotient.mk (baseModelIdeal M) F = A j)
    (hcompat : ∀ j₁ j₂ : Fin (M_gen + 1),
      (Ideal.Quotient.mk (baseModelIdeal M) (gens j₁)) ^ a * A j₂ =
        (Ideal.Quotient.mk (baseModelIdeal M) (gens j₂)) ^ a * A j₁)
    (i : Fin (M.N + 1)) :
    ∃ (M_i : ℕ) (m_i : PolyRing ℂ M.N ⧸ baseModelIdeal M),
      ∀ j : Fin (M_gen + 1),
        m_i * (Ideal.Quotient.mk (baseModelIdeal M) (gens j)) ^ a =
          (Ideal.Quotient.mk (baseModelIdeal M) (MvPolynomial.X i)) ^ M_i * A j := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  have : IsNoetherianRing (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isNoetherianRing _
  let R_bar := PolyRing ℂ M.N ⧸ baseModelIdeal M
  let mkB := Ideal.Quotient.mk (baseModelIdeal M)
  let gens_bar : Fin (M_gen + 1) → R_bar := fun j => mkB (gens j)
  let J_tr := Ideal.span (Set.range gens)
  let J_bar : Ideal R_bar := Ideal.map mkB J_tr
  have hspan_bar : Ideal.span (Set.range gens_bar) = J_bar := by
    dsimp only [J_bar, J_tr, gens_bar]
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rcases hgen_not with ⟨j₀, hj₀_not⟩
  have hj₀_ne : gens_bar j₀ ≠ 0 := fun h0 => hj₀_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  let K_bar := FractionRing R_bar
  let q : K_bar := algebraMap R_bar K_bar (A j₀) / algebraMap R_bar K_bar (gens_bar j₀ ^ a)
  have hgj0K : algebraMap R_bar K_bar (gens_bar j₀ ^ a) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R_bar K_bar)).mpr (pow_ne_zero a hj₀_ne)
  have hq_mul : ∀ j : Fin (M_gen + 1), q * algebraMap R_bar K_bar (gens_bar j ^ a) =
      algebraMap R_bar K_bar (A j) := by
    intro j
    dsimp only [q]
    rw [div_mul_eq_mul_div, div_eq_iff hgj0K, ← map_mul, ← map_mul]
    congr 1
    rw [mul_comm (A j₀), hcompat j j₀, mul_comm]
  -- Step 1: `q` is integral over `R_bar` via determinant trick on `J_bar ^ ((M_gen + 1) * a)`
  let E_a : ℕ := (M_gen + 1) * a
  let M_sub : Submodule R_bar K_bar := Submodule.map (Algebra.linearMap R_bar K_bar) (J_bar ^ E_a)
  have hM_fg : M_sub.FG := (IsNoetherian.noetherian (J_bar ^ E_a)).map _
  have hM_ne : M_sub ≠ ⊥ := by
    intro hbot
    have hmem : algebraMap R_bar K_bar (gens_bar j₀ ^ E_a) ∈ M_sub :=
      Submodule.mem_map.mpr ⟨gens_bar j₀ ^ E_a,
        Ideal.pow_mem_pow (by rw [← hspan_bar]; exact Ideal.subset_span ⟨j₀, rfl⟩) E_a, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact pow_ne_zero E_a hj₀_ne ((map_eq_zero_iff _ (IsFractionRing.injective R_bar K_bar)).mp hmem)
  have hq_pres : ∀ x ∈ M_sub, q * x ∈ M_sub := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    clear hx
    rw [ideal_pow_eq_span_prods gens_bar hspan_bar E_a] at hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨σ, rfl⟩
      have hpig : ∃ j : Fin (M_gen + 1), a ≤ (Finset.univ.filter fun r : Fin E_a => σ r = j).card := by
        by_contra hall; push Not at hall
        have hsum : ∑ j : Fin (M_gen + 1), (Finset.univ.filter fun r : Fin E_a => σ r = j).card = E_a := by
          rw [← Finset.card_biUnion (by
            intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2))]
          have huniv : Finset.univ.biUnion (fun j : Fin (M_gen + 1) => Finset.univ.filter fun r : Fin E_a => σ r = j) =
              Finset.univ := by ext r; simp
          rw [huniv, Finset.card_fin]
        have hlt : ∑ j : Fin (M_gen + 1), (Finset.univ.filter fun r : Fin E_a => σ r = j).card <
            ∑ _j : Fin (M_gen + 1), a :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hall j
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt
        omega
      rcases hpig with ⟨j, hj⟩
      rcases Finset.exists_subset_card_eq hj with ⟨S, hS_sub, hS_card⟩
      have hsplit : (∏ r : Fin E_a, gens_bar (σ r)) =
          (gens_bar j) ^ a * (∏ r ∈ Finset.univ \ S, gens_bar (σ r)) := by
        rw [← Finset.prod_mul_prod_compl S]
        congr 1
        have hconst : ∀ r ∈ S, gens_bar (σ r) = gens_bar j := fun r hr => by
          rw [(Finset.mem_filter.mp (hS_sub hr)).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hS_card]
      have hrem : (∏ r ∈ Finset.univ \ S, gens_bar (σ r)) ∈ J_bar ^ (E_a - a) := by
        have hcard_rem : (Finset.univ \ S).card = E_a - a := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hS_card]
        rw [← hcard_rem]
        exact prod_gens_mem_pow gens_bar hspan_bar σ (Finset.univ \ S)
      have hmem_prod : A j * (∏ r ∈ Finset.univ \ S, gens_bar (σ r)) ∈ J_bar ^ E_a := by
        have h1 : A j * (∏ r ∈ Finset.univ \ S, gens_bar (σ r)) ∈ J_bar ^ (a + n + (E_a - a)) := by
          have hmul := Ideal.mul_mem_mul (hA_mem j) hrem
          rwa [← pow_add J_bar (a + n) (E_a - a)] at hmul
        have hle : E_a ≤ a + n + (E_a - a) := by
          have : a ≤ E_a := Nat.le_mul_of_pos_left a (Nat.succ_pos M_gen); omega
        exact Ideal.pow_le_pow_right hle h1
      refine Submodule.mem_map.mpr ⟨A j * (∏ r ∈ Finset.univ \ S, gens_bar (σ r)), hmem_prod, ?_⟩
      change algebraMap R_bar K_bar (A j * ∏ r ∈ Finset.univ \ S, gens_bar (σ r)) =
        q * algebraMap R_bar K_bar (∏ r : Fin E_a, gens_bar (σ r))
      rw [hsplit, map_mul, map_mul, ← mul_assoc, hq_mul j]
    | zero => rw [Algebra.linearMap_apply, map_zero, mul_zero]; exact M_sub.zero_mem
    | add x y _ _ ihx ihy =>
      rw [Algebra.linearMap_apply, map_add, mul_add]
      exact M_sub.add_mem ihx ihy
    | smul r x _ ihx =>
      rw [smul_eq_mul, Algebra.linearMap_apply, map_mul, mul_left_comm, ← Algebra.smul_def]
      exact M_sub.smul_mem r ihx
  have hq_int : IsIntegral R_bar q :=
    isIntegral_of_smul_mem_submodule M_sub hM_ne hM_fg q hq_pres
  -- Step 2: Push monic relation to `R_EA A_c B_c m` via `phiBar : R_bar →+* R_EA A_c B_c m`
  let phiBar : R_bar →+* R_EA A_c B_c m :=
    Ideal.Quotient.lift (baseModelIdeal M) M.phi.toRingHom fun f hf => by
      change M.phi f = 0
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
      exact Finset.sum_eq_zero fun d _ => Ideal.mem_bot.mp (hf d)
  rcases hq_int with ⟨P_q, hPq_monic, hPq_eval⟩
  let d_q := P_q.natDegree
  have hclear_bar : A j₀ ^ d_q + ∑ k : Fin d_q, P_q.coeff k.val * A j₀ ^ k.val * (gens_bar j₀ ^ a) ^ (d_q - k.val) = 0 := by
    apply IsFractionRing.injective R_bar K_bar
    rw [map_zero]
    have hmul : P_q.eval₂ (algebraMap R_bar K_bar) q * (algebraMap R_bar K_bar (gens_bar j₀ ^ a)) ^ d_q = 0 := by
      rw [hPq_eval, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hPq_monic.coeff_natDegree, map_one, one_mul,
        add_comm (∑ x ∈ Finset.range d_q, (algebraMap R_bar K_bar) (P_q.coeff x) * q ^ x),
        add_mul, Finset.sum_mul] at hmul
    rw [map_add, map_pow, map_sum, ← hmul]
    congr 1
    · dsimp only [q]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d_q hgj0K)]
    · rw [Fin.sum_univ_eq_sum_range (fun k => algebraMap R_bar K_bar
        (P_q.coeff k * A j₀ ^ k * (gens_bar j₀ ^ a) ^ (d_q - k))) d_q]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < d_q := Finset.mem_range.mp hk
      dsimp only [q]
      have hexp : (algebraMap R_bar K_bar (gens_bar j₀ ^ a)) ^ d_q =
          (algebraMap R_bar K_bar (gens_bar j₀ ^ a)) ^ k *
            (algebraMap R_bar K_bar (gens_bar j₀ ^ a)) ^ (d_q - k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk_lt)]
      rw [div_pow, hexp, map_mul, map_mul, map_pow, map_pow]
      have hcancel : (algebraMap R_bar K_bar (A j₀) ^ k / algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k) *
          algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k = algebraMap R_bar K_bar (A j₀) ^ k :=
        div_mul_cancel₀ _ (pow_ne_zero k hgj0K)
      calc algebraMap R_bar K_bar (P_q.coeff k) * algebraMap R_bar K_bar (A j₀) ^ k *
            algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ (d_q - k)
          = algebraMap R_bar K_bar (P_q.coeff k) *
            ((algebraMap R_bar K_bar (A j₀) ^ k / algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k) *
              algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k) *
            algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ (d_q - k) := by rw [hcancel]
        _ = algebraMap R_bar K_bar (P_q.coeff k) *
            (algebraMap R_bar K_bar (A j₀) ^ k / algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k) *
            (algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ k *
              algebraMap R_bar K_bar (gens_bar j₀ ^ a) ^ (d_q - k)) := by ring
  have hphi_gj0_ne : phiBar (gens_bar j₀ ^ a) ≠ 0 := by
    rw [map_pow]
    apply pow_ne_zero a
    intro h0
    apply hj₀_not
    rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥ (hgens j₀)]
    exact Ideal.mem_bot.mpr h0
  have hclear_EA : phiBar (A j₀) ^ d_q +
      ∑ k : Fin d_q, phiBar (P_q.coeff k.val) * phiBar (A j₀) ^ k.val *
        phiBar (gens_bar j₀ ^ a) ^ (d_q - k.val) = 0 := by
    have h1 := congrArg phiBar hclear_bar
    simpa [map_add, map_pow, map_sum, map_mul, map_zero] using h1
  -- Step 3: Apply `rEA_y_mul_mem_of_monic_eq_zero`
  rcases rEA_y_mul_mem_of_monic_eq_zero A_c B_c m (phiBar (A j₀)) (phiBar (gens_bar j₀ ^ a))
      hphi_gj0_ne d_q (fun k => phiBar (P_q.coeff k.val)) hclear_EA with ⟨r_EA, hr_EA⟩
  -- Step 4: Homogenize `yGen` and `r_EA` to get `X 0 ^ e₁ * Y_hom ∈ I_q`
  rcases hphi (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) with ⟨Y_raw, hY_raw⟩
  rcases exists_homogeneous_phi_eq M Y_raw Y_raw.totalDegree le_rfl with ⟨Y_hom, hY_hom, hY_phi⟩
  rw [hY_raw] at hY_phi
  rcases hphi r_EA with ⟨R_raw, hR_raw⟩
  rcases exists_homogeneous_phi_eq M R_raw R_raw.totalDegree le_rfl with ⟨R_hom, hR_hom, hR_phi⟩
  rw [hR_raw] at hR_phi
  rcases hA_hom j₀ with ⟨A₀_poly, hA₀_hom, hA₀_mk⟩
  have hA₀_phi : M.phi A₀_poly = phiBar (A j₀) := by rw [← hA₀_mk]; rfl
  let d_L : ℕ := Y_raw.totalDegree + (a * (k_seg + k₀) + n)
  let d_R : ℕ := R_raw.totalDegree + a * k₀
  let D_eq : ℕ := max d_L d_R
  let lhs_p : PolyRing ℂ M.N := (MvPolynomial.X 0) ^ (D_eq - d_L) * (Y_hom * A₀_poly)
  let rhs_p : PolyRing ℂ M.N := (MvPolynomial.X 0) ^ (D_eq - d_R) * (R_hom * gens j₀ ^ a)
  have hlhs_hom : lhs_p.IsHomogeneous D_eq := by
    have hX : ((MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ^ (D_eq - d_L)).IsHomogeneous (D_eq - d_L) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (D_eq - d_L)
    have h := hX.mul (hY_hom.mul hA₀_hom)
    rwa [Nat.sub_add_cancel (le_max_left d_L d_R)] at h
  have hrhs_hom : rhs_p.IsHomogeneous D_eq := by
    have hX : ((MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ^ (D_eq - d_R)).IsHomogeneous (D_eq - d_R) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow (D_eq - d_R)
    have hga : (gens j₀ ^ a).IsHomogeneous (a * k₀) := by
      simpa [Nat.mul_comm] using (hgens j₀).pow a
    have h := hX.mul (hR_hom.mul hga)
    rwa [Nat.sub_add_cancel (le_max_right d_L d_R)] at h
  have hdiff_base : lhs_p - rhs_p ∈ baseModelIdeal M := by
    rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥ (hlhs_hom.sub hrhs_hom),
        Ideal.mem_bot, map_sub, sub_eq_zero]
    simp only [lhs_p, rhs_p, map_mul, map_pow, M.phi_X_zero, one_pow, one_mul, hY_phi, hR_phi, hA₀_phi]
    have hphi_g : phiBar (gens_bar j₀ ^ a) = M.phi (gens j₀) ^ a := by rw [map_pow]; rfl
    rwa [← hphi_g]
  let I_q : Ideal R_bar :=
    { carrier := { r : R_bar | ∃ s : R_bar, algebraMap R_bar K_bar r * q = algebraMap R_bar K_bar s }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {x y} ⟨sx, hx⟩ ⟨sy, hy⟩ => ⟨sx + sy, by rw [map_add, add_mul, hx, hy, map_add]⟩
      smul_mem' := fun c {x} ⟨sx, hx⟩ => ⟨c * sx, by
        change algebraMap R_bar K_bar (c * x) * q = _
        rw [map_mul, mul_assoc, hx, ← map_mul]⟩ }
  have hJbar_pow_le_Iq : J_bar ^ E_a ≤ I_q := by
    intro u hu
    have hmem : q * algebraMap R_bar K_bar u ∈ M_sub :=
      hq_pres _ (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    rcases Submodule.mem_map.mp hmem with ⟨s, _, hs⟩
    exact ⟨s, by rw [mul_comm]; exact hs.symm⟩
  have hY_mem_Iq : mkB ((MvPolynomial.X 0) ^ (D_eq - d_L) * Y_hom) ∈ I_q := by
    refine ⟨mkB ((MvPolynomial.X 0) ^ (D_eq - d_R) * R_hom), ?_⟩
    dsimp only [q]
    rw [mul_div_assoc', div_eq_iff hgj0K, ← map_mul, ← map_mul]
    congr 1
    have hmk_eq : mkB lhs_p = mkB rhs_p := Ideal.Quotient.eq.mpr hdiff_base
    have hA₀_mk' : mkB A₀_poly = A j₀ := hA₀_mk
    simp only [lhs_p, rhs_p, map_mul, map_pow, hA₀_mk'] at hmk_eq
    simpa [gens_bar, mul_assoc] using hmk_eq
  -- Step 5: Show `mkB (X 0) ^ M₀ ∈ I_q` using `(P lam).y₀ ≠ 0`
  have hX0_pow_Iq : ∃ M₀ : ℕ, (mkB (MvPolynomial.X 0)) ^ M₀ ∈ I_q := by
    let D : Λ → ℕ := fun lam => 2 * d₀ lam + (∑ l : Fin m, d_aff lam l) + 1
    have hcop_lam : ∀ lam : Λ, ∃ u_lam : R_EA A_c B_c m,
        1 - u_lam * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) ∈
          centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) := by
      intro lam
      let c : ℂ := ((P lam).y₀)⁻¹
      let z : R_EA A_c B_c m := 1 - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) *
        MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)
      have hz_max : z ∈ maxIdeal (P lam) := by
        rw [mem_maxIdeal_iff]
        simp [z, c, hy₀ lam]
      have hz_pow : z ^ D lam ∈ centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) :=
        maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) (hg lam)
          (Ideal.pow_mem_pow hz_max (D lam))
      have hdvd : ∃ q_z : R_EA A_c B_c m, 1 - z ^ D lam = (1 - z) * q_z := by
        refine ⟨∑ k ∈ Finset.range (D lam), z ^ k, ?_⟩
        rw [mul_comm, geom_sum_mul_neg]
      rcases hdvd with ⟨q_z, hq_z⟩
      refine ⟨MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) * q_z, ?_⟩
      have h1z : 1 - z = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) *
          MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) := by dsimp only [z]; ring
      have heq : 1 - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) * q_z *
          MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) = z ^ D lam := by
        calc 1 - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) * q_z *
              MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)
            = 1 - (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) *
                MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) * q_z := by ring
          _ = 1 - (1 - z) * q_z := by rw [← h1z]
          _ = 1 - (1 - z ^ D lam) := by rw [← hq_z]
          _ = z ^ D lam := by ring
      rwa [heq]
    choose u_lam hu_lam using hcop_lam
    have hprod_mem : ∏ lam : Λ, (1 - u_lam lam * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) ∈
        ⨅ lam : Λ, centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ 1 := by
      rw [Ideal.mem_iInf]
      intro lam
      rw [pow_one]
      rcases Finset.dvd_prod_of_mem
        (fun lam' => 1 - u_lam lam' * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))
        (Finset.mem_univ lam) with ⟨Q, hQ⟩
      rw [hQ]
      exact Ideal.mul_mem_right Q _ (hu_lam lam)
    have hprod_div : ∃ u_all : R_EA A_c B_c m,
        1 - u_all * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) =
          ∏ lam : Λ, (1 - u_lam lam * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) := by
      have hgen : ∀ s : Finset Λ, ∃ u_s : R_EA A_c B_c m,
          1 - u_s * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) =
            ∏ lam ∈ s, (1 - u_lam lam * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert a s ha ih =>
          rcases ih with ⟨u_s, hu_s⟩
          rw [Finset.prod_insert ha, ← hu_s]
          refine ⟨u_lam a + u_s - u_lam a * u_s * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c), ?_⟩
          ring
      exact hgen Finset.univ
    rcases hprod_div with ⟨u_all, hu_all⟩
    rcases hphi u_all with ⟨U_raw, hU_raw⟩
    rcases exists_homogeneous_phi_eq M U_raw U_raw.totalDegree le_rfl with ⟨U_hom, hU_hom, hU_phi⟩
    rw [hU_raw] at hU_phi
    let D_u : ℕ := U_raw.totalDegree + Y_raw.totalDegree
    let H_y : PolyRing ℂ M.N := (MvPolynomial.X 0) ^ D_u - U_hom * Y_hom
    have hHy_hom : H_y.IsHomogeneous D_u := by
      have hX : ((MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ^ D_u).IsHomogeneous D_u := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow D_u
      exact hX.sub (hU_hom.mul hY_hom)
    have hHy_J1 : H_y ∈ concreteCentreIdeal M P d₀ d_aff g 1 := by
      rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hHy_hom]
      have hphi_Hy : M.phi H_y = 1 - u_all * MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) := by
        simp [H_y, map_sub, map_pow, map_mul, M.phi_X_zero, hU_phi, hY_phi]
      rw [hphi_Hy, hu_all]
      exact hprod_mem
    let D_tot : ℕ := k₀ + (D_eq - d_L) + D_u
    have hX0_tot : mkB ((MvPolynomial.X 0) ^ D_tot) ∈
        Ideal.span {mkB ((MvPolynomial.X 0) ^ (D_eq - d_L) * Y_hom)} ⊔ J_bar := by
      have hsplit : (MvPolynomial.X (0 : Fin (M.N + 1)) : PolyRing ℂ M.N) ^ D_tot =
          ((MvPolynomial.X 0) ^ (D_eq - d_L) * Y_hom) * ((MvPolynomial.X 0) ^ k₀ * U_hom) +
          (MvPolynomial.X 0) ^ (D_eq - d_L) * ((MvPolynomial.X 0) ^ k₀ * H_y) := by
        dsimp only [H_y, D_tot]; simp only [pow_add]; ring
      rw [hsplit, map_add, map_mul, map_mul]
      refine Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))) ?_
      have hHy_tr : (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₀ * H_y ∈ J_tr := by
        dsimp only [J_tr]; rw [hspan]; exact X_pow_mul_mem_idealTrunc _ k₀ hHy_J1 0
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem mkB hHy_tr)
    refine ⟨D_tot * E_a, ?_⟩
    rw [pow_mul, ← map_pow]
    have hpow := Ideal.pow_mem_pow hX0_tot E_a
    have hle_Iq : Ideal.span {mkB ((MvPolynomial.X 0) ^ (D_eq - d_L) * Y_hom)} ⊔ J_bar ^ E_a ≤ I_q :=
      sup_le ((Ideal.span_singleton_le_iff_mem I_q).mpr hY_mem_Iq) hJbar_pow_le_Iq
    exact hle_Iq (ideal_sup_pow_le _ _ E_a hpow)
  -- Step 6: Deduce `(mkB (X i)) ^ M_i ∈ I_q`
  rcases hX0_pow_Iq with ⟨M₀, hM₀⟩
  let E_1 : ℕ := max 1 E_a
  rcases exists_X_pow_eq_Jtr_pow_add_X0_mul M P d₀ d_aff g hg k₀ E_1 (le_max_left _ _) with
    ⟨E', _, hXi_all⟩
  rcases hXi_all i with ⟨u_i, v_i, hu_i, hXi_eq⟩
  have hXi_mem : mkB ((MvPolynomial.X i) ^ E') ∈ I_q ⊔ Ideal.span {mkB (MvPolynomial.X 0)} := by
    rw [hXi_eq, map_add, map_mul]
    refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    have hu_tr : u_i ∈ J_tr ^ E_1 := by rwa [show J_tr = idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀ from hspan]
    have hu_bar : mkB u_i ∈ J_bar ^ E_a := by
      have h1 : mkB u_i ∈ Ideal.map mkB (J_tr ^ E_1) := Ideal.mem_map_of_mem mkB hu_tr
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_le_pow_right (le_max_right 1 E_a) h1
    exact hJbar_pow_le_Iq hu_bar
  have hXi_Iq : (mkB (MvPolynomial.X i)) ^ (E' * M₀) ∈ I_q := by
    rw [pow_mul, ← map_pow]
    have hpow := Ideal.pow_mem_pow hXi_mem M₀
    have hle : I_q ⊔ Ideal.span {mkB (MvPolynomial.X 0)} ^ M₀ ≤ I_q := by
      refine sup_le le_rfl ?_
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hM₀
    exact hle (ideal_sup_pow_le _ _ M₀ hpow)
  rcases hXi_Iq with ⟨m_i, hm_i⟩
  refine ⟨E' * M₀, m_i, fun j => ?_⟩
  apply IsFractionRing.injective R_bar K_bar
  rw [map_mul, ← hm_i, mul_assoc, hq_mul j, ← map_mul]

end YConductorDescent

/-! ### Section 4: Subvariety Leray Edge Map & `subvariety_leray_edge1_injective` -/

section SubvarietyLerayEdgeMap

variable {A_c B_c : ℂ} {m M_gen : ℕ}
variable {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- The graded coordinate ring `S ⧸ baseModelIdeal M` of the embedded subvariety `X ⊆ ℙ^{M.N}`. -/
def subvarietyBaseModule (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR) :
    GradedSModule ℂ M.N :=
  gradedQuotient (GradedSModule.polyModule ℂ M.N) (baseModelIdeal M)
    (baseModelIdeal_isGradedSubmodule M)

/-- The image `(I + baseModelIdeal M) ⧸ baseModelIdeal M` of a homogeneous ideal `I ⊆ S` inside
the graded coordinate ring `S ⧸ baseModelIdeal M`. -/
def subvarietyIdealSubmodule (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I : Ideal (PolyRing ℂ M.N)) :
    Submodule (PolyRing ℂ M.N) (subvarietyBaseModule M).carrier :=
  Submodule.map (Submodule.mkQ (baseModelIdeal M)) I

lemma mem_subvarietyIdealSubmodule_iff (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I : Ideal (PolyRing ℂ M.N)) (x : PolyRing ℂ M.N ⧸ baseModelIdeal M) :
    x ∈ subvarietyIdealSubmodule M I ↔ ∃ f ∈ I, Ideal.Quotient.mk (baseModelIdeal M) f = x :=
  Iff.rfl

lemma mem_subvarietyIdealSubmodule_iff_mem_idealMap
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I : Ideal (PolyRing ℂ M.N)) (x : PolyRing ℂ M.N ⧸ baseModelIdeal M) :
    x ∈ subvarietyIdealSubmodule M I ↔
      x ∈ Ideal.map (Ideal.Quotient.mk (baseModelIdeal M)) I := by
  rw [mem_subvarietyIdealSubmodule_iff,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]

lemma subvarietyIdealSubmodule_isGraded
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I : Ideal (PolyRing ℂ M.N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) I) :
    IsGradedSubmodule (subvarietyBaseModule M) (subvarietyIdealSubmodule M I) := by
  intro d x hx
  rcases (mem_subvarietyIdealSubmodule_iff M I x).mp hx with ⟨f, hf, rfl⟩
  refine (mem_subvarietyIdealSubmodule_iff M I _).mpr
    ⟨(GradedSModule.polyModule ℂ M.N).proj d f, hI d hf, rfl⟩

/-- The graded ideal module `((baseModelIdeal M + I) / baseModelIdeal M)` over `S`. -/
def subvarietyIdealModule (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (I : Ideal (PolyRing ℂ M.N))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) I) :
    GradedSModule ℂ M.N :=
  gradedSubmodule (subvarietyBaseModule M) (subvarietyIdealSubmodule M I)
    (subvarietyIdealSubmodule_isGraded M I hI)

/-- Strict-transform bivariate slice module at exact twist `(n * (1 - k₀), n)`. -/
abbrev strictBlowupModule (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (k_seg n : ℕ) :
    GradedSModule ℂ (weightedSegreDim M.N M_gen k_seg) :=
  bihomSliceModule (strictTransformIdeal M gens)
    (isBihomogeneousIdeal_strictTransformIdeal M gens hgens)
    k_seg ((n : ℤ) * (1 - (k₀ : ℤ))) (n : ℤ)

/-- Injective evaluation algebra homomorphism from `BihomRing ⧸ strictTransformIdeal M gens`
into `Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M)`. -/
def strictBlowupEval (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) :
    (BihomRing M.N M_gen ⧸ strictTransformIdeal M gens) →ₐ[ℂ]
      Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) :=
  Ideal.Quotient.liftₐ (strictTransformIdeal M gens) (subvarietyReesEval M gens) (fun _ hf => hf)

lemma strictBlowupEval_injective (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) :
    Function.Injective (strictBlowupEval M gens) := by
  intro a b hab
  rcases Ideal.Quotient.mk_surjective a with ⟨A, rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨B, rfl⟩
  apply Ideal.Quotient.eq.mpr
  change subvarietyReesEval M gens (A - B) = 0
  rw [map_sub, sub_eq_zero]
  exact hab

/-- Weighted-Segre evaluation homomorphism into `Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M)`. -/
def subvarietyProjEvalHom (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ) :
    PolyRing ℂ (weightedSegreDim M.N M_gen k_seg) →ₐ[ℂ]
      Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) :=
  (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ (baseModelIdeal M))).comp
    (blowupProjEvalHom gens k_seg)

private lemma mapAlgHom_mk_eq (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (p : Polynomial (PolyRing ℂ M.N)) :
    Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ (baseModelIdeal M)) p =
      p.map (Ideal.Quotient.mk (baseModelIdeal M)) := rfl

private lemma hnn_of_ge_mul' {k₀ k_seg q n a : ℕ} (hk_seg : 1 ≤ k_seg) (h : n * k₀ ≤ a) :
    0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
  have h1 : (n : ℤ) * (k₀ : ℤ) ≤ (a : ℤ) := by exact_mod_cast h
  have h2 : (a : ℤ) ≤ ((a * (q + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_right a (Nat.succ_pos q)
  have h3 : ((a * (q + 1) : ℕ) : ℤ) ≤ ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk_seg)
  have h4 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  linarith

private lemma simplexFactor_mem_pow' {N M_gen k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (J : Ideal (PolyRing ℂ N))
    (hspan : Ideal.span (Set.range gens) = J)
    (τ : Simplex (weightedSegreDim N M_gen k_seg) q) :
    simplexFactor hk_seg gens τ ∈ J ^ (q + 1) := by
  unfold simplexFactor
  have hmem : ∀ l : Fin (q + 1), remFactor hk_seg gens (τ l) ∈ J := fun l => by
    unfold remFactor
    exact Ideal.mul_mem_left _ _ (by rw [← hspan]; exact Ideal.subset_span ⟨_, rfl⟩)
  have hprod : ∀ (s : Finset (Fin (q + 1))),
      ∏ l ∈ s, remFactor hk_seg gens (τ l) ∈ J ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (J ^ s.card)]
      exact Ideal.mul_mem_mul (hmem a) ih
  simpa using hprod Finset.univ

private lemma C_mul_X_pow_mul'' {R : Type*} [CommRing R] (a b : R) (k l : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k) * (Polynomial.C b * Polynomial.X ^ l) =
      Polynomial.C (a * b) * Polynomial.X ^ (k + l) := by
  rw [map_mul, pow_add]; ring

private lemma C_mul_X_pow_pow'' {R : Type*} [CommRing R] (a : R) (k e : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k) ^ e =
      Polynomial.C (a ^ e) * Polynomial.X ^ (k * e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ih, pow_succ, Nat.mul_succ, pow_add, map_mul]
    ring

lemma subvarietyProjEvalHom_X (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ)
    (v : Fin (weightedSegreDim M.N M_gen k_seg + 1)) :
    subvarietyProjEvalHom M gens k_seg (MvPolynomial.X v) =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (zPoly gens v)) * Polynomial.X := by
  rw [subvarietyProjEvalHom, AlgHom.comp_apply, blowupProjEvalHom_X, mapAlgHom_mk_eq,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

lemma subvarietyProjEvalHom_C (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (k_seg : ℕ) (c : ℂ) :
    subvarietyProjEvalHom M gens k_seg (MvPolynomial.C c) =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (MvPolynomial.C c)) := by
  have h1 : blowupProjEvalHom gens k_seg (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    change reesEvalHom gens (weightedSegreHom ℂ M.N M_gen k_seg (MvPolynomial.rename _ (MvPolynomial.C c))) = _
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact reesEvalHom_C gens c
  rw [subvarietyProjEvalHom, AlgHom.comp_apply, h1, mapAlgHom_mk_eq, Polynomial.map_C]

lemma subvarietyProjEvalHom_simplexProd (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q) (σ : Simplex M.N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ) :
    subvarietyProjEvalHom M gens k_seg (simplexProd ℂ τ) =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M)
        (simplexProd ℂ σ * simplexFactor hk_seg gens τ)) * Polynomial.X ^ (q + 1) := by
  rw [subvarietyProjEvalHom, AlgHom.comp_apply,
      blowupProjEvalHom_simplexProd hk_seg gens τ σ hrange, mapAlgHom_mk_eq,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

lemma strictBlowupEval_smul (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) {k_seg n : ℕ}
    (P : PolyRing ℂ (weightedSegreDim M.N M_gen k_seg))
    (u : (strictBlowupModule M gens hgens k_seg n).carrier) :
    strictBlowupEval M gens (P • u).1 =
      subvarietyProjEvalHom M gens k_seg P * strictBlowupEval M gens u.1 := by
  rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
  change strictBlowupEval M gens
    (Ideal.Quotient.mk (strictTransformIdeal M gens) (weightedSegreEmb M.N M_gen k_seg P) * u.1) = _
  rw [← hG, ← map_mul]
  change subvarietyReesEval M gens (weightedSegreEmb M.N M_gen k_seg P * G) =
    subvarietyProjEvalHom M gens k_seg P * subvarietyReesEval M gens G
  rw [map_mul]
  rfl

lemma strictLocMk_eq (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q)
    (u₁ u₂ : (strictBlowupModule M gens hgens k_seg n).carrier) (a₁ a₂ : ℕ)
    (h : ∃ t : ℕ,
      strictBlowupEval M gens (((simplexProd ℂ τ) ^ t) • (((simplexProd ℂ τ) ^ a₂) • u₁)).1 =
      strictBlowupEval M gens (((simplexProd ℂ τ) ^ t) • (((simplexProd ℂ τ) ^ a₁) • u₂)).1) :
    (LocalizedModule.mk u₁ (simplexPow ℂ τ a₁) :
      LocalizedModule (Submonoid.powers (simplexProd ℂ τ))
        (strictBlowupModule M gens hgens k_seg n).carrier) =
    LocalizedModule.mk u₂ (simplexPow ℂ τ a₂) := by
  rcases h with ⟨t, ht⟩
  rw [LocalizedModule.mk_eq]
  refine ⟨simplexPow ℂ τ t, ?_⟩
  apply Subtype.ext
  exact strictBlowupEval_injective M gens ht

/-- Lift a homogeneous polynomial `A ∈ J ^ (a + n)` of degree `a * (k_seg + k₀) + n` to
`strictBlowupModule M gens hgens k_seg n`. -/
def liftToStrictBlowup (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hspan : Ideal.span (Set.range gens) = J)
    (n a : ℕ) (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ))
    (A : PolyRing ℂ M.N) (hA_mem : A ∈ J ^ (a + n))
    (hA_hom : A.IsHomogeneous (a * (k_seg + k₀) + n)) :
    (strictBlowupModule M gens hgens k_seg n).carrier :=
  let u_biv := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn A hA_mem hA_hom
  let hle : reesBlowupIdeal gens ≤ strictTransformIdeal M gens :=
    le_trans le_sup_left (subvarietyTotalIdeal_le_strictTransformIdeal M gens)
  ⟨Ideal.Quotient.factor hle u_biv.1, fun d₁ d₂ hne => by
    rcases Ideal.Quotient.mk_surjective u_biv.1 with ⟨G, hG⟩
    have hne' : bihomQuotProj (reesBlowupIdeal gens)
        (isBihomogeneousIdeal_reesBlowupIdeal gens hgens) d₁ d₂ u_biv.1 ≠ 0 := by
      intro h0
      rw [← hG, bihomQuotProj_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
      rw [← hG] at hne
      change bihomQuotProj (strictTransformIdeal M gens)
        (isBihomogeneousIdeal_strictTransformIdeal M gens hgens) d₁ d₂
        (Ideal.Quotient.mk (strictTransformIdeal M gens) G) ≠ 0 at hne
      rw [bihomQuotProj_mk] at hne
      exact hne ((Ideal.Quotient.eq_zero_iff_mem).mpr (hle h0))
    exact u_biv.2 d₁ d₂ hne'⟩

lemma strictBlowupEval_liftToStrictBlowup
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hspan : Ideal.span (Set.range gens) = J)
    (n a : ℕ) (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ))
    (A : PolyRing ℂ M.N) (hA_mem : A ∈ J ^ (a + n))
    (hA_hom : A.IsHomogeneous (a * (k_seg + k₀) + n)) :
    strictBlowupEval M gens
      (liftToStrictBlowup M gens hgens J hspan n a hnn A hA_mem hA_hom).1 =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) A) * Polynomial.X ^ (a + n) := by
  let u_biv := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn A hA_mem hA_hom
  rcases Ideal.Quotient.mk_surjective u_biv.1 with ⟨G, hG⟩
  have h1 : bivBlowupEval gens u_biv.1 = Polynomial.C A * Polynomial.X ^ (a + n) :=
    bivBlowupEval_liftToBivBlowup gens hgens J hspan n a hnn A hA_mem hA_hom
  rw [← hG] at h1
  have hG_eval : reesEvalHom gens G = Polynomial.C A * Polynomial.X ^ (a + n) := h1
  change strictBlowupEval M gens (Ideal.Quotient.factor _ u_biv.1) = _
  rw [← hG, Ideal.Quotient.factor_mk]
  change Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ (baseModelIdeal M)) (reesEvalHom gens G) = _
  rw [hG_eval, mapAlgHom_mk_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

lemma liftToStrictBlowup_mem_piece
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hspan : Ideal.span (Set.range gens) = J)
    (n a : ℕ) (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ))
    (A : PolyRing ℂ M.N) (hA_mem : A ∈ J ^ (a + n))
    (hA_hom : A.IsHomogeneous (a * (k_seg + k₀) + n)) :
    liftToStrictBlowup M gens hgens J hspan n a hnn A hA_mem hA_hom ∈
      (strictBlowupModule M gens hgens k_seg n).piece (a : ℤ) := by
  let u_biv := liftToBivBlowup (k_seg := k_seg) gens hgens J hspan n a hnn A hA_mem hA_hom
  have hu_biv : u_biv ∈ (bivBlowupModule gens hgens k_seg n).piece (a : ℤ) :=
    liftToBivBlowup_mem_piece gens hgens J hspan n a hnn A hA_mem hA_hom
  have hle : reesBlowupIdeal gens ≤ strictTransformIdeal M gens :=
    le_trans le_sup_left (subvarietyTotalIdeal_le_strictTransformIdeal M gens)
  refine ⟨fun h => ?_, fun h => by
    change Ideal.Quotient.factor hle u_biv.1 = 0
    rw [hu_biv.2 h, map_zero]⟩
  rcases Ideal.Quotient.mk_surjective u_biv.1 with ⟨G, hG⟩
  have hproj := hu_biv.1 h
  rw [← hG, bihomQuotProj_mk] at hproj
  have hdiff : bihomComponent ((n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ)).toNat
      ((n : ℤ) + (a : ℤ)).toNat G - G ∈ reesBlowupIdeal gens := (Ideal.Quotient.eq).mp hproj
  change bihomQuotProj (strictTransformIdeal M gens) _ _ _
    (Ideal.Quotient.factor hle u_biv.1) = Ideal.Quotient.factor hle u_biv.1
  rw [← hG, Ideal.Quotient.factor_mk, bihomQuotProj_mk]
  exact (Ideal.Quotient.eq).mpr (hle hdiff)

/-- Every degree-`a` element of `strictBlowupModule` evaluates to `C (mk A) * X^(a + n)`
for some homogeneous `A ∈ J ^ (a + n)` of degree `a * (k_seg + k₀) + n`. -/
lemma exists_poly_of_strictBlowup_piece
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hspan : Ideal.span (Set.range gens) = J)
    (n a : ℕ) (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ))
    (u : (strictBlowupModule M gens hgens k_seg n).carrier)
    (hu : u ∈ (strictBlowupModule M gens hgens k_seg n).piece (a : ℤ)) :
    ∃ A : PolyRing ℂ M.N, A ∈ J ^ (a + n) ∧ A.IsHomogeneous (a * (k_seg + k₀) + n) ∧
      strictBlowupEval M gens u.1 =
        Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) A) * Polynomial.X ^ (a + n) := by
  rcases Ideal.Quotient.mk_surjective u.1 with ⟨G, hG⟩
  let d₁ : ℕ := ((n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ)).toNat
  let d₂ : ℕ := ((n : ℤ) + (a : ℤ)).toNat
  let Gc : BihomRing M.N M_gen := bihomComponent d₁ d₂ G
  have hGc_mk : Ideal.Quotient.mk (strictTransformIdeal M gens) Gc = u.1 := by
    have hproj := hu.1 ⟨hnn, by omega⟩
    rw [← hG, bihomQuotProj_mk] at hproj
    exact hproj.trans hG
  let u_biv : (bivBlowupModule gens hgens k_seg n).carrier :=
    ⟨Ideal.Quotient.mk (reesBlowupIdeal gens) Gc, fun e₁ e₂ hne => by
      rw [bihomQuotProj_mk, bihomComponent_bihomComponent] at hne
      split_ifs at hne with heq
      · refine ⟨(a : ℤ), ?_, ?_⟩
        · have : e₁ = d₁ := heq.1; omega
        · have : e₂ = d₂ := heq.2; omega
      · exact absurd (map_zero _) hne⟩
  have hu_biv : u_biv ∈ (bivBlowupModule gens hgens k_seg n).piece (a : ℤ) := by
    refine ⟨fun _ => ?_, fun h => absurd ⟨hnn, by omega⟩ h⟩
    change bihomQuotProj (reesBlowupIdeal gens) _ d₁ d₂
      (Ideal.Quotient.mk (reesBlowupIdeal gens) Gc) =
      Ideal.Quotient.mk (reesBlowupIdeal gens) Gc
    rw [bihomQuotProj_mk]
    simp [Gc, bihomComponent_bihomComponent]
  rcases exists_poly_of_bivBlowup_piece gens hgens J hspan n a hnn u_biv hu_biv with
    ⟨A, hA_mem, hA_hom, hA_eval⟩
  refine ⟨A, hA_mem, hA_hom, ?_⟩
  rw [← hGc_mk]
  change Polynomial.mapAlgHom (Ideal.Quotient.mkₐ ℂ (baseModelIdeal M)) (reesEvalHom gens Gc) = _
  have hGc_eval : reesEvalHom gens Gc = Polynomial.C A * Polynomial.X ^ (a + n) := hA_eval
  rw [hGc_eval, mapAlgHom_mk_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

/-- Given `x ∈ (subvarietyIdealModule M (J^n)).twist n` in degree `(a : ℤ) * (q + 1)`, lift `x.1`
to a homogeneous polynomial `F ∈ J ^ n` of degree `a * (q + 1) + n`. -/
lemma exists_hom_rep_of_subvarietyIdeal_piece
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (n q a : ℕ)
    (x : ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).carrier)
    (hx : x ∈ ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).piece
      ((a : ℤ) * (q + 1))) :
    ∃ F : PolyRing ℂ M.N, F ∈ J ^ n ∧ F.IsHomogeneous (a * (q + 1) + n) ∧
      Ideal.Quotient.mk (baseModelIdeal M) F = x.1 := by
  rcases (mem_subvarietyIdealSubmodule_iff M (J ^ n) x.1).mp x.2 with ⟨f, hf, hfx⟩
  let d : ℕ := a * (q + 1) + n
  let F : PolyRing ℂ M.N := MvPolynomial.homogeneousComponent d f
  have hF_hom : F.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d f
  have hF_mem : F ∈ J ^ n := by
    have h1 : (GradedSModule.polyModule ℂ M.N).proj (d : ℤ) f ∈ J ^ n :=
      isGradedSubmodule_pow J hJ n (d : ℤ) hf
    have h2 : (GradedSModule.polyModule ℂ M.N).proj (d : ℤ) f = F := by
      change (if 0 ≤ (d : ℤ) then MvPolynomial.homogeneousComponent (d : ℤ).toNat f else 0) = F
      simp [F]
    rwa [h2] at h1
  have hF_mk : Ideal.Quotient.mk (baseModelIdeal M) F = x.1 := by
    have hproj_eq : (subvarietyBaseModule M).proj ((a : ℤ) * (q + 1) + (n : ℤ)) x.1 = x.1 := by
      have hx_base : x.1 ∈ (subvarietyBaseModule M).piece ((a : ℤ) * (q + 1) + (n : ℤ)) := hx
      rw [(subvarietyBaseModule M).proj_of_mem hx_base, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hcast : ((a : ℤ) * (q + 1) + (n : ℤ)) = (d : ℤ) := by push_cast [d]; ring
    rw [hcast, ← hfx] at hproj_eq
    have h1 : (subvarietyBaseModule M).proj (d : ℤ) (Ideal.Quotient.mk (baseModelIdeal M) f) =
        Ideal.Quotient.mk (baseModelIdeal M) F := by
      change Ideal.Quotient.mk (baseModelIdeal M)
        ((GradedSModule.polyModule ℂ M.N).proj (d : ℤ) f) = _
      have h2 : (GradedSModule.polyModule ℂ M.N).proj (d : ℤ) f = F := by
        change (if 0 ≤ (d : ℤ) then MvPolynomial.homogeneousComponent (d : ℤ).toNat f else 0) = F
        simp [F]
      rw [h2]
    rw [← h1, hproj_eq, hfx]
  exact ⟨F, hF_mem, hF_hom, hF_mk⟩

lemma strict_shift_rep (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (n : ℕ) (σ : Simplex M.N q)
    (x : LocDegZero ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) σ) :
    ∃ (a : ℕ)
      (u : ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).carrier),
      0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) ∧
      u ∈ ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).piece
        ((a : ℤ) * (q + 1)) ∧
      x.val = LocalizedModule.mk u (simplexPow ℂ σ a) := by
  let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
  rcases x.prop with ⟨a₀, u₀, hu₀, hval⟩
  let a := a₀ + n * k₀
  let u : M_base.carrier := (simplexProd ℂ σ ^ (n * k₀)) • u₀
  have hu : u ∈ M_base.piece ((a : ℤ) * (q + 1)) := by
    have hsm := LocDegZero.smul_simplexProd_pow (M := M_base) (σ := σ) (n * k₀) ((a₀ : ℤ) * (q + 1)) hu₀
    have hdeg : (a₀ : ℤ) * (q + 1) + (n * k₀ : ℕ) * (q + 1) = (a : ℤ) * (q + 1) := by
      push_cast [a]; ring
    rwa [hdeg] at hsm
  have hval' : x.val = LocalizedModule.mk u (simplexPow ℂ σ a) := by
    rw [hval, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul, u, smul_smul, a, pow_add, mul_comm]
  exact ⟨a, u, hnn_of_ge_mul' hk_seg (Nat.le_add_left (n * k₀) a₀), hu, hval'⟩

def strictPullLocMk (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (_hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q)
    (a : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (F : PolyRing ℂ M.N) (hF_mem : F ∈ J ^ n) (hF_hom : F.IsHomogeneous (a * (q + 1) + n)) :
    LocDegZero (strictBlowupModule M gens hgens k_seg n) τ :=
  let hA_mem : F * (simplexFactor hk_seg gens τ) ^ a ∈ J ^ (a * (q + 1) + n) := by
    have hfac := simplexFactor_mem_pow' hk_seg gens J hspan τ
    have hpow : (simplexFactor hk_seg gens τ) ^ a ∈ J ^ (a * (q + 1)) := by
      have h1 := Ideal.pow_mem_pow hfac a
      rwa [← pow_mul, Nat.mul_comm (q + 1) a] at h1
    have h2 := Ideal.mul_mem_mul hF_mem hpow
    rwa [← pow_add, Nat.add_comm n (a * (q + 1))] at h2
  let hA_hom : (F * (simplexFactor hk_seg gens τ) ^ a).IsHomogeneous
      ((a * (q + 1)) * (k_seg + k₀) + n) := by
    have hfac : ((simplexFactor hk_seg gens τ) ^ a).IsHomogeneous
        (a * ((q + 1) * (k_seg - 1 + k₀))) := by
      simpa [Nat.mul_comm] using (simplexFactor_isHomogeneous hk_seg gens hgens τ).pow a
    have hmul := hF_hom.mul hfac
    have hdeg : (a * (q + 1) + n) + a * ((q + 1) * (k_seg - 1 + k₀)) =
        (a * (q + 1)) * (k_seg + k₀) + n := by
      zify [hk_seg]; ring
    rwa [hdeg] at hmul
  LocDegZero.mkFrac (M := strictBlowupModule M gens hgens k_seg n) a
    (liftToStrictBlowup M gens hgens J hspan n (a * (q + 1)) hnn
      (F * (simplexFactor hk_seg gens τ) ^ a) hA_mem hA_hom)
    (by
      have h := liftToStrictBlowup_mem_piece M gens hgens J hspan n (a * (q + 1)) hnn
        (F * (simplexFactor hk_seg gens τ) ^ a) hA_mem hA_hom
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h)

lemma strictPullLocMk_wd (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q) (σ : Simplex M.N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (a₁ a₂ : ℕ)
    (hnn₁ : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a₁ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (hnn₂ : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a₂ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (u₁ u₂ : ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).carrier)
    (F₁ F₂ : PolyRing ℂ M.N)
    (hF₁_mem : F₁ ∈ J ^ n) (hF₁_hom : F₁.IsHomogeneous (a₁ * (q + 1) + n))
    (hF₁_mk : Ideal.Quotient.mk (baseModelIdeal M) F₁ = u₁.1)
    (hF₂_mem : F₂ ∈ J ^ n) (hF₂_hom : F₂.IsHomogeneous (a₂ * (q + 1) + n))
    (hF₂_mk : Ideal.Quotient.mk (baseModelIdeal M) F₂ = u₂.1)
    (heq : (LocalizedModule.mk u₁ (simplexPow ℂ σ a₁) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ σ))
          ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).carrier) =
      LocalizedModule.mk u₂ (simplexPow ℂ σ a₂)) :
    strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a₁ hnn₁ F₁ hF₁_mem hF₁_hom =
      strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a₂ hnn₂ F₂ hF₂_mem hF₂_hom := by
  rw [LocalizedModule.mk_eq] at heq
  rcases heq with ⟨⟨_, t, rfl⟩, ht⟩
  have ht_bar : Ideal.Quotient.mk (baseModelIdeal M) ((simplexProd ℂ σ) ^ t * ((simplexProd ℂ σ) ^ a₂ * F₁)) =
      Ideal.Quotient.mk (baseModelIdeal M) ((simplexProd ℂ σ) ^ t * ((simplexProd ℂ σ) ^ a₁ * F₂)) := by
    let u₁_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u₁.1
    let u₂_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u₂.1
    have h1 : Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ t) *
        (Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₂) * u₁_bar) =
        Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ t) *
        (Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₁) * u₂_bar) := congrArg Subtype.val ht
    have hf1 : Ideal.Quotient.mk (baseModelIdeal M) F₁ = u₁_bar := hF₁_mk
    have hf2 : Ideal.Quotient.mk (baseModelIdeal M) F₂ = u₂_bar := hF₂_mk
    simp only [map_mul, hf1, hf2]
    exact h1
  ext
  apply strictLocMk_eq M gens hgens n τ
  refine ⟨t, ?_⟩
  simp only [strictBlowupEval_smul M gens hgens, map_pow,
    subvarietyProjEvalHom_simplexProd M hk_seg gens τ σ hrange,
    strictBlowupEval_liftToStrictBlowup]
  have h1 : ∀ (a : ℕ) (ha : a ≤ a₁ + a₂) (F : PolyRing ℂ M.N),
      (Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ * simplexFactor hk_seg gens τ)) *
          Polynomial.X ^ (q + 1)) ^ t *
        ((Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ * simplexFactor hk_seg gens τ)) *
            Polynomial.X ^ (q + 1)) ^ a *
          (Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M) (F * simplexFactor hk_seg gens τ ^ (a₁ + a₂ - a))) *
            Polynomial.X ^ ((a₁ + a₂ - a) * (q + 1) + n))) =
      Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M)
        ((simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a * F)) * simplexFactor hk_seg gens τ ^ (t + a₁ + a₂))) *
        Polynomial.X ^ ((t + a₁ + a₂) * (q + 1) + n) := by
    intro a ha F
    have hpow_fac : (t + a) + (a₁ + a₂ - a) = t + a₁ + a₂ := by omega
    have hX_exp : (q + 1) * t + ((q + 1) * a + ((a₁ + a₂ - a) * (q + 1) + n)) =
        (t + a₁ + a₂) * (q + 1) + n := by zify [ha]; ring
    rw [C_mul_X_pow_pow'', C_mul_X_pow_pow'', C_mul_X_pow_mul'', C_mul_X_pow_mul'', hX_exp]
    have hcoeff_eq :
        Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
          (Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ a *
            Ideal.Quotient.mk (baseModelIdeal M) (F * simplexFactor hk_seg gens τ ^ (a₁ + a₂ - a))) =
        Ideal.Quotient.mk (baseModelIdeal M)
          ((simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a * F)) * simplexFactor hk_seg gens τ ^ (t + a₁ + a₂)) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      refine congrArg (Ideal.Quotient.mk (baseModelIdeal M)) ?_
      simp only [mul_pow]
      calc (simplexProd ℂ σ ^ t * simplexFactor hk_seg gens τ ^ t) *
            ((simplexProd ℂ σ ^ a * simplexFactor hk_seg gens τ ^ a) *
              (F * simplexFactor hk_seg gens τ ^ (a₁ + a₂ - a)))
          = (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a * F)) *
              (simplexFactor hk_seg gens τ ^ t * simplexFactor hk_seg gens τ ^ a *
                simplexFactor hk_seg gens τ ^ (a₁ + a₂ - a)) := by ring
        _ = (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ a * F)) *
              simplexFactor hk_seg gens τ ^ (t + a₁ + a₂) := by
            rw [← pow_add, ← pow_add, hpow_fac]
    rw [hcoeff_eq]
  have hL := h1 a₂ (Nat.le_add_left a₂ a₁) F₁
  have hR := h1 a₁ (Nat.le_add_right a₁ a₂) F₂
  have hsub1 : a₁ + a₂ - a₂ = a₁ := by omega
  have hsub2 : a₁ + a₂ - a₁ = a₂ := by omega
  rw [hsub1] at hL; rw [hsub2] at hR
  rw [hL, hR]
  simp only [map_mul, ht_bar]

set_option maxHeartbeats 800000 in
/-- `ℂ`-linear affine-chart pullback `LocDegZero ((I_base + J^n)/I_base (n)) σ →ₗ[ℂ] LocDegZero (strictBlowupModule) τ`. -/
def strictPullLoc (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q) (σ : Simplex M.N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ) :
    LocDegZero ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) σ →ₗ[ℂ]
      LocDegZero (strictBlowupModule M gens hgens k_seg n) τ where
  toFun x :=
    let h := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x
    let hF := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q h.choose h.choose_spec.choose
      h.choose_spec.choose_spec.2.1
    strictPullLocMk M hk_seg gens hgens J hJ hspan n τ h.choose h.choose_spec.choose_spec.1
      hF.choose hF.choose_spec.1 hF.choose_spec.2.1
  map_add' x y := by
    let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
    let M_str := strictBlowupModule M gens hgens k_seg n
    rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x with ⟨a₁, u₁, hnn₁, hu₁, hx₁⟩
    rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ y with ⟨a₂, u₂, hnn₂, hu₂, hy₂⟩
    rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a₁ u₁ hu₁ with ⟨F₁, hF₁m, hF₁h, hF₁mk⟩
    rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a₂ u₂ hu₂ with ⟨F₂, hF₂m, hF₂h, hF₂mk⟩
    let a := a₁ + a₂
    have hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
      have hle : ((a₁ * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) ≤ ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast Nat.mul_le_mul_right (q + 1) (Nat.le_add_right a₁ a₂)
      linarith
    let u₁' : M_base.carrier := (simplexProd ℂ σ ^ a₂) • u₁
    let u₂' : M_base.carrier := (simplexProd ℂ σ ^ a₁) • u₂
    let F₁' : PolyRing ℂ M.N := simplexProd ℂ σ ^ a₂ * F₁
    let F₂' : PolyRing ℂ M.N := simplexProd ℂ σ ^ a₁ * F₂
    have hsp_hom : ∀ k : ℕ, ((simplexProd ℂ σ) ^ k).IsHomogeneous (k * (q + 1)) := fun k => by
      have h1 : (simplexProd ℂ σ).IsHomogeneous (q + 1) := by
        unfold simplexProd
        have h := MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun l : Fin (q + 1) => (MvPolynomial.X (σ l) : PolyRing ℂ M.N))
          (fun _ => 1) (fun l _ => MvPolynomial.isHomogeneous_X ℂ (σ l))
        simpa using h
      simpa [Nat.mul_comm] using h1.pow k
    have hF₁'m : F₁' ∈ J ^ n := Ideal.mul_mem_left _ _ hF₁m
    have hF₂'m : F₂' ∈ J ^ n := Ideal.mul_mem_left _ _ hF₂m
    have hF₁'h : F₁'.IsHomogeneous (a * (q + 1) + n) := by
      have h := (hsp_hom a₂).mul hF₁h
      have hdeg : a₂ * (q + 1) + (a₁ * (q + 1) + n) = a * (q + 1) + n := by dsimp only [a]; ring
      rwa [hdeg] at h
    have hF₂'h : F₂'.IsHomogeneous (a * (q + 1) + n) := by
      have h := (hsp_hom a₁).mul hF₂h
      have hdeg : a₁ * (q + 1) + (a₂ * (q + 1) + n) = a * (q + 1) + n := by dsimp only [a]; ring
      rwa [hdeg] at h
    have hF₁'mk : Ideal.Quotient.mk (baseModelIdeal M) F₁' = u₁'.1 := by
      let u₁_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u₁.1
      have hf1 : Ideal.Quotient.mk (baseModelIdeal M) F₁ = u₁_bar := hF₁mk
      change Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₂ * F₁) =
        Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₂) * u₁_bar
      rw [map_mul, hf1]
    have hF₂'mk : Ideal.Quotient.mk (baseModelIdeal M) F₂' = u₂'.1 := by
      let u₂_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u₂.1
      have hf2 : Ideal.Quotient.mk (baseModelIdeal M) F₂ = u₂_bar := hF₂mk
      change Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₁ * F₂) =
        Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ ^ a₁) * u₂_bar
      rw [map_mul, hf2]
    have hx' : x.val = LocalizedModule.mk u₁' (simplexPow ℂ σ a) := by
      rw [hx₁, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp [Submonoid.smul_def, u₁', a, pow_add, smul_smul]
    have hy' : y.val = LocalizedModule.mk u₂' (simplexPow ℂ σ a) := by
      rw [hy₂, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp [Submonoid.smul_def, u₂', a, pow_add, smul_smul, mul_comm]
    have hxy : (x + y).val = LocalizedModule.mk (u₁' + u₂') (simplexPow ℂ σ a) := by
      rw [LocDegZero.val_add, hx', hy', LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, coe_simplexPow, one_smul, smul_add, smul_smul]
    have hFadd_mk : Ideal.Quotient.mk (baseModelIdeal M) (F₁' + F₂') = (u₁' + u₂').1 := by
      rw [map_add, hF₁'mk, hF₂'mk]; rfl
    let hxy_r := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ (x + y)
    let hFxy := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q hxy_r.choose hxy_r.choose_spec.choose
      hxy_r.choose_spec.choose_spec.2.1
    let hx_r := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x
    let hFx := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q hx_r.choose hx_r.choose_spec.choose
      hx_r.choose_spec.choose_spec.2.1
    let hy_r := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ y
    let hFy := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q hy_r.choose hy_r.choose_spec.choose
      hy_r.choose_spec.choose_spec.2.1
    have eq_xy := strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
      hxy_r.choose a hxy_r.choose_spec.choose_spec.1 hnn
      hxy_r.choose_spec.choose (u₁' + u₂') hFxy.choose (F₁' + F₂')
      hFxy.choose_spec.1 hFxy.choose_spec.2.1 hFxy.choose_spec.2.2
      (Submodule.add_mem _ hF₁'m hF₂'m) (hF₁'h.add hF₂'h) hFadd_mk
      (hxy_r.choose_spec.choose_spec.2.2.symm.trans hxy)
    have eq_x := strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
      hx_r.choose a hx_r.choose_spec.choose_spec.1 hnn
      hx_r.choose_spec.choose u₁' hFx.choose F₁'
      hFx.choose_spec.1 hFx.choose_spec.2.1 hFx.choose_spec.2.2 hF₁'m hF₁'h hF₁'mk
      (hx_r.choose_spec.choose_spec.2.2.symm.trans hx')
    have eq_y := strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
      hy_r.choose a hy_r.choose_spec.choose_spec.1 hnn
      hy_r.choose_spec.choose u₂' hFy.choose F₂'
      hFy.choose_spec.1 hFy.choose_spec.2.1 hFy.choose_spec.2.2 hF₂'m hF₂'h hF₂'mk
      (hy_r.choose_spec.choose_spec.2.2.symm.trans hy')
    have hstep : strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn (F₁' + F₂')
        (Submodule.add_mem _ hF₁'m hF₂'m) (hF₁'h.add hF₂'h) =
      strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F₁' hF₁'m hF₁'h +
        strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F₂' hF₂'m hF₂'h := by
      ext
      rw [LocDegZero.val_add]
      dsimp only [strictPullLocMk, LocDegZero.mkFrac]
      rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, coe_simplexPow, one_smul]
      apply Subtype.ext
      apply strictBlowupEval_injective M gens
      have hfac_mem : simplexFactor hk_seg gens τ ^ a ∈ J ^ (a * (q + 1)) := by
        rw [Nat.mul_comm, pow_mul]
        exact Ideal.pow_mem_pow (simplexFactor_mem_pow' hk_seg gens J hspan τ) a
      have hfac_hom : (simplexFactor hk_seg gens τ ^ a).IsHomogeneous (a * ((q + 1) * (k_seg - 1 + k₀))) := by
        simpa [Nat.mul_comm] using (simplexFactor_isHomogeneous hk_seg gens hgens τ).pow a
      have hdeg_add : a * (q + 1) + n + a * ((q + 1) * (k_seg - 1 + k₀)) = a * (q + 1) * (k_seg + k₀) + n := by
        zify [hk_seg]; ring
      have hmem_fn : ∀ (G : PolyRing ℂ M.N), G ∈ J ^ n → G * simplexFactor hk_seg gens τ ^ a ∈ J ^ (a * (q + 1) + n) :=
        fun G hGm => by
          rw [add_comm (a * (q + 1)) n, pow_add]
          exact Ideal.mul_mem_mul hGm hfac_mem
      have hhom_fn : ∀ (G : PolyRing ℂ M.N), G.IsHomogeneous (a * (q + 1) + n) →
          (G * simplexFactor hk_seg gens τ ^ a).IsHomogeneous (a * (q + 1) * (k_seg + k₀) + n) :=
        fun G hGh => hdeg_add ▸ hGh.mul hfac_hom
      let u12 : M_str.carrier := liftToStrictBlowup M gens hgens J hspan n (a * (q + 1)) hnn
        ((F₁' + F₂') * simplexFactor hk_seg gens τ ^ a)
        (hmem_fn _ (Submodule.add_mem _ hF₁'m hF₂'m)) (hhom_fn _ (hF₁'h.add hF₂'h))
      let u1 : M_str.carrier := liftToStrictBlowup M gens hgens J hspan n (a * (q + 1)) hnn
        (F₁' * simplexFactor hk_seg gens τ ^ a) (hmem_fn _ hF₁'m) (hhom_fn _ hF₁'h)
      let u2 : M_str.carrier := liftToStrictBlowup M gens hgens J hspan n (a * (q + 1)) hnn
        (F₂' * simplexFactor hk_seg gens τ ^ a) (hmem_fn _ hF₂'m) (hhom_fn _ hF₂'h)
      change strictBlowupEval M gens (((simplexProd ℂ τ ^ a * simplexProd ℂ τ ^ a) • u12)).1 =
        strictBlowupEval M gens ((simplexProd ℂ τ ^ a) • ((simplexProd ℂ τ ^ a) • u1 + (simplexProd ℂ τ ^ a) • u2)).1
      rw [strictBlowupEval_smul M gens hgens, strictBlowupEval_smul M gens hgens]
      have hadd : strictBlowupEval M gens (((simplexProd ℂ τ ^ a) • u1 + (simplexProd ℂ τ ^ a) • u2)).1 =
          strictBlowupEval M gens ((simplexProd ℂ τ ^ a) • u1).1 +
          strictBlowupEval M gens ((simplexProd ℂ τ ^ a) • u2).1 := map_add _ _ _
      rw [hadd, strictBlowupEval_smul M gens hgens, strictBlowupEval_smul M gens hgens]
      dsimp only [u12, u1, u2]
      rw [strictBlowupEval_liftToStrictBlowup, strictBlowupEval_liftToStrictBlowup,
          strictBlowupEval_liftToStrictBlowup]
      rw [add_mul, map_add, map_add, add_mul, map_mul, mul_add, mul_add, mul_assoc, mul_assoc]; ring
    exact eq_xy.trans (hstep.trans (congrArg₂ (· + ·) eq_x.symm eq_y.symm))
  map_smul' c x := by
    let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
    rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, u, hnn, hu, hx⟩
    rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a u hu with ⟨F, hFm, hFh, hFmk⟩
    have hcx : (c • x).val = LocalizedModule.mk (c • u) (simplexPow ℂ σ a) := by
      change (MvPolynomial.C c : PolyRing ℂ M.N) • x.val = _
      rw [hx, LocalizedModule.smul'_mk, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    have hCFm : MvPolynomial.C c * F ∈ J ^ n := Ideal.mul_mem_left _ _ hFm
    have hCFh : (MvPolynomial.C c * F).IsHomogeneous (a * (q + 1) + n) := by
      simpa using (MvPolynomial.isHomogeneous_C _ c).mul hFh
    have hCFmk : Ideal.Quotient.mk (baseModelIdeal M) (MvPolynomial.C c * F) = (c • u).1 := by
      let u_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u.1
      have hfm : Ideal.Quotient.mk (baseModelIdeal M) F = u_bar := hFmk
      change Ideal.Quotient.mk (baseModelIdeal M) (MvPolynomial.C c * F) = c • u_bar
      rw [map_mul, hfm]
      exact (Algebra.smul_def c u_bar).symm
    let hc_r := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ (c • x)
    let hFc := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q hc_r.choose hc_r.choose_spec.choose
      hc_r.choose_spec.choose_spec.2.1
    let hx_r := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x
    let hFx := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q hx_r.choose hx_r.choose_spec.choose
      hx_r.choose_spec.choose_spec.2.1
    have eq_cx := strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
      hc_r.choose a hc_r.choose_spec.choose_spec.1 hnn
      hc_r.choose_spec.choose (c • u) hFc.choose (MvPolynomial.C c * F)
      hFc.choose_spec.1 hFc.choose_spec.2.1 hFc.choose_spec.2.2 hCFm hCFh hCFmk
      (hc_r.choose_spec.choose_spec.2.2.symm.trans hcx)
    have eq_x := strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
      hx_r.choose a hx_r.choose_spec.choose_spec.1 hnn
      hx_r.choose_spec.choose u hFx.choose F
      hFx.choose_spec.1 hFx.choose_spec.2.1 hFx.choose_spec.2.2 hFm hFh hFmk
      (hx_r.choose_spec.choose_spec.2.2.symm.trans hx)
    have hstep : strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn (MvPolynomial.C c * F) hCFm hCFh =
      c • strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F hFm hFh := by
      ext
      change (strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn (MvPolynomial.C c * F) hCFm hCFh).val =
        (MvPolynomial.C c : PolyRing ℂ (weightedSegreDim M.N M_gen k_seg)) •
          (strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F hFm hFh).val
      dsimp only [strictPullLocMk, LocDegZero.mkFrac]
      rw [LocalizedModule.smul'_mk]
      congr 1
      apply Subtype.ext
      apply strictBlowupEval_injective M gens
      rw [strictBlowupEval_smul M gens hgens, subvarietyProjEvalHom_C,
          strictBlowupEval_liftToStrictBlowup, strictBlowupEval_liftToStrictBlowup,
          mul_assoc, map_mul, map_mul, map_mul, mul_assoc]
    exact eq_cx.trans (hstep.trans (congrArg (c • ·) eq_x.symm))

lemma strictPullLoc_mk (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q) (σ : Simplex M.N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (x : LocDegZero ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) σ)
    (a : ℕ)
    (hnn : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ))
    (u : ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)).carrier)
    (F : PolyRing ℂ M.N) (hFm : F ∈ J ^ n) (hFh : F.IsHomogeneous (a * (q + 1) + n))
    (hFmk : Ideal.Quotient.mk (baseModelIdeal M) F = u.1)
    (hx : x.val = LocalizedModule.mk u (simplexPow ℂ σ a)) :
    strictPullLoc M hk_seg gens hgens J hJ hspan n τ σ hrange x =
      strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F hFm hFh := by
  let h := strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x
  let hF := exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.2.1
  dsimp only [strictPullLoc]
  exact strictPullLocMk_wd M hk_seg gens hgens J hJ hspan n τ σ hrange
    h.choose a h.choose_spec.choose_spec.1 hnn
    h.choose_spec.choose u hF.choose F
    hF.choose_spec.1 hF.choose_spec.2.1 hF.choose_spec.2.2 hFm hFh hFmk
    (h.choose_spec.choose_spec.2.2.symm.trans hx)

lemma strictPullLoc_injective (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) q) (σ : Simplex M.N q)
    (hrange : Set.range (fun l : Fin (q + 1) => projVertex hk_seg (τ l)) = Set.range σ)
    (hne : ∀ l : Fin (q + 1), gens (weightedSegreEquiv M.N M_gen k_seg (τ l)).2 ∉ baseModelIdeal M)
    (hX_ne : ∀ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ∉ baseModelIdeal M) :
    Function.Injective (strictPullLoc M hk_seg gens hgens J hJ hspan n τ σ hrange) := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  let M_str := strictBlowupModule M gens hgens k_seg n
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, u, hnn, hu, hxu⟩
  rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a u hu with ⟨F, hFm, hFh, hFmk⟩
  have hval := congrArg LocDegZero.val
    (strictPullLoc_mk M hk_seg gens hgens J hJ hspan n τ σ hrange x a hnn u F hFm hFh hFmk hxu)
  have h0 : (strictPullLocMk M hk_seg gens hgens J hJ hspan n τ a hnn F hFm hFh).val =
      LocalizedModule.mk (0 : M_str.carrier) (1 : Submonoid.powers (simplexProd ℂ τ)) := by
    rw [LocalizedModule.zero_mk]
    exact hval.symm.trans (congrArg LocDegZero.val hx)
  rw [strictPullLocMk, LocDegZero.mkFrac] at h0
  have h0' := (LocalizedModule.mk_eq (M := M_str.carrier)
    (S := Submonoid.powers (simplexProd ℂ τ))).mp h0
  rcases h0' with ⟨⟨_, t, rfl⟩, ht⟩
  simp only [Submonoid.smul_def, smul_zero, one_smul] at ht
  have heval := congrArg (fun v : M_str.carrier => strictBlowupEval M gens v.1) ht
  rw [strictBlowupEval_smul M gens hgens, map_pow,
      subvarietyProjEvalHom_simplexProd M hk_seg gens τ σ hrange,
      strictBlowupEval_liftToStrictBlowup] at heval
  change _ = strictBlowupEval M gens (0 : BihomRing M.N M_gen ⧸ strictTransformIdeal M gens) at heval
  rw [map_zero] at heval
  have hcoeff : Ideal.Quotient.mk (baseModelIdeal M)
      ((simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
        (F * (simplexFactor hk_seg gens τ) ^ a)) = 0 := by
    have hmul : Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M)
        ((simplexProd ℂ σ * simplexFactor hk_seg gens τ) ^ t *
          (F * (simplexFactor hk_seg gens τ) ^ a))) *
        Polynomial.X ^ ((q + 1) * t + (a * (q + 1) + n)) = 0 := by
      rw [← heval, C_mul_X_pow_pow'', C_mul_X_pow_mul'', map_mul, map_pow]
    have hc := congrArg
      (fun p : Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M) =>
        p.coeff ((q + 1) * t + (a * (q + 1) + n))) hmul
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero] at hc
    exact hc
  have hX_mk_ne : ∀ i : Fin (M.N + 1),
      Ideal.Quotient.mk (baseModelIdeal M) (MvPolynomial.X i : PolyRing ℂ M.N) ≠ 0 := fun i h0 =>
    hX_ne i ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hσ_ne : Ideal.Quotient.mk (baseModelIdeal M) (simplexProd ℂ σ) ≠ 0 := by
    unfold simplexProd
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hX_mk_ne (σ l)
  have hfac_ne : Ideal.Quotient.mk (baseModelIdeal M) (simplexFactor hk_seg gens τ) ≠ 0 := by
    unfold simplexFactor
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    unfold remFactor
    rw [map_mul]
    apply mul_ne_zero
    · have hmon : MvPolynomial.monomial
          ((weightedSegreEquiv M.N M_gen k_seg (τ l)).1.1 -
            Finsupp.single (projVertex hk_seg (τ l)) 1) (1 : ℂ) =
          ∏ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ^
            ((((weightedSegreEquiv M.N M_gen k_seg (τ l)).1.1 -
              Finsupp.single (projVertex hk_seg (τ l)) 1 : Fin (M.N + 1) →₀ ℕ)) i) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hmon, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by
        rw [map_pow]; exact pow_ne_zero _ (hX_mk_ne i)
    · intro h0; exact hne l ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hF0 : Ideal.Quotient.mk (baseModelIdeal M) F = 0 := by
    simp only [map_mul, map_pow] at hcoeff
    rcases mul_eq_zero.mp hcoeff with hpow | hm_fac
    · exact absurd hpow (pow_ne_zero t (mul_ne_zero hσ_ne hfac_ne))
    · exact (mul_eq_zero.mp hm_fac).resolve_right (pow_ne_zero a hfac_ne)
  have hu0 : u = 0 := Subtype.ext (hFmk.symm.trans hF0)
  ext
  rw [hxu, hu0, LocalizedModule.zero_mk, LocDegZero.val_zero]

lemma resMap_strictPullLoc_eq_strictPullLoc_resMap
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) (q + 1))
    (l : Fin (q + 2))
    (σ : Simplex M.N (q + 1)) (r : Fin (q + 2))
    (hrange : Set.range (fun i : Fin (q + 2) => projVertex hk_seg (τ i)) = Set.range σ)
    (hrange_face : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l i)) = Set.range (face σ r))
    (hv : projVertex hk_seg (τ l) = σ r)
    (x : LocDegZero ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) (face σ r)) :
    LocDegZero.resMap _ τ l
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l) (face σ r) hrange_face x) =
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ σ hrange (LocDegZero.resMap _ σ r x) := by
  let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
  let M_str := strictBlowupModule M gens hgens k_seg n
  rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n (face σ r) x with ⟨a, u, hnn1, hu, hxu⟩
  rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a u hu with ⟨F, hFm, hFh, hFmk⟩
  have hnn2 : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + ((a * ((q + 1) + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
    have hle : ((a * (q + 1) : ℕ) : ℤ) * (k_seg : ℤ) ≤
        ((a * (q + 1 + 1) : ℕ) : ℤ) * (k_seg : ℤ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.mul_le_mul_left a (Nat.le_succ (q + 1))
    linarith
  have hval1 := strictPullLoc_mk M hk_seg gens hgens J hJ hspan n (face τ l) (face σ r)
    hrange_face x a hnn1 u F hFm hFh hFmk hxu
  have hF2m : (MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a * F ∈ J ^ n :=
    Ideal.mul_mem_left _ _ hFm
  have hF2h : ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a * F).IsHomogeneous (a * (q + 1 + 1) + n) := by
    have hX : ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a).IsHomogeneous a := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (σ r)).pow a
    have h := hX.mul hFh
    have hdeg : a + (a * (q + 1) + n) = a * (q + 1 + 1) + n := by ring
    rwa [hdeg] at h
  have hF2mk : Ideal.Quotient.mk (baseModelIdeal M) ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a * F) =
      (((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a) • u).1 := by
    let u_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u.1
    have hfm : Ideal.Quotient.mk (baseModelIdeal M) F = u_bar := hFmk
    change Ideal.Quotient.mk (baseModelIdeal M) ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a * F) =
      Ideal.Quotient.mk (baseModelIdeal M) ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a) * u_bar
    rw [map_mul, hfm]
  have hx_res : (LocDegZero.resMap M_base σ r x).val =
      LocalizedModule.mk (((MvPolynomial.X (σ r) : PolyRing ℂ M.N) ^ a) • u) (simplexPow ℂ σ a) := by
    change LocDegZero.resLoc M_base σ r x.val = _
    rw [hxu, LocDegZero.resLoc_mk]
  have hval2 := strictPullLoc_mk M hk_seg gens hgens J hJ hspan n τ σ hrange
    (LocDegZero.resMap M_base σ r x) a hnn2 _ _ hF2m hF2h hF2mk hx_res
  rw [hval1, hval2]
  ext
  change LocDegZero.resLoc M_str τ l
    (strictPullLocMk M hk_seg gens hgens J hJ hspan n (face τ l) a hnn1 F hFm hFh).val = _
  dsimp only [strictPullLocMk, LocDegZero.mkFrac]
  rw [LocDegZero.resLoc_mk]
  congr 1
  apply Subtype.ext
  apply strictBlowupEval_injective M gens
  rw [strictBlowupEval_smul M gens hgens, map_pow, subvarietyProjEvalHom_X,
      zPoly_eq_X_mul_remFactor hk_seg gens (τ l), hv,
      strictBlowupEval_liftToStrictBlowup, strictBlowupEval_liftToStrictBlowup]
  have hfac_split : simplexFactor hk_seg gens τ =
      remFactor hk_seg gens (τ l) * simplexFactor hk_seg gens (face τ l) := by
    unfold simplexFactor
    rw [Fin.prod_univ_succAbove _ l]
    rfl
  rw [hfac_split]
  have hexp : 1 * a + (a * (q + 1) + n) = a * (q + 1 + 1) + n := by ring
  have hp : (Polynomial.C (Ideal.Quotient.mk (baseModelIdeal M)
      ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l))) * Polynomial.X) ^ a =
      Polynomial.C ((Ideal.Quotient.mk (baseModelIdeal M)
        ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l))) ^ a) *
        Polynomial.X ^ (1 * a) := by
    simpa using C_mul_X_pow_pow'' (Ideal.Quotient.mk (baseModelIdeal M)
      ((MvPolynomial.X (σ r) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l))) 1 a
  rw [hp, C_mul_X_pow_mul'', hexp]
  congr 2
  rw [← map_pow, ← map_mul]
  congr 1
  simp only [mul_pow]; ring

set_option maxHeartbeats 600000 in
lemma resMap_strictPullLoc_same_proj
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg q : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) (q + 1))
    (l₁ l₂ : Fin (q + 2))
    (σ : Simplex M.N q)
    (hrange₁ : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l₁ i)) = Set.range σ)
    (hrange₂ : Set.range (fun i : Fin (q + 1) => projVertex hk_seg (face τ l₂ i)) = Set.range σ)
    (heq_v : projVertex hk_seg (τ l₁) = projVertex hk_seg (τ l₂))
    (x : LocDegZero ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) σ) :
    LocDegZero.resMap _ τ l₁
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l₁) σ hrange₁ x) =
      LocDegZero.resMap _ τ l₂
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l₂) σ hrange₂ x) := by
  let M_str := strictBlowupModule M gens hgens k_seg n
  rcases strict_shift_rep M (k₀ := k₀) hk_seg J hJ n σ x with ⟨a, u, hnn, hu, hxu⟩
  rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n q a u hu with ⟨F, hFm, hFh, hFmk⟩
  have hval1 := strictPullLoc_mk M hk_seg gens hgens J hJ hspan n (face τ l₁) σ hrange₁ x a hnn u F hFm hFh hFmk hxu
  have hval2 := strictPullLoc_mk M hk_seg gens hgens J hJ hspan n (face τ l₂) σ hrange₂ x a hnn u F hFm hFh hFmk hxu
  rw [hval1, hval2]
  ext
  change LocDegZero.resLoc M_str τ l₁
      (strictPullLocMk M hk_seg gens hgens J hJ hspan n (face τ l₁) a hnn F hFm hFh).val =
    LocDegZero.resLoc M_str τ l₂
      (strictPullLocMk M hk_seg gens hgens J hJ hspan n (face τ l₂) a hnn F hFm hFh).val
  dsimp only [strictPullLocMk, LocDegZero.mkFrac]
  rw [LocDegZero.resLoc_mk, LocDegZero.resLoc_mk]
  refine congrArg (fun v => LocalizedModule.mk v (simplexPow ℂ τ a)) ?_
  apply Subtype.ext
  apply strictBlowupEval_injective M gens
  rw [strictBlowupEval_smul M gens hgens, strictBlowupEval_smul M gens hgens,
      map_pow, map_pow, subvarietyProjEvalHom_X, subvarietyProjEvalHom_X,
      zPoly_eq_X_mul_remFactor hk_seg gens (τ l₁), zPoly_eq_X_mul_remFactor hk_seg gens (τ l₂),
      heq_v, strictBlowupEval_liftToStrictBlowup, strictBlowupEval_liftToStrictBlowup]
  have hfac₁ : remFactor hk_seg gens (τ l₁) * simplexFactor hk_seg gens (face τ l₁) =
      simplexFactor hk_seg gens τ := by
    unfold simplexFactor
    exact (Fin.prod_univ_succAbove (fun i => remFactor hk_seg gens (τ i)) l₁).symm
  have hfac₂ : remFactor hk_seg gens (τ l₂) * simplexFactor hk_seg gens (face τ l₂) =
      simplexFactor hk_seg gens τ := by
    unfold simplexFactor
    exact (Fin.prod_univ_succAbove (fun i => remFactor hk_seg gens (τ i)) l₂).symm
  have hp_gen : ∀ r_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M,
      (Polynomial.C r_bar * Polynomial.X) ^ a = Polynomial.C (r_bar ^ a) * Polynomial.X ^ (1 * a) := fun r_bar => by
    conv_lhs => rw [← pow_one (Polynomial.X : Polynomial (PolyRing ℂ M.N ⧸ baseModelIdeal M))]
    exact C_mul_X_pow_pow'' r_bar 1 a
  have hp1 := hp_gen (Ideal.Quotient.mk (baseModelIdeal M)
      ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l₁)))
  have hp2 := hp_gen (Ideal.Quotient.mk (baseModelIdeal M)
      ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l₂)))
  rw [hp1, hp2, C_mul_X_pow_mul'', C_mul_X_pow_mul'']
  refine congrArg (· * _) (congrArg Polynomial.C ?_)
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  refine congrArg (Ideal.Quotient.mk (baseModelIdeal M)) ?_
  have h12 : remFactor hk_seg gens (τ l₁) * simplexFactor hk_seg gens (face τ l₁) =
      remFactor hk_seg gens (τ l₂) * simplexFactor hk_seg gens (face τ l₂) := hfac₁.trans hfac₂.symm
  calc ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l₁)) ^ a *
        (F * simplexFactor hk_seg gens (face τ l₁) ^ a)
      = (MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) ^ a * F *
          (remFactor hk_seg gens (τ l₁) * simplexFactor hk_seg gens (face τ l₁)) ^ a := by
        simp only [mul_pow]; ring
    _ = (MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) ^ a * F *
          (remFactor hk_seg gens (τ l₂) * simplexFactor hk_seg gens (face τ l₂)) ^ a := by
        rw [h12]
    _ = ((MvPolynomial.X (projVertex hk_seg (τ l₂)) : PolyRing ℂ M.N) * remFactor hk_seg gens (τ l₂)) ^ a *
          (F * simplexFactor hk_seg gens (face τ l₂) ^ a) := by
        simp only [mul_pow]; ring

def strictLerayPull0 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 0 →ₗ[ℂ]
      CechCochain (strictBlowupModule M gens hgens k_seg n) 0 where
  toFun c τ :=
    strictPullLoc M hk_seg gens hgens J hJ hspan n τ (vertexSimplex (projVertex hk_seg (τ 0)))
      (range_single_eq_vertexSimplex _ _ rfl)
      (c (vertexSimplex (projVertex hk_seg (τ 0))))
  map_add' c₁ c₂ := funext fun τ => by simp [map_add]
  map_smul' a c := funext fun τ => by simp [map_smul]

def strictLerayPull1 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 1 →ₗ[ℂ]
      CechCochain (strictBlowupModule M gens hgens k_seg n) 1 where
  toFun c τ :=
    if h : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) then
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h)
        (range_pair_eq_edgeSimplex _ (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h (Or.inl ⟨rfl, rfl⟩))
        (c (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h))
    else if h' : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) then
      - strictPullLoc M hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h')
        (range_pair_eq_edgeSimplex _ (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h' (Or.inr ⟨rfl, rfl⟩))
        (c (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h'))
    else 0
  map_add' c₁ c₂ := funext fun τ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> (simp [map_add]; try abel)
  map_smul' a c := funext fun τ => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

def strictLerayPull2 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 2 →ₗ[ℂ]
      CechCochain (strictBlowupModule M gens hgens k_seg n) 2 where
  toFun c τ :=
    if h01 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) then
      if h12 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 2) then
        strictPullLoc M hk_seg gens hgens J hJ hspan n τ
          (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) h01 h12)
          (range_triple_eq_triSimplex _ _ _ _ h01 h12 rfl)
          (c (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) h01 h12))
      else if h02 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 2) then
        if h21 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 1) then
          - strictPullLoc M hk_seg gens hgens J hJ hspan n τ
            (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) h02 h21)
            (range_triple_eq_triSimplex _ _ _ _ h02 h21 (by ext x; simp; tauto))
            (c (triSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) h02 h21))
        else 0
      else if h20 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 0) then
        strictPullLoc M hk_seg gens hgens J hJ hspan n τ
          (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h20 h01)
          (range_triple_eq_triSimplex _ _ _ _ h20 h01 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) h20 h01))
      else 0
    else if h10 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) then
      if h02 : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 2) then
        - strictPullLoc M hk_seg gens hgens J hJ hspan n τ
          (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) h10 h02)
          (range_triple_eq_triSimplex _ _ _ _ h10 h02 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 2)) h10 h02))
      else if h12 : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 2) then
        if h20 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 0) then
          strictPullLoc M hk_seg gens hgens J hJ hspan n τ
            (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) h12 h20)
            (range_triple_eq_triSimplex _ _ _ _ h12 h20 (by ext x; simp; tauto))
            (c (triSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 0)) h12 h20))
        else 0
      else if h21 : projVertex hk_seg (τ 2) < projVertex hk_seg (τ 1) then
        - strictPullLoc M hk_seg gens hgens J hJ hspan n τ
          (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h21 h10)
          (range_triple_eq_triSimplex _ _ _ _ h21 h10 (by ext x; simp; tauto))
          (c (triSimplex (projVertex hk_seg (τ 2)) (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) h21 h10))
      else 0
    else 0
  map_add' c₁ c₂ := funext fun τ => by
    dsimp only [Pi.add_apply]
    split_ifs <;> (simp [map_add]; try abel)
  map_smul' a c := funext fun τ => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

theorem strictLerayPull_comm0 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    (strictLerayPull1 M hk_seg gens hgens J hJ hspan n).comp (cechDiff _ 0) =
      (cechDiff _ 0).comp (strictLerayPull0 M hk_seg gens hgens J hJ hspan n) := by
  let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
  let M_str := strictBlowupModule M gens hgens k_seg n
  apply LinearMap.ext; intro c; funext τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change strictLerayPull1 M hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 c) τ =
    cechDiff M_str 0 (strictLerayPull0 M hk_seg gens hgens J hJ hspan n c) τ
  rw [cechDiff_apply_eq M_str 0]
  change _ = ∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) •
    LocDegZero.resMap M_str τ i (strictLerayPull0 M hk_seg gens hgens J hJ hspan n c (face τ i))
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  dsimp only [strictLerayPull0, strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  set i₀ := projVertex hk_seg (τ 0)
  set i₁ := projVertex hk_seg (τ 1)
  have hcongr : ∀ (σ₁ σ₂ : Simplex M.N 0) (hσ : σ₁ = σ₂)
      (τ' : Simplex (weightedSegreDim M.N M_gen k_seg) 0)
      (hr₁ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₁)
      (hr₂ : Set.range (fun l => projVertex hk_seg (τ' l)) = Set.range σ₂),
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ' σ₁ hr₁ (c σ₁) =
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ' σ₂ hr₂ (c σ₂) := by
    rintro _ _ rfl _ _ _; rfl
  by_cases h01 : i₀ < i₁
  · rw [dite_eq_left_of_eq_true (eq_true h01), cechDiff_apply_eq M_base 0]
    change strictPullLoc M hk_seg gens hgens J hJ hspan n τ (edgeSimplex i₀ i₁ h01) _
        (∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_base (edgeSimplex i₀ i₁ h01) i
          (c (face (edgeSimplex i₀ i₁ h01) i))) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      map_add, map_neg]
    have hr0 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ 0
      (edgeSimplex i₀ i₁ h01) 0 (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
      (by rw [face_edgeSimplex_zero]; exact range_single_eq_vertexSimplex _ _ rfl)
      rfl (c (face (edgeSimplex i₀ i₁ h01) 0))
    have hr1 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ 1
      (edgeSimplex i₀ i₁ h01) 1 (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
      (by rw [face_edgeSimplex_one]; exact range_single_eq_vertexSimplex _ _ rfl)
      rfl (c (face (edgeSimplex i₀ i₁ h01) 1))
    rw [← hr0, ← hr1,
        hcongr _ (vertexSimplex (projVertex hk_seg (face τ 0 0))) (face_edgeSimplex_zero i₀ i₁ h01)
          (face τ 0) _ (range_single_eq_vertexSimplex _ _ rfl),
        hcongr _ (vertexSimplex (projVertex hk_seg (face τ 1 0))) (face_edgeSimplex_one i₀ i₁ h01)
          (face τ 1) _ (range_single_eq_vertexSimplex _ _ rfl)]
  · by_cases h10 : i₁ < i₀
    · rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
          cechDiff_apply_eq M_base 0]
      change -strictPullLoc M hk_seg gens hgens J hJ hspan n τ (edgeSimplex i₁ i₀ h10) _
          (∑ i : Fin 2, ((-1 : ℂ) ^ (i : ℕ)) • LocDegZero.resMap M_base (edgeSimplex i₁ i₀ h10) i
            (c (face (edgeSimplex i₁ i₀ h10) i))) = _
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg]
      have hr0 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ 0
        (edgeSimplex i₁ i₀ h10) 1 (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
        (by rw [face_edgeSimplex_one]; exact range_single_eq_vertexSimplex _ _ rfl)
        rfl (c (face (edgeSimplex i₁ i₀ h10) 1))
      have hr1 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ 1
        (edgeSimplex i₁ i₀ h10) 0 (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
        (by rw [face_edgeSimplex_zero]; exact range_single_eq_vertexSimplex _ _ rfl)
        rfl (c (face (edgeSimplex i₁ i₀ h10) 0))
      rw [← hr0, ← hr1,
          hcongr _ (vertexSimplex (projVertex hk_seg (face τ 0 0))) (face_edgeSimplex_one i₁ i₀ h10)
            (face τ 0) _ (range_single_eq_vertexSimplex _ _ rfl),
          hcongr _ (vertexSimplex (projVertex hk_seg (face τ 1 0))) (face_edgeSimplex_zero i₁ i₀ h10)
            (face τ 1) _ (range_single_eq_vertexSimplex _ _ rfl)]
      abel
    · rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_right_of_eq_false (eq_false h10)]
      have heq : i₀ = i₁ := le_antisymm (not_lt.mp h10) (not_lt.mp h01)
      have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 0 1
        (vertexSimplex i₀) (range_single_eq_vertexSimplex _ _ heq.symm)
        (range_single_eq_vertexSimplex _ _ rfl) heq (c (vertexSimplex i₀))
      have hterm0 : strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ 0)
          (vertexSimplex (projVertex hk_seg (face τ 0 0)))
          (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex (projVertex hk_seg (face τ 0 0)))) =
          strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ 0) (vertexSimplex i₀)
            (range_single_eq_vertexSimplex _ _ heq.symm) (c (vertexSimplex i₀)) :=
        hcongr _ _ (congrArg vertexSimplex heq.symm) (face τ 0) _ _
      have hterm1 : strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ 1)
          (vertexSimplex (projVertex hk_seg (face τ 1 0)))
          (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex (projVertex hk_seg (face τ 1 0)))) =
          strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ 1) (vertexSimplex i₀)
            (range_single_eq_vertexSimplex _ _ rfl) (c (vertexSimplex i₀)) :=
        hcongr _ _ rfl (face τ 1) _ _
      rw [hterm0, hterm1, hsame, add_neg_cancel]

private lemma strictLerayPull1_of_lt (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) 1)
    (a b : Fin (M.N + 1)) (ha : projVertex hk_seg (τ 0) = a) (hb : projVertex hk_seg (τ 1) = b)
    (hab : a < b) :
    strictLerayPull1 M hk_seg gens hgens J hJ hspan n c τ =
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ (edgeSimplex a b hab)
        (range_pair_eq_edgeSimplex _ a b hab (Or.inl ⟨ha, hb⟩)) (c (edgeSimplex a b hab)) := by
  subst ha; subst hb
  dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left_of_eq_true (eq_true hab)]

private lemma strictLerayPull1_of_gt (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) 1)
    (a b : Fin (M.N + 1)) (ha : projVertex hk_seg (τ 0) = a) (hb : projVertex hk_seg (τ 1) = b)
    (hba : b < a) :
    strictLerayPull1 M hk_seg gens hgens J hJ hspan n c τ =
      - strictPullLoc M hk_seg gens hgens J hJ hspan n τ (edgeSimplex b a hba)
        (range_pair_eq_edgeSimplex _ b a hba (Or.inr ⟨ha, hb⟩)) (c (edgeSimplex b a hba)) := by
  subst ha; subst hb
  dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr (le_of_lt hba))),
      dite_eq_left_of_eq_true (eq_true hba)]

private lemma strictLerayPull1_of_eq (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ)
    (c : CechCochain ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) 1)
    (τ : Simplex (weightedSegreDim M.N M_gen k_seg) 1)
    (heq : projVertex hk_seg (τ 0) = projVertex hk_seg (τ 1)) :
    strictLerayPull1 M hk_seg gens hgens J hJ hspan n c τ = 0 := by
  dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ¬ projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by rw [heq]; exact lt_irrefl _
  have h2 : ¬ projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) := by rw [heq]; exact lt_irrefl _
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

set_option maxHeartbeats 800000 in
theorem strictLerayPull_comm1 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    (strictLerayPull2 M hk_seg gens hgens J hJ hspan n).comp (cechDiff _ 1) =
      (cechDiff _ 1).comp (strictLerayPull1 M hk_seg gens hgens J hJ hspan n) := by
  let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
  let M_str := strictBlowupModule M gens hgens k_seg n
  apply LinearMap.ext; intro c; funext τ
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change strictLerayPull2 M hk_seg gens hgens J hJ hspan n (cechDiff M_base 1 c) τ =
    cechDiff M_str 1 (strictLerayPull1 M hk_seg gens hgens J hJ hspan n c) τ
  rw [cechDiff_apply_eq M_str 1]
  change _ = ∑ i : Fin 3, ((-1 : ℂ) ^ (i : ℕ)) •
    LocDegZero.resMap M_str τ i (strictLerayPull1 M hk_seg gens hgens J hJ hspan n c (face τ i))
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow]
  dsimp only [strictLerayPull2, LinearMap.coe_mk, AddHom.coe_mk]
  set i₀ := projVertex hk_seg (τ 0)
  set i₁ := projVertex hk_seg (τ 1)
  set i₂ := projVertex hk_seg (τ 2)
  have hpull_tri : ∀ (a b d : Fin (M.N + 1)) (hab : a < b) (hbd : b < d)
      (hr : Set.range (fun l : Fin 3 => projVertex hk_seg (τ l)) = Set.range (triSimplex a b d hab hbd))
      (l₀ l₁ l₂ : Fin 3) (hv₀ : projVertex hk_seg (τ l₀) = a) (hv₁ : projVertex hk_seg (τ l₁) = b)
      (hv₂ : projVertex hk_seg (τ l₂) = d)
      (hf₀ : Set.range (fun i : Fin 2 => projVertex hk_seg (face τ l₀ i)) = Set.range (edgeSimplex b d hbd))
      (hf₁ : Set.range (fun i : Fin 2 => projVertex hk_seg (face τ l₁ i)) = Set.range (edgeSimplex a d (lt_trans hab hbd)))
      (hf₂ : Set.range (fun i : Fin 2 => projVertex hk_seg (face τ l₂ i)) = Set.range (edgeSimplex a b hab)),
      strictPullLoc M hk_seg gens hgens J hJ hspan n τ (triSimplex a b d hab hbd) hr
        (cechDiff M_base 1 c (triSimplex a b d hab hbd)) =
      LocDegZero.resMap M_str τ l₀
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l₀) (edgeSimplex b d hbd) hf₀ (c (edgeSimplex b d hbd))) -
      LocDegZero.resMap M_str τ l₁
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l₁) (edgeSimplex a d (lt_trans hab hbd)) hf₁ (c (edgeSimplex a d (lt_trans hab hbd)))) +
      LocDegZero.resMap M_str τ l₂
        (strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l₂) (edgeSimplex a b hab) hf₂ (c (edgeSimplex a b hab))) := by
    intro a b d hab hbd hr l₀ l₁ l₂ hv₀ hv₁ hv₂ hf₀ hf₁ hf₂
    rw [cechDiff_apply_eq M_base 1]
    change strictPullLoc M hk_seg gens hgens J hJ hspan n τ (triSimplex a b d hab hbd) hr
        (∑ r : Fin 3, ((-1 : ℂ) ^ (r : ℕ)) •
          LocDegZero.resMap M_base (triSimplex a b d hab hbd) r (c (face (triSimplex a b d hab hbd) r))) = _
    simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul, Fin.val_two, even_two, Even.neg_pow, one_pow, map_add, map_neg]
    have hcongr1 : ∀ (σ₁ σ₂ : Simplex M.N 1) (hσ : σ₁ = σ₂)
        (l : Fin 3) (hr₁ : Set.range (fun i : Fin 2 => projVertex hk_seg (face τ l i)) = Set.range σ₁)
        (hr₂ : Set.range (fun i : Fin 2 => projVertex hk_seg (face τ l i)) = Set.range σ₂),
        strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l) σ₁ hr₁ (c σ₁) =
        strictPullLoc M hk_seg gens hgens J hJ hspan n (face τ l) σ₂ hr₂ (c σ₂) := by
      rintro _ _ rfl _ _ _; rfl
    have hr0 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ l₀
      (triSimplex a b d hab hbd) 0 hr
      (by rw [face_triSimplex_zero]; exact hf₀) hv₀ (c (face (triSimplex a b d hab hbd) 0))
    have hr1 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ l₁
      (triSimplex a b d hab hbd) 1 hr
      (by rw [face_triSimplex_one]; exact hf₁) hv₁ (c (face (triSimplex a b d hab hbd) 1))
    have hr2 := resMap_strictPullLoc_eq_strictPullLoc_resMap M hk_seg gens hgens J hJ hspan n τ l₂
      (triSimplex a b d hab hbd) 2 hr
      (by rw [face_triSimplex_two]; exact hf₂) hv₂ (c (face (triSimplex a b d hab hbd) 2))
    rw [← hr0, ← hr1, ← hr2,
        hcongr1 _ _ (face_triSimplex_zero a b d hab hbd) l₀ _ hf₀,
        hcongr1 _ _ (face_triSimplex_one a b d hab hbd) l₁ _ hf₁,
        hcongr1 _ _ (face_triSimplex_two a b d hab hbd) l₂ _ hf₂, sub_eq_add_neg]
  by_cases h01 : i₀ < i₁
  · by_cases h12 : i₁ < i₂
    · have h02 : i₀ < i₂ := lt_trans h01 h12
      rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_left_of_eq_true (eq_true h12),
          strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
          strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
          strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01]
      rw [hpull_tri i₀ i₁ i₂ h01 h12 _ 0 1 2 rfl rfl rfl
        (range_pair_eq_edgeSimplex _ i₁ i₂ h12 (Or.inl ⟨rfl, rfl⟩))
        (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))
        (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))]
      abel
    · by_cases h02 : i₀ < i₂
      · by_cases h21 : i₂ < i₁
        · rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_left_of_eq_true (eq_true h02), dite_eq_left_of_eq_true (eq_true h21),
              strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01,
              map_neg]
          rw [hpull_tri i₀ i₂ i₁ h02 h21 _ 0 2 1 rfl rfl rfl
            (range_pair_eq_edgeSimplex _ i₂ i₁ h21 (Or.inr ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))]
          abel
        · have heq : i₁ = i₂ := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_left_of_eq_true (eq_true h02), dite_eq_right_of_eq_false (eq_false h21),
              strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 0) heq,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₁ rfl heq.symm h01,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01,
              map_zero, zero_add]
          have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 1 2
            (edgeSimplex i₀ i₁ h01)
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, heq.symm⟩))
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            heq (c (edgeSimplex i₀ i₁ h01))
          rw [hsame, neg_add_cancel]
      · by_cases h20 : i₂ < i₀
        · have h21 : i₂ < i₁ := lt_trans h20 h01
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_right_of_eq_false (eq_false h02), dite_eq_left_of_eq_true (eq_true h20),
              strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
              strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01,
              map_neg, map_neg]
          rw [hpull_tri i₂ i₀ i₁ h20 h01 _ 2 0 1 rfl rfl rfl
            (range_pair_eq_edgeSimplex _ i₀ i₁ h01 (Or.inl ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₁ h21 (Or.inr ⟨rfl, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))]
          abel
        · have heq : i₀ = i₂ := le_antisymm (not_lt.mp h20) (not_lt.mp h02)
          rw [dite_eq_left_of_eq_true (eq_true h01), dite_eq_right_of_eq_false (eq_false h12),
              dite_eq_right_of_eq_false (eq_false h02), dite_eq_right_of_eq_false (eq_false h20),
              strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₀ rfl heq.symm h01,
              strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 1) heq,
              strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h01,
              map_neg, (LocDegZero.resMap M_str τ 1).map_zero, neg_zero, add_zero]
          have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 0 2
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
            strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
            strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02,
            strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
            map_neg]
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
                strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h12,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, map_neg]
            rw [hpull_tri i₁ i₂ i₀ h12 h20 _ 1 2 0 rfl rfl rfl
              (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₂ h12 (Or.inl ⟨rfl, rfl⟩))]
            abel
          · have heq : i₀ = i₂ := le_antisymm (not_lt.mp h20) (not_lt.mp h02)
            rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_left_of_eq_true (eq_true h10),
                dite_eq_right_of_eq_false (eq_false h02), dite_eq_left_of_eq_true (eq_true h12),
                dite_eq_right_of_eq_false (eq_false h20),
                strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₀ rfl heq.symm h10,
                strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 1) heq,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, (LocDegZero.resMap M_str τ 1).map_zero, neg_zero, add_zero]
            have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 0 2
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
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₁ i₂ rfl rfl h21,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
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
                strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 0) heq,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₁ rfl heq.symm h10,
                strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 2) i₀ i₁ rfl rfl h10,
                map_neg, map_neg, map_zero, zero_add]
            have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 1 2
              (edgeSimplex i₁ i₀ h10)
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, heq.symm⟩))
              (range_pair_eq_edgeSimplex _ i₁ i₀ h10 (Or.inr ⟨rfl, rfl⟩))
              heq (c (edgeSimplex i₁ i₀ h10))
            rw [hsame, neg_neg, add_neg_cancel]
    · have heq : i₀ = i₁ := le_antisymm (not_lt.mp h10) (not_lt.mp h01)
      rw [dite_eq_right_of_eq_false (eq_false h01), dite_eq_right_of_eq_false (eq_false h10),
          strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 2) heq, map_zero, add_zero]
      by_cases h12 : i₁ < i₂
      · have h02 : i₀ < i₂ := heq.symm ▸ h12
        rw [strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₀ i₂ heq.symm rfl h02,
            strictLerayPull1_of_lt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h02]
        have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 0 1
          (edgeSimplex i₀ i₂ h02)
          (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨heq.symm, rfl⟩))
          (range_pair_eq_edgeSimplex _ i₀ i₂ h02 (Or.inl ⟨rfl, rfl⟩))
          heq (c (edgeSimplex i₀ i₂ h02))
        rw [hsame, add_neg_cancel]
      · by_cases h21 : i₂ < i₁
        · have h20 : i₂ < i₀ := heq.symm ▸ h21
          rw [strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 0) i₀ i₂ heq.symm rfl h20,
              strictLerayPull1_of_gt M hk_seg gens hgens J hJ hspan n c (face τ 1) i₀ i₂ rfl rfl h20,
              map_neg, map_neg]
          have hsame := resMap_strictPullLoc_same_proj M hk_seg gens hgens J hJ hspan n τ 0 1
            (edgeSimplex i₂ i₀ h20)
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨heq.symm, rfl⟩))
            (range_pair_eq_edgeSimplex _ i₂ i₀ h20 (Or.inr ⟨rfl, rfl⟩))
            heq (c (edgeSimplex i₂ i₀ h20))
          rw [hsame, neg_neg, neg_add_cancel]
        · have heq12 : i₁ = i₂ := le_antisymm (not_lt.mp h21) (not_lt.mp h12)
          have heq02 : i₀ = i₂ := heq.trans heq12
          rw [strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 0) heq12,
              strictLerayPull1_of_eq M hk_seg gens hgens J hJ hspan n c (face τ 1) heq02,
              map_zero, map_zero, neg_zero, add_zero]

def strictLerayEdge1 (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (J : Ideal (PolyRing ℂ M.N)) (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J)
    (hspan : Ideal.span (Set.range gens) = J) (n : ℕ) :
    CechH 1 ((subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)) →ₗ[ℂ]
      CechH 1 (strictBlowupModule M gens hgens k_seg n) :=
  cohom1EdgeMap
    (strictLerayPull0 M hk_seg gens hgens J hJ hspan n)
    (strictLerayPull1 M hk_seg gens hgens J hJ hspan n)
    (strictLerayPull2 M hk_seg gens hgens J hJ hspan n)
    (strictLerayPull_comm0 M hk_seg gens hgens J hJ hspan n)
    (strictLerayPull_comm1 M hk_seg gens hgens J hJ hspan n)

lemma mem_subvarietyBaseModule_piece_of_mul_eq
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {dx dg : ℕ} (x : PolyRing ℂ M.N ⧸ baseModelIdeal M)
    (g h : PolyRing ℂ M.N) (hg : g.IsHomogeneous dg)
    (hg_ne : Ideal.Quotient.mk (baseModelIdeal M) g ≠ 0)
    (hh : h.IsHomogeneous (dx + dg))
    (hmul : x * Ideal.Quotient.mk (baseModelIdeal M) g = Ideal.Quotient.mk (baseModelIdeal M) h) :
    x ∈ (subvarietyBaseModule M).piece (dx : ℤ) := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  let R_bar := PolyRing ℂ M.N ⧸ baseModelIdeal M
  let B := subvarietyBaseModule M
  let projB : ℤ → R_bar → R_bar := fun d y => B.proj d y
  let projP : ℤ → PolyRing ℂ M.N → PolyRing ℂ M.N := fun e p =>
    (GradedSModule.polyModule ℂ M.N).proj e p
  have hproj_mul : ∀ d : ℤ,
      projB (d + (dg : ℤ)) (x * Ideal.Quotient.mk (baseModelIdeal M) g) =
      projB d x * Ideal.Quotient.mk (baseModelIdeal M) g := by
    intro d
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    have hmul_comp : ∀ e : ℤ,
        projB e (Ideal.Quotient.mk (baseModelIdeal M) (f * g)) =
        Ideal.Quotient.mk (baseModelIdeal M) (projP e (f * g)) :=
      fun _ => rfl
    change projB (d + (dg : ℤ)) (Ideal.Quotient.mk (baseModelIdeal M) (f * g)) = _
    rw [hmul_comp]
    have hprojP : ∀ (e : ℤ) (p : PolyRing ℂ M.N),
        projP e p = if 0 ≤ e then MvPolynomial.homogeneousComponent e.toNat p else 0 := fun e p => by
      dsimp only [projP, GradedSModule.polyModule]
      split_ifs <;> rfl
    have hfg : projP (d + (dg : ℤ)) (f * g) = projP d f * g := by
      have hdecomp : f * g = ∑ k ∈ Finset.range (f.totalDegree + 1),
          MvPolynomial.homogeneousComponent k f * g := by
        rw [← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
      rw [hprojP, hprojP]
      by_cases hd0 : 0 ≤ d
      · have hnn : 0 ≤ d + (dg : ℤ) := by omega
        simp only [hnn, hd0, ↓reduceIte]
        rw [hdecomp, map_sum]
        have htoNat : (d + (dg : ℤ)).toNat = d.toNat + dg := by omega
        rw [htoNat]
        by_cases hle : d.toNat < f.totalDegree + 1
        · rw [Finset.sum_eq_single d.toNat]
          · rw [MvPolynomial.homogeneousComponent_of_mem
              ((MvPolynomial.homogeneousComponent_isHomogeneous d.toNat f).mul hg)]; simp
          · intro k _ hne
            have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k f).mul hg
            rw [MvPolynomial.homogeneousComponent_of_mem hhom]
            have hneq : d.toNat + dg ≠ k + dg := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hneq)]
          · intro hnot; exact absurd (Finset.mem_range.mpr hle) hnot
        · have hzero : MvPolynomial.homogeneousComponent d.toNat f = 0 :=
            MvPolynomial.homogeneousComponent_eq_zero d.toNat f (by omega)
          rw [hzero, zero_mul]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k f).mul hg
          rw [MvPolynomial.homogeneousComponent_of_mem hhom]
          have hneq : d.toNat + dg ≠ k + dg := by
            have := Finset.mem_range.mp hk; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hneq)]
      · simp only [hd0, ↓reduceIte, zero_mul]
        split_ifs with hnn
        · rw [hdecomp, map_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k f).mul hg
          rw [MvPolynomial.homogeneousComponent_of_mem hhom]
          have hlt : (d + (dg : ℤ)).toNat < k + dg := by omega
          simp [ne_of_lt hlt]
        · rfl
    rw [hfg, map_mul]
    rfl
  have hzero_ne : ∀ d : ℤ, d ≠ (dx : ℤ) → projB d x = 0 := by
    intro d hne
    have hmul0 : projB d x * Ideal.Quotient.mk (baseModelIdeal M) g = 0 := by
      rw [← hproj_mul d, hmul]
      change Ideal.Quotient.mk (baseModelIdeal M) (projP (d + (dg : ℤ)) h) = 0
      have hproj_h : projP (d + (dg : ℤ)) h = 0 := by
        have hprojP : ∀ (e : ℤ) (p : PolyRing ℂ M.N),
            projP e p = if 0 ≤ e then MvPolynomial.homogeneousComponent e.toNat p else 0 := fun e p => by
          dsimp only [projP, GradedSModule.polyModule]; split_ifs <;> rfl
        rw [hprojP]
        split_ifs with hnn
        · rw [MvPolynomial.homogeneousComponent_of_mem hh]
          have hneq : (d + (dg : ℤ)).toNat ≠ dx + dg := by omega
          simp [hneq]
        · rfl
      rw [hproj_h, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_right hg_ne
  have hsum := B.sum_proj x (insert (dx : ℤ) (B.proj_support x).toFinset)
    (fun d hd => Finset.mem_insert_of_mem ((B.proj_support x).mem_toFinset.mpr hd))
  have hx_eq : x = B.proj (dx : ℤ) x := by
    have hsum' : ∑ d ∈ insert (dx : ℤ) (B.proj_support x).toFinset, B.proj d x = B.proj (dx : ℤ) x := by
      rw [Finset.sum_eq_single (dx : ℤ)]
      · intro d _ hne; exact hzero_ne d hne
      · intro hnot; exact absurd (Finset.mem_insert_self _ _) hnot
    exact hsum.symm.trans hsum'
  rw [hx_eq]
  exact B.proj_mem (dx : ℤ) x

set_option maxHeartbeats 1000000 in
theorem strict_bivariate_leray_edge1_injective
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀ k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N) (hgens : ∀ j, (gens j).IsHomogeneous k₀)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M)
    (hX_ne : ∀ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ∉ baseModelIdeal M)
    (n : ℕ)
    (hrr_bar : ∀ (a : ℕ) (r : PolyRing ℂ M.N ⧸ baseModelIdeal M),
      (∀ j : Fin (M_gen + 1),
        r * (Ideal.Quotient.mk (baseModelIdeal M) (gens j)) ^ a ∈
          (Ideal.map (Ideal.Quotient.mk (baseModelIdeal M))
            (idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)) ^ (a + n)) →
      r ∈ (Ideal.map (Ideal.Quotient.mk (baseModelIdeal M))
            (idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)) ^ n) :
    Function.Injective (strictLerayEdge1 M hk_seg gens hgens
      (idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀)
      (idealTrunc_isGradedSubmodule _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) k₀)
      hspan n) := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  let R_bar := PolyRing ℂ M.N ⧸ baseModelIdeal M
  let mkB := Ideal.Quotient.mk (baseModelIdeal M)
  let J := idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀
  have hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J :=
    idealTrunc_isGradedSubmodule _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) k₀
  let N' := weightedSegreDim M.N M_gen k_seg
  let M_base := (subvarietyIdealModule M (J ^ n) (isGradedSubmodule_pow _ hJ n)).twist (n : ℤ)
  let M_str := strictBlowupModule M gens hgens k_seg n
  have hX_mk_ne : ∀ i : Fin (M.N + 1), mkB (MvPolynomial.X i : PolyRing ℂ M.N) ≠ 0 := fun i h0 =>
    hX_ne i ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change (Submodule.Quotient.mk z : Cohom1 (cechDiff M_base 0) (cechDiff M_base 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change (Submodule.Quotient.mk _ : Cohom1 (cechDiff M_str 0) (cechDiff M_str 1)) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rcases hx with ⟨b, hb_raw⟩
    have hb : cechDiff M_str 0 b = strictLerayPull1 M hk_seg gens hgens J hJ hspan n z.1 := hb_raw
    have hchart : ∀ i : Fin (M.N + 1), ∃ a_i : LocDegZero M_base (vertexSimplex i),
        ∀ j : Fin (M_gen + 1),
          strictPullLoc M hk_seg gens hgens J hJ hspan n
            (vertexSimplex (pureVertex k_seg i j)) (vertexSimplex i)
            (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j))
            a_i = b (vertexSimplex (pureVertex k_seg i j)) := by
      intro i
      have hex_j : ∀ j : Fin (M_gen + 1), ∃ (a_j : ℕ) (u_j : M_str.carrier),
          u_j ∈ M_str.piece (a_j : ℤ) ∧
          (b (vertexSimplex (pureVertex k_seg i j))).val =
            LocalizedModule.mk u_j (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a_j) := by
        intro j
        rcases (b (vertexSimplex (pureVertex k_seg i j))).prop with ⟨a_j, u_j, hu_j, hval⟩
        exact ⟨a_j, u_j, by simpa using hu_j, hval⟩
      choose a_j u_j hu_j hval_j using hex_j
      let a : ℕ := max (n * k₀ + 1) (Finset.univ.sup a_j)
      have ha_nk : n * k₀ ≤ a := le_trans (Nat.le_succ _) (le_max_left _ _)
      have ha_le : ∀ j, a_j j ≤ a := fun j =>
        le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)
      have hnn_a : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (a : ℤ) * (k_seg : ℤ) := by
        simpa using hnn_of_ge_mul' (q := 0) hk_seg ha_nk
      have hA_ex : ∀ j : Fin (M_gen + 1), ∃ A_p : PolyRing ℂ M.N,
          A_p ∈ J ^ (a + n) ∧ A_p.IsHomogeneous (a * (k_seg + k₀) + n) ∧
          (mkB (gens j) = 0 → mkB A_p = 0) ∧
          ∃ (hmem : A_p ∈ J ^ (a + n)) (hhom : A_p.IsHomogeneous (a * (k_seg + k₀) + n)),
            (b (vertexSimplex (pureVertex k_seg i j))).val =
              LocalizedModule.mk
                (liftToStrictBlowup M gens hgens J hspan n a hnn_a A_p hmem hhom)
                (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a) := by
        intro j
        let v_ij := pureVertex k_seg i j
        let u'_j : M_str.carrier := (MvPolynomial.X v_ij ^ (a - a_j j) : PolyRing ℂ N') • u_j j
        have hu'_mem : u'_j ∈ M_str.piece (a : ℤ) := by
          have hsm := M_str.smul_X_pow v_ij (a - a_j j) (a_j j : ℤ) (hu_j j)
          have hdeg : (a_j j : ℤ) + ((a - a_j j : ℕ) : ℤ) = (a : ℤ) := by
            have := ha_le j; omega
          rwa [hdeg] at hsm
        rcases exists_poly_of_strictBlowup_piece M gens hgens J hspan n a hnn_a u'_j hu'_mem with
          ⟨A_raw, hAr_mem, hAr_hom, hAr_eval⟩
        by_cases hgj : mkB (gens j) = 0
        · refine ⟨0, Submodule.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _, fun _ => map_zero _,
            Submodule.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
          rw [hval_j j]
          apply strictLocMk_eq M gens hgens n (vertexSimplex v_ij)
          refine ⟨1, ?_⟩
          simp only [pow_one, simplexProd_vertexSimplex, strictBlowupEval_smul M gens hgens,
            subvarietyProjEvalHom_X]
          dsimp only [v_ij]
          rw [zPoly_pureVertex, map_mul, hgj, mul_zero, map_zero, zero_mul, zero_mul, zero_mul]
        · refine ⟨A_raw, hAr_mem, hAr_hom, fun h => absurd h hgj, hAr_mem, hAr_hom, ?_⟩
          rw [hval_j j]
          apply strictLocMk_eq M gens hgens n (vertexSimplex v_ij)
          refine ⟨0, ?_⟩
          simp only [pow_zero, one_smul, simplexProd_vertexSimplex, strictBlowupEval_smul M gens hgens,
            strictBlowupEval_liftToStrictBlowup, ← hAr_eval]
          dsimp only [u'_j]
          rw [strictBlowupEval_smul M gens hgens,
              map_pow, map_pow, map_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (ha_le j)]
      choose A_p hAp_mem hAp_hom hAp_zero hAp_val_ex using hA_ex
      have hAp_val : ∀ j : Fin (M_gen + 1),
          (b (vertexSimplex (pureVertex k_seg i j))).val =
            LocalizedModule.mk
              (liftToStrictBlowup M gens hgens J hspan n a hnn_a (A_p j) (hAp_mem j) (hAp_hom j))
              (simplexPow ℂ (vertexSimplex (pureVertex k_seg i j)) a) := by
        intro j; rcases hAp_val_ex j with ⟨_, _, hval⟩; exact hval
      have hcompat_lt : ∀ j₁ j₂ : Fin (M_gen + 1),
          pureVertex k_seg i j₁ < pureVertex k_seg i j₂ →
          mkB (gens j₁) ≠ 0 → mkB (gens j₂) ≠ 0 →
          (mkB (gens j₁)) ^ a * mkB (A_p j₂) = (mkB (gens j₂)) ^ a * mkB (A_p j₁) := by
        intro j₁ j₂ hlt hg1 hg2
        let v₁ := pureVertex k_seg i j₁
        let v₂ := pureVertex k_seg i j₂
        let τ : Simplex N' 1 := edgeSimplex v₁ v₂ hlt
        have hdiff0 : cechDiff M_str 0 b τ = 0 := by
          have h1 := congrFun hb τ
          rw [h1]
          dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk]
          have hp0 : projVertex hk_seg (τ 0) = i := projVertex_pureVertex hk_seg i j₁
          have hp1 : projVertex hk_seg (τ 1) = i := projVertex_pureVertex hk_seg i j₂
          simp [hp0, hp1]
        have hres_eq : LocDegZero.resLoc M_str τ 0 (b (face τ 0)).val =
            LocDegZero.resLoc M_str τ 1 (b (face τ 1)).val := by
          rw [cechDiff_apply_eq M_str 0] at hdiff0
          have hdiff0' : (∑ r : Fin 2, ((-1 : ℂ) ^ (r : ℕ)) •
              LocDegZero.resMap M_str τ r (b (face τ r))) = 0 := hdiff0
          simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
            neg_smul] at hdiff0'
          have h1 := congrArg LocDegZero.val hdiff0'
          simp only [LocDegZero.val_add, LocDegZero.val_neg, LocDegZero.val_zero] at h1
          exact add_neg_eq_zero.mp h1
        let u₂ : M_str.carrier := liftToStrictBlowup M gens hgens J hspan n a hnn_a (A_p j₂) (hAp_mem j₂) (hAp_hom j₂)
        let u₁ : M_str.carrier := liftToStrictBlowup M gens hgens J hspan n a hnn_a (A_p j₁) (hAp_mem j₁) (hAp_hom j₁)
        have hcongr_v : ∀ (σ₁ σ₂ : Simplex N' 0) (hσ : σ₁ = σ₂) (u : M_str.carrier),
            (b σ₂).val = LocalizedModule.mk u (simplexPow ℂ σ₂ a) →
            (b σ₁).val = LocalizedModule.mk u (simplexPow ℂ σ₁ a) := by
          rintro _ _ rfl _ h; exact h
        have hb0 := hcongr_v (face τ 0) (vertexSimplex v₂) (face_edgeSimplex_zero v₁ v₂ hlt) u₂ (hAp_val j₂)
        have hb1 := hcongr_v (face τ 1) (vertexSimplex v₁) (face_edgeSimplex_one v₁ v₂ hlt) u₁ (hAp_val j₁)
        rw [hb0, hb1, LocDegZero.resLoc_mk M_str τ 0 a _, LocDegZero.resLoc_mk M_str τ 1 a _] at hres_eq
        have hmk := (@LocalizedModule.mk_eq (PolyRing ℂ N') _ (Submonoid.powers (simplexProd ℂ τ))
          M_str.carrier M_str.addCommGroup.toAddCommMonoid M_str.moduleS _ _ _ _).mp hres_eq
        rcases hmk with ⟨⟨_, t, rfl⟩, ht⟩
        have ht' : (simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a) • ((MvPolynomial.X v₁ ^ a : PolyRing ℂ N') • u₂)) =
            (simplexProd ℂ τ ^ t) • ((simplexProd ℂ τ ^ a) • ((MvPolynomial.X v₂ ^ a : PolyRing ℂ N') • u₁)) := ht
        have heval := congrArg (fun v : M_str.carrier => strictBlowupEval M gens v.1) ht'
        have hτ_eval : subvarietyProjEvalHom M gens k_seg (simplexProd ℂ τ) =
            Polynomial.C (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) * Polynomial.X ^ 2 := by
          unfold simplexProd
          rw [Fin.prod_univ_two, map_mul, edgeSimplex_zero, edgeSimplex_one,
              subvarietyProjEvalHom_X, subvarietyProjEvalHom_X]
          simp only [map_mul]; ring
        simp only [strictBlowupEval_smul M gens hgens, map_pow, hτ_eval, subvarietyProjEvalHom_X,
          u₂, u₁, strictBlowupEval_liftToStrictBlowup] at heval
        have hpoly_eq :
            (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) ^ (t + a) * (mkB (zPoly gens v₁) ^ a * mkB (A_p j₂)) =
            (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) ^ (t + a) * (mkB (zPoly gens v₂) ^ a * mkB (A_p j₁)) := by
          have hlhs :
              (Polynomial.C (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) * Polynomial.X ^ 2) ^ t *
                ((Polynomial.C (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) * Polynomial.X ^ 2) ^ a *
                  ((Polynomial.C (mkB (zPoly gens v₁)) * Polynomial.X) ^ a *
                    (Polynomial.C (mkB (A_p j₂)) * Polynomial.X ^ (a + n)))) =
              Polynomial.C ((mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) ^ (t + a) *
                (mkB (zPoly gens v₁) ^ a * mkB (A_p j₂))) *
                Polynomial.X ^ (2 * t + 2 * a + a + (a + n)) := by
            rw [C_mul_X_pow_pow'', C_mul_X_pow_pow'',
                show (Polynomial.C (mkB (zPoly gens v₁)) * Polynomial.X) ^ a =
                  Polynomial.C (mkB (zPoly gens v₁) ^ a) * Polynomial.X ^ (1 * a) by
                    simpa using C_mul_X_pow_pow'' (mkB (zPoly gens v₁)) 1 a,
                C_mul_X_pow_mul'', C_mul_X_pow_mul'', C_mul_X_pow_mul'']
            refine congrArg₂ (· * ·) (congrArg Polynomial.C ?_) (congrArg (Polynomial.X ^ ·) ?_)
            · rw [pow_add]; ring
            · ring
          have hrhs :
              (Polynomial.C (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) * Polynomial.X ^ 2) ^ t *
                ((Polynomial.C (mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) * Polynomial.X ^ 2) ^ a *
                  ((Polynomial.C (mkB (zPoly gens v₂)) * Polynomial.X) ^ a *
                    (Polynomial.C (mkB (A_p j₁)) * Polynomial.X ^ (a + n)))) =
              Polynomial.C ((mkB (zPoly gens v₁) * mkB (zPoly gens v₂)) ^ (t + a) *
                (mkB (zPoly gens v₂) ^ a * mkB (A_p j₁))) *
                Polynomial.X ^ (2 * t + 2 * a + a + (a + n)) := by
            rw [C_mul_X_pow_pow'', C_mul_X_pow_pow'',
                show (Polynomial.C (mkB (zPoly gens v₂)) * Polynomial.X) ^ a =
                  Polynomial.C (mkB (zPoly gens v₂) ^ a) * Polynomial.X ^ (1 * a) by
                    simpa using C_mul_X_pow_pow'' (mkB (zPoly gens v₂)) 1 a,
                C_mul_X_pow_mul'', C_mul_X_pow_mul'', C_mul_X_pow_mul'']
            refine congrArg₂ (· * ·) (congrArg Polynomial.C ?_) (congrArg (Polynomial.X ^ ·) ?_)
            · rw [pow_add]; ring
            · ring
          rw [hlhs, hrhs] at heval
          have hc := congrArg (fun p : Polynomial R_bar => p.coeff (2 * t + 2 * a + a + (a + n))) heval
          simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
          exact hc
        have hz1_ne : mkB (zPoly gens v₁) ≠ 0 := by
          rw [zPoly_pureVertex, map_mul, map_pow]
          exact mul_ne_zero (pow_ne_zero k_seg (hX_mk_ne i)) hg1
        have hz2_ne : mkB (zPoly gens v₂) ≠ 0 := by
          rw [zPoly_pureVertex, map_mul, map_pow]
          exact mul_ne_zero (pow_ne_zero k_seg (hX_mk_ne i)) hg2
        have hcancel1 : mkB (zPoly gens v₁) ^ a * mkB (A_p j₂) = mkB (zPoly gens v₂) ^ a * mkB (A_p j₁) :=
          mul_left_cancel₀ (pow_ne_zero (t + a) (mul_ne_zero hz1_ne hz2_ne)) hpoly_eq
        rw [zPoly_pureVertex, zPoly_pureVertex, map_mul, map_mul,
            mul_pow, mul_pow, mul_assoc, mul_assoc] at hcancel1
        exact mul_left_cancel₀ (pow_ne_zero a (by rw [map_pow]; exact pow_ne_zero k_seg (hX_mk_ne i))) hcancel1
      have hcompat : ∀ j₁ j₂ : Fin (M_gen + 1),
          (mkB (gens j₁)) ^ a * mkB (A_p j₂) = (mkB (gens j₂)) ^ a * mkB (A_p j₁) := by
        intro j₁ j₂
        by_cases hj12 : j₁ = j₂
        · subst hj12; rfl
        by_cases hg1 : mkB (gens j₁) = 0
        · rw [hg1, zero_pow (by omega : a ≠ 0), zero_mul, hAp_zero j₁ hg1, mul_zero]
        by_cases hg2 : mkB (gens j₂) = 0
        · rw [hg2, zero_pow (by omega : a ≠ 0), zero_mul, hAp_zero j₂ hg2, mul_zero]
        have hvne : pureVertex k_seg i j₁ ≠ pureVertex k_seg i j₂ :=
          fun h => hj12 (pureVertex_injective_right i h)
        rcases lt_or_gt_of_ne hvne with hlt | hgt
        · exact hcompat_lt j₁ j₂ hlt hg1 hg2
        · exact (hcompat_lt j₂ j₁ hgt hg2 hg1).symm
      rcases exists_X_pow_mul_mem_of_compat_pow M hphi P hy₀ d₀ d_aff g hg gens hgens hspan hgen_not
          (fun j => mkB (A_p j))
          (fun j => by
            have h1 : mkB (A_p j) ∈ Ideal.map mkB (J ^ (a + n)) := Ideal.mem_map_of_mem mkB (hAp_mem j)
            dsimp only [J] at h1
            rw [Ideal.map_pow, ← hspan] at h1; exact h1)
          (fun j => ⟨A_p j, hAp_hom j, rfl⟩)
          hcompat i with ⟨M_i, m_i, hm_eq⟩
      have hm_mem_bar : m_i ∈ (Ideal.map mkB J) ^ n :=
        hrr_bar a m_i fun j => by
          rw [hm_eq j]
          have h1 : mkB (A_p j) ∈ (Ideal.map mkB J) ^ (a + n) := by
            rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem mkB (hAp_mem j)
          exact Ideal.mul_mem_left _ _ h1
      have hm_mem_sub : m_i ∈ subvarietyIdealSubmodule M (J ^ n) := by
        rw [mem_subvarietyIdealSubmodule_iff_mem_idealMap, Ideal.map_pow]
        exact hm_mem_bar
      rcases hgen_not with ⟨j₀, hj₀_not⟩
      have hgj₀_ne : mkB (gens j₀) ≠ 0 := fun h0 => hj₀_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      have hm_piece_base : m_i ∈ (subvarietyBaseModule M).piece ((M_i + a * k_seg + n : ℕ) : ℤ) := by
        have hga_hom : (gens j₀ ^ a).IsHomogeneous (a * k₀) := by
          simpa [Nat.mul_comm] using (hgens j₀).pow a
        have hga_ne : mkB (gens j₀ ^ a) ≠ 0 := by rw [map_pow]; exact pow_ne_zero a hgj₀_ne
        have hrhs_hom : ((MvPolynomial.X i : PolyRing ℂ M.N) ^ M_i * A_p j₀).IsHomogeneous
            ((M_i + a * k_seg + n) + a * k₀) := by
          have hX : ((MvPolynomial.X i : PolyRing ℂ M.N) ^ M_i).IsHomogeneous M_i := by
            simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow M_i
          have h := hX.mul (hAp_hom j₀)
          have hdeg : M_i + (a * (k_seg + k₀) + n) = (M_i + a * k_seg + n) + a * k₀ := by ring
          rwa [hdeg] at h
        refine mem_subvarietyBaseModule_piece_of_mul_eq M m_i (gens j₀ ^ a)
          ((MvPolynomial.X i : PolyRing ℂ M.N) ^ M_i * A_p j₀) hga_hom hga_ne hrhs_hom ?_
        rw [map_pow, map_mul, map_pow]
        exact hm_eq j₀
      let u_i : M_base.carrier := ⟨m_i, hm_mem_sub⟩
      have hu_i_piece : u_i ∈ M_base.piece (((M_i + a * k_seg : ℕ) : ℤ) * (0 + 1)) := by
        change m_i ∈ (subvarietyBaseModule M).piece (((M_i + a * k_seg : ℕ) : ℤ) * (0 + 1) + (n : ℤ))
        have hcast : ((M_i + a * k_seg : ℕ) : ℤ) * (0 + 1) + (n : ℤ) =
            ((M_i + a * k_seg + n : ℕ) : ℤ) := by push_cast; ring
        rwa [hcast]
      let a_i : LocDegZero M_base (vertexSimplex i) :=
        LocDegZero.mkFrac (M := M_base) (M_i + a * k_seg) u_i hu_i_piece
      rcases exists_hom_rep_of_subvarietyIdeal_piece M J hJ n 0 (M_i + a * k_seg) u_i hu_i_piece with
        ⟨F_i, hFi_mem, hFi_hom, hFi_mk⟩
      have hnn_Mak : 0 ≤ (n : ℤ) * (1 - (k₀ : ℤ)) + (((M_i + a * k_seg) * (0 + 1) : ℕ) : ℤ) * (k_seg : ℤ) :=
        hnn_of_ge_mul' hk_seg (le_trans ha_nk (le_trans (Nat.le_mul_of_pos_right a hk_seg) (Nat.le_add_left _ M_i)))
      refine ⟨a_i, fun j => ?_⟩
      rw [strictPullLoc_mk M hk_seg gens hgens J hJ hspan n
          (vertexSimplex (pureVertex k_seg i j)) (vertexSimplex i)
          (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j))
          a_i (M_i + a * k_seg) hnn_Mak u_i F_i hFi_mem hFi_hom hFi_mk rfl]
      ext
      rw [hAp_val j]
      dsimp only [strictPullLocMk, LocDegZero.mkFrac]
      apply strictLocMk_eq M gens hgens n (vertexSimplex (pureVertex k_seg i j))
      refine ⟨0, ?_⟩
      simp only [pow_zero, one_smul, strictBlowupEval_smul M gens hgens, map_pow,
        simplexProd_vertexSimplex, subvarietyProjEvalHom_X, zPoly_pureVertex,
        strictBlowupEval_liftToStrictBlowup]
      have hfac_eq : simplexFactor hk_seg gens (vertexSimplex (pureVertex k_seg i j)) =
          (MvPolynomial.X i : PolyRing ℂ M.N) ^ (k_seg - 1) * gens j := by
        unfold simplexFactor; rw [Fin.prod_univ_one]; exact remFactor_pureVertex hk_seg gens i j
      rw [hfac_eq]
      have hX_deg : a + ((M_i + a * k_seg) * (0 + 1) + n) = (M_i + a * k_seg) + (a + n) := by ring
      have hC_eq :
          (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) ^ a *
            mkB (F_i * ((MvPolynomial.X i : PolyRing ℂ M.N) ^ (k_seg - 1) * gens j) ^ (M_i + a * k_seg)) =
          (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) ^ (M_i + a * k_seg) *
            mkB (A_p j) := by
        have hX_exp : k_seg * a + (k_seg - 1) * (M_i + a * k_seg) + M_i = k_seg * (M_i + a * k_seg) := by
          zify [hk_seg]; ring
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        have hFi_m : mkB F_i = m_i := hFi_mk
        rw [hFi_m]
        calc (mkB (MvPolynomial.X i) ^ (k_seg * a) * mkB (gens j) ^ a) *
              (m_i * (mkB (MvPolynomial.X i) ^ ((k_seg - 1) * (M_i + a * k_seg)) *
                mkB (gens j) ^ (M_i + a * k_seg)))
            = mkB (MvPolynomial.X i) ^ (k_seg * a + (k_seg - 1) * (M_i + a * k_seg)) *
                mkB (gens j) ^ (M_i + a * k_seg) * (m_i * mkB (gens j) ^ a) := by
              rw [pow_add]; ring
          _ = mkB (MvPolynomial.X i) ^ (k_seg * a + (k_seg - 1) * (M_i + a * k_seg)) *
                mkB (gens j) ^ (M_i + a * k_seg) * (mkB (MvPolynomial.X i) ^ M_i * mkB (A_p j)) := by
              rw [hm_eq j]
          _ = mkB (MvPolynomial.X i) ^ (k_seg * a + (k_seg - 1) * (M_i + a * k_seg) + M_i) *
                mkB (gens j) ^ (M_i + a * k_seg) * mkB (A_p j) := by
              rw [pow_add]; ring
          _ = mkB (MvPolynomial.X i) ^ (k_seg * (M_i + a * k_seg)) *
                mkB (gens j) ^ (M_i + a * k_seg) * mkB (A_p j) := by
              rw [hX_exp]
      have hpow1 : (Polynomial.C (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) * Polynomial.X) ^ a =
          Polynomial.C ((mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) ^ a) * Polynomial.X ^ a := by
        simpa using C_mul_X_pow_pow'' (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) 1 a
      have hpow2 : (Polynomial.C (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) * Polynomial.X) ^
          (M_i + a * k_seg) =
          Polynomial.C ((mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) ^ (M_i + a * k_seg)) *
            Polynomial.X ^ (M_i + a * k_seg) := by
        simpa using C_mul_X_pow_pow'' (mkB ((MvPolynomial.X i : PolyRing ℂ M.N) ^ k_seg * gens j)) 1 (M_i + a * k_seg)
      rw [hpow1, hpow2, C_mul_X_pow_mul'', C_mul_X_pow_mul'', hC_eq, hX_deg]
    choose a_i ha_i using hchart
    let a_coch : CechCochain M_base 0 := fun σ =>
      have hσ : σ = vertexSimplex (σ 0) := by ext k; fin_cases k; rfl
      hσ ▸ a_i (σ 0)
    have ha_coch_vertex : ∀ i : Fin (M.N + 1), a_coch (vertexSimplex i) = a_i i := fun _ => rfl
    refine ⟨a_coch, ?_⟩
    funext σ
    rcases hgen_not with ⟨j₀, hj₀_not⟩
    have hltσ : σ 0 < σ 1 := σ.strictMono (by decide : (0 : Fin 2) < 1)
    let v₀ := pureVertex k_seg (σ 0) j₀
    let v₁ := pureVertex k_seg (σ 1) j₀
    have hv_ne : v₀ ≠ v₁ := pureVertex_ne_of_ne_left hk_seg (ne_of_lt hltσ) j₀ j₀
    have hcomm_a := LinearMap.congr_fun (strictLerayPull_comm0 M hk_seg gens hgens J hJ hspan n) a_coch
    simp only [LinearMap.comp_apply] at hcomm_a
    have hpull_eq_b : ∀ i : Fin (M.N + 1),
        strictLerayPull0 M hk_seg gens hgens J hJ hspan n a_coch (vertexSimplex (pureVertex k_seg i j₀)) =
        b (vertexSimplex (pureVertex k_seg i j₀)) := by
      intro i
      dsimp only [strictLerayPull0, LinearMap.coe_mk, AddHom.coe_mk]
      have hp : projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) 0) = i :=
        projVertex_pureVertex hk_seg i j₀
      have hcongr : ∀ (i' : Fin (M.N + 1)) (hi' : i' = i)
          (hr₁ : Set.range (fun l => projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) l)) =
            Set.range (vertexSimplex i'))
          (hr₂ : Set.range (fun l => projVertex hk_seg (vertexSimplex (pureVertex k_seg i j₀) l)) =
            Set.range (vertexSimplex i)),
          strictPullLoc M hk_seg gens hgens J hJ hspan n (vertexSimplex (pureVertex k_seg i j₀)) (vertexSimplex i') hr₁
            (a_coch (vertexSimplex i')) =
          strictPullLoc M hk_seg gens hgens J hJ hspan n (vertexSimplex (pureVertex k_seg i j₀)) (vertexSimplex i) hr₂
            (a_coch (vertexSimplex i)) := by
        rintro _ rfl _ _; rfl
      rw [hcongr _ hp _ (range_single_eq_vertexSimplex _ _ (projVertex_pureVertex hk_seg i j₀)),
          ha_coch_vertex i]
      exact ha_i i j₀
    rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
    · let τ : Simplex N' 1 := edgeSimplex v₀ v₁ hv_lt
      have hτ_eq : strictLerayPull1 M hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 a_coch) τ =
          strictLerayPull1 M hk_seg gens hgens J hJ hspan n z.1 τ := by
        rw [hcomm_a, ← hb, cechDiff_apply_eq M_str 0, cechDiff_apply_eq M_str 0]
        refine Finset.sum_congr rfl fun k _ => ?_
        fin_cases k
        · dsimp only
          have hfeq : strictLerayPull0 M hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨0, by decide⟩) =
              b (face τ ⟨0, by decide⟩) := by
            rw [show face τ ⟨0, by decide⟩ = vertexSimplex v₁ from face_edgeSimplex_zero v₀ v₁ hv_lt]
            exact hpull_eq_b (σ 1)
          rw [hfeq]
        · dsimp only
          have hfeq : strictLerayPull0 M hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨1, by decide⟩) =
              b (face τ ⟨1, by decide⟩) := by
            rw [show face τ ⟨1, by decide⟩ = vertexSimplex v₀ from face_edgeSimplex_one v₀ v₁ hv_lt]
            exact hpull_eq_b (σ 0)
          rw [hfeq]
      dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk] at hτ_eq
      have hp0 : projVertex hk_seg (τ 0) = σ 0 := projVertex_pureVertex hk_seg (σ 0) j₀
      have hp1 : projVertex hk_seg (τ 1) = σ 1 := projVertex_pureVertex hk_seg (σ 1) j₀
      have hlt_τ : projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by rw [hp0, hp1]; exact hltσ
      simp only [hlt_τ, ↓reduceDIte] at hτ_eq
      have hσ_e : edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) hlt_τ = σ := by
        ext k; fin_cases k <;> simp [hp0, hp1]
      have hinj := strictPullLoc_injective M hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 0)) (projVertex hk_seg (τ 1)) hlt_τ)
        (range_pair_eq_edgeSimplex _ _ _ hlt_τ (Or.inl ⟨rfl, rfl⟩))
        (fun l => by fin_cases l <;> simpa [τ, v₀, v₁, pureVertex] using hj₀_not) hX_ne
      have hres := hinj hτ_eq
      rwa [hσ_e] at hres
    · let τ : Simplex N' 1 := edgeSimplex v₁ v₀ hv_gt
      have hτ_eq : strictLerayPull1 M hk_seg gens hgens J hJ hspan n (cechDiff M_base 0 a_coch) τ =
          strictLerayPull1 M hk_seg gens hgens J hJ hspan n z.1 τ := by
        rw [hcomm_a, ← hb, cechDiff_apply_eq M_str 0, cechDiff_apply_eq M_str 0]
        refine Finset.sum_congr rfl fun k _ => ?_
        fin_cases k
        · dsimp only
          have hfeq : strictLerayPull0 M hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨0, by decide⟩) =
              b (face τ ⟨0, by decide⟩) := by
            rw [show face τ ⟨0, by decide⟩ = vertexSimplex v₀ from face_edgeSimplex_zero v₁ v₀ hv_gt]
            exact hpull_eq_b (σ 0)
          rw [hfeq]
        · dsimp only
          have hfeq : strictLerayPull0 M hk_seg gens hgens J hJ hspan n a_coch (face τ ⟨1, by decide⟩) =
              b (face τ ⟨1, by decide⟩) := by
            rw [show face τ ⟨1, by decide⟩ = vertexSimplex v₁ from face_edgeSimplex_one v₁ v₀ hv_gt]
            exact hpull_eq_b (σ 1)
          rw [hfeq]
      dsimp only [strictLerayPull1, LinearMap.coe_mk, AddHom.coe_mk] at hτ_eq
      have hp0 : projVertex hk_seg (τ 0) = σ 1 := projVertex_pureVertex hk_seg (σ 1) j₀
      have hp1 : projVertex hk_seg (τ 1) = σ 0 := projVertex_pureVertex hk_seg (σ 0) j₀
      have hnot : ¬ projVertex hk_seg (τ 0) < projVertex hk_seg (τ 1) := by
        rw [hp0, hp1]; exact not_lt.mpr (le_of_lt hltσ)
      have hgt_τ : projVertex hk_seg (τ 1) < projVertex hk_seg (τ 0) := by
        rw [hp0, hp1]; exact hltσ
      simp only [hnot, hgt_τ, ↓reduceDIte, neg_inj] at hτ_eq
      have hσ_e : edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) hgt_τ = σ := by
        ext k; fin_cases k <;> simp [hp0, hp1]
      have hinj := strictPullLoc_injective M hk_seg gens hgens J hJ hspan n τ
        (edgeSimplex (projVertex hk_seg (τ 1)) (projVertex hk_seg (τ 0)) hgt_τ)
        (range_pair_eq_edgeSimplex _ _ _ hgt_τ (Or.inr ⟨rfl, rfl⟩))
        (fun l => by fin_cases l <;> simpa [τ, v₀, v₁, pureVertex] using hj₀_not) hX_ne
      have hres := hinj hτ_eq
      rwa [hσ_e] at hres

theorem subvariety_cechH1_subsingleton_of_idealTrunc_pow
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (J₁ : Ideal (PolyRing ℂ M.N)) (hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J₁)
    (k₀ n : ℕ) (d : ℤ)
    (hH1 : Subsingleton (CechH 1
      ((subvarietyIdealModule M ((idealTrunc J₁ k₀) ^ n)
        (isGradedSubmodule_pow _ (idealTrunc_isGradedSubmodule J₁ hJ₁ k₀) n)).twist d))) :
    Subsingleton (CechH 1
      ((subvarietyIdealModule M (J₁ ^ n) (isGradedSubmodule_pow _ hJ₁ n)).twist d)) := by
  let J_tr := idealTrunc J₁ k₀
  have hJ_tr : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J_tr :=
    idealTrunc_isGradedSubmodule J₁ hJ₁ k₀
  let M₁ := (subvarietyIdealModule M (J_tr ^ n) (isGradedSubmodule_pow _ hJ_tr n)).twist d
  let M₂ := (subvarietyIdealModule M (J₁ ^ n) (isGradedSubmodule_pow _ hJ₁ n)).twist d
  have hle : J_tr ^ n ≤ J₁ ^ n := by
    clear M₁ M₂ hH1
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih (idealTrunc_le J₁ k₀)
  let ι : GradedSHom M₁ M₂ :=
    { toLinearMap :=
        { toFun := fun x => ⟨x.1, Submodule.map_mono hle x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_piece := fun _ _ hx => hx }
  have hι_inj : Function.Injective ι := fun x y hxy =>
    Subtype.ext (congrArg (fun z : M₂.carrier => z.1) hxy)
  have hloc_bij : ∀ (s : ℕ) (σ : Simplex M.N s), Function.Bijective (LocDegZero.map ι σ) := by
    intro s σ
    refine ⟨locDegZero_map_injective ι hι_inj σ, fun y => ?_⟩
    rcases y.prop with ⟨k, u, hu, hval⟩
    rcases (mem_subvarietyIdealSubmodule_iff M (J₁ ^ n) u.1).mp u.2 with ⟨f, hf, hfu⟩
    let E : ℕ := n * k₀
    have hmul_tr : (simplexProd ℂ σ) ^ E * f ∈ J_tr ^ n := by
      have hdiv : ∃ Q : PolyRing ℂ M.N, simplexProd ℂ σ = MvPolynomial.X (σ 0) * Q := by
        refine ⟨∏ j ∈ Finset.univ.erase (0 : Fin (s + 1)), MvPolynomial.X (σ j), ?_⟩
        unfold simplexProd
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (MvPolynomial.X (σ j) : PolyRing ℂ M.N))
          (Finset.mem_univ 0)]
      rcases hdiv with ⟨Q, hQ⟩
      rw [hQ, mul_pow, mul_comm (MvPolynomial.X (σ 0) ^ E), mul_assoc]
      exact Ideal.mul_mem_left _ _ (X_pow_mul_mem_idealTrunc_pow J₁ k₀ (σ 0) n hf)
    have hsu_mem : ((simplexProd ℂ σ) ^ E • u).1 ∈ subvarietyIdealSubmodule M (J_tr ^ n) := by
      refine (mem_subvarietyIdealSubmodule_iff M (J_tr ^ n) _).mpr ⟨(simplexProd ℂ σ) ^ E * f, hmul_tr, ?_⟩
      let u_bar : PolyRing ℂ M.N ⧸ baseModelIdeal M := u.1
      have hu_eq : Ideal.Quotient.mk (baseModelIdeal M) f = u_bar := hfu
      change Ideal.Quotient.mk (baseModelIdeal M) ((simplexProd ℂ σ) ^ E * f) =
        Ideal.Quotient.mk (baseModelIdeal M) ((simplexProd ℂ σ) ^ E) * u_bar
      rw [map_mul, hu_eq]
    let u₁ : M₁.carrier := ⟨((simplexProd ℂ σ) ^ E • u).1, hsu_mem⟩
    have hu₁_piece : u₁ ∈ M₁.piece (((k + E : ℕ) : ℤ) * (s + 1)) := by
      have hsm := LocDegZero.smul_simplexProd_pow (M := M₂) (σ := σ) E ((k : ℤ) * (s + 1)) hu
      have hdeg : (k : ℤ) * (s + 1) + (E : ℤ) * (s + 1) = ((k + E : ℕ) : ℤ) * (s + 1) := by
        push_cast; ring
      rwa [hdeg] at hsm
    refine ⟨LocDegZero.mkFrac (M := M₁) (k + E) u₁ hu₁_piece, ?_⟩
    ext
    change LocDegZero.mapLoc ι σ (LocalizedModule.mk u₁ (simplexPow ℂ σ (k + E))) = y.val
    rw [LocDegZero.mapLoc_mk, hval, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, coe_simplexPow, one_smul]
    apply Subtype.ext
    change (simplexProd ℂ σ ^ k • (simplexProd ℂ σ ^ E • u)).1 = (simplexProd ℂ σ ^ (k + E) • u).1
    rw [smul_smul, ← pow_add]
  have hcm_bij : ∀ s : ℕ, Function.Bijective (cechMap ι s) := fun s =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij s σ).1 (congrFun h σ),
     fun c => by
       have hsurj : ∀ σ, ∃ a, LocDegZero.map ι σ a = c σ := fun σ => (hloc_bij s σ).2 (c σ)
       choose a ha using hsurj
       exact ⟨a, funext ha⟩⟩
  refine ⟨fun x y => ?_⟩
  induction x using cechH_succ_ind with
  | h cx =>
  induction y using cechH_succ_ind with
  | h cy =>
  rcases (hcm_bij 1).2 cx.1 with ⟨a₁, ha₁⟩
  rcases (hcm_bij 1).2 cy.1 with ⟨a₂, ha₂⟩
  have hcoc₁ : cechDiff M₁ 1 a₁ = 0 := by
    apply (hcm_bij 2).1; rw [cechMap_cechDiff, ha₁, cx.2, map_zero]
  have hcoc₂ : cechDiff M₁ 1 a₂ = 0 := by
    apply (hcm_bij 2).1; rw [cechMap_cechDiff, ha₂, cy.2, map_zero]
  have heq : (cechHMk ⟨a₁, hcoc₁⟩ : CechH 1 M₁) = cechHMk ⟨a₂, hcoc₂⟩ :=
    @Subsingleton.elim _ hH1 _ _
  rw [cechHMk_eq_mk] at heq
  rcases heq with ⟨b, hb⟩
  rw [cechHMk_eq_mk]
  refine ⟨cechMap ι 0 b, ?_⟩
  rw [← cechMap_cechDiff, hb, map_sub, ha₁, ha₂]

/-- **Required Theorem 3 (`subvariety_leray_edge1_injective`):**
Eventual `CechH 1` vanishing on `bihomSliceModule (subvarietyBlowupIdeal M gens k_seg) _ k_seg (n*(1-k₀)) n`
implies eventual `CechH 1` vanishing on `((I_base + J₁^n) / I_base)(n)` inside `PolyRing ℂ M.N ⧸ I_base`. -/
theorem subvariety_leray_edge1_injective
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    {k₀_gen k_seg : ℕ} (hk_seg : 1 ≤ k_seg)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M)
    (hX_ne : ∀ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ∉ baseModelIdeal M)
    (hH1_sub : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule (subvarietyBlowupIdeal M gens k_seg)
        (isBihomogeneousIdeal_subvarietyBlowupIdeal M gens hgens k_seg)
        k_seg ((n : ℤ) * (1 - (k₀_gen : ℤ))) (n : ℤ)))) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁,
      Subsingleton (CechH 1
        ((subvarietyIdealModule M ((concreteCentreIdeal M P d₀ d_aff g 1) ^ n)
          (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n)).twist
          (n : ℤ))) := by
  have : (baseModelIdeal M).IsPrime := baseModelIdeal_isPrime M
  have : IsDomain (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isDomain (baseModelIdeal M)
  have : IsNoetherianRing (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.Quotient.isNoetherianRing _
  let J₁ := concreteCentreIdeal M P d₀ d_aff g 1
  have hJ₁ : IsGradedSubmodule (GradedSModule.polyModule ℂ M.N) J₁ :=
    concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1
  let J_tr := idealTrunc J₁ k₀_gen
  let mkB := Ideal.Quotient.mk (baseModelIdeal M)
  let gens_bar : Fin (M_gen + 1) → PolyRing ℂ M.N ⧸ baseModelIdeal M := fun j => mkB (gens j)
  let J_bar : Ideal (PolyRing ℂ M.N ⧸ baseModelIdeal M) := Ideal.map mkB J_tr
  have hspan_bar : Ideal.span (Set.range gens_bar) = J_bar := by
    dsimp only [J_bar, J_tr, gens_bar]
    rw [← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  have hgen_bar_ne : ∃ j₀ : Fin (M_gen + 1), gens_bar j₀ ≠ 0 := by
    rcases hgen_not with ⟨j₀, hj₀⟩
    exact ⟨j₀, fun h0 => hj₀ ((Ideal.Quotient.eq_zero_iff_mem).mp h0)⟩
  rcases strictTransform_cechH1_subsingleton_of_subvarietyBlowupIdeal M P d₀ d_aff g hg hk_seg
      gens hgens hspan hH1_sub with ⟨n_str, hn_str⟩
  have hJ_bar_ne : J_bar ≠ ⊥ := by
    intro hbot
    rcases hgen_bar_ne with ⟨j₀, hj₀⟩
    have hmem : gens_bar j₀ ∈ J_bar := by rw [← hspan_bar]; exact Ideal.subset_span ⟨j₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hj₀ hmem
  rcases exists_ratliff_rush_threshold_domain J_bar hJ_bar_ne with ⟨n_rr, hn_rr⟩
  refine ⟨max n_str n_rr, fun n hn => ?_⟩
  have hn_s : n_str ≤ n := le_trans (le_max_left _ _) hn
  have hn_r : n_rr ≤ n := le_trans (le_max_right _ _) hn
  have hH1_str := hn_str n hn_s
  have hrr_n : ∀ (a : ℕ) (r : PolyRing ℂ M.N ⧸ baseModelIdeal M),
      (∀ j : Fin (M_gen + 1), r * gens_bar j ^ a ∈ J_bar ^ (a + n)) → r ∈ J_bar ^ n :=
    fun a r hr => hn_rr n hn_r ((M_gen + 1) * a) r
      (mul_mem_pow_of_forall_mul_gen_pow_mem gens_bar hspan_bar hr)
  have hedge := strict_bivariate_leray_edge1_injective M hphi P hy₀ d₀ d_aff g hg hk_seg
    gens hgens hspan hgen_not hX_ne n hrr_n
  have hH1_tr : Subsingleton (CechH 1
      ((subvarietyIdealModule M (J_tr ^ n)
        (isGradedSubmodule_pow _ (idealTrunc_isGradedSubmodule J₁ hJ₁ k₀_gen) n)).twist (n : ℤ))) :=
    ⟨fun a b => hedge (@Subsingleton.elim _ hH1_str _ _)⟩
  exact subvariety_cechH1_subsingleton_of_idealTrunc_pow M J₁ hJ₁ k₀_gen n (n : ℤ) hH1_tr

end SubvarietyLerayEdgeMap

/-! ### Section 5: Subvariety Jet Surjectivity (`canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero`) -/

section SubvarietyJetSurjectivity

open EllipticLog.FormalToUnifEquiv

variable {A_c B_c : ℂ} {m M_gen : ℕ}
variable {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}

/-- `baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n` is a graded submodule of `S`. -/
lemma isGradedSubmodule_base_sup_pow
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ M.N)
      (baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n) :=
  isGradedSubmodule_sup (baseModelIdeal_isGradedSubmodule M)
    (isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n)

/-- `baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n ≤ concreteCentreIdeal M P d₀ d_aff g n`. -/
lemma base_sup_pow_le_concreteCentreIdeal
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ) :
    baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n ≤
      concreteCentreIdeal M P d₀ d_aff g n :=
  sup_le (baseModelIdeal_le_concreteCentreIdeal_pow M P d₀ d_aff g n)
    (concreteCentreIdeal_pow_le M P d₀ d_aff g n)

/-- Affine-chart restriction map from `CechH0 ((S ⧸ (I_base ⊔ J₁^n))(n))` to
`Π lam, R_EA ⧸ (centreWeightedIdeal (P lam) ... ^ n)`. -/
def globalQuotToLocalSub (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (c : CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ M.N)
      (baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
      (isGradedSubmodule_base_sup_pow M P d₀ d_aff g n)).twist (n : ℤ))) :
    ∀ lam : Λ, R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) :=
  let I_sub := baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n
  let hI_sub := isGradedSubmodule_base_sup_pow M P d₀ d_aff g n
  let σ₀ : Simplex M.N 0 := vertexSimplex 0
  let hrep := (c.1 σ₀).prop
  let k := hrep.choose
  let q := hrep.choose_spec.choose
  let hq_mem := hrep.choose_spec.choose_spec.1
  let p := (exists_hom_rep_of_mem_gradedQuotient_twist I_sub hI_sub n k q hq_mem).choose
  fun lam => Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p)

lemma globalQuotToLocalSub_eq_of_rep (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {Λ : Type*} (P : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ) (n : ℕ)
    (c : CechH0 ((gradedQuotient (GradedSModule.polyModule ℂ M.N)
      (baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
      (isGradedSubmodule_base_sup_pow M P d₀ d_aff g n)).twist (n : ℤ)))
    (k : ℕ) (p : PolyRing ℂ M.N) (hp : p.IsHomogeneous (k + n))
    (hval : (c.1 (vertexSimplex 0)).val =
      LocalizedModule.mk
        (mkGradedQuot (baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n)
          (isGradedSubmodule_base_sup_pow M P d₀ d_aff g n) (n : ℤ) p)
        (simplexPow ℂ (vertexSimplex 0) k)) :
    globalQuotToLocalSub M P d₀ d_aff g n c =
      fun lam => Ideal.Quotient.mk
        (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n) (M.phi p) := by
  let I_sub := baseModelIdeal M ⊔ concreteCentreIdeal M P d₀ d_aff g 1 ^ n
  let hI_sub := isGradedSubmodule_base_sup_pow M P d₀ d_aff g n
  let J_n := concreteCentreIdeal M P d₀ d_aff g n
  let hle : I_sub ≤ J_n := base_sup_pow_le_concreteCentreIdeal M P d₀ d_aff g n
  let σ₀ : Simplex M.N 0 := vertexSimplex 0
  let hrep := (c.1 σ₀).prop
  let k₁ := hrep.choose
  let q₁ := hrep.choose_spec.choose
  let hq₁_mem := hrep.choose_spec.choose_spec.1
  let hq₁_val := hrep.choose_spec.choose_spec.2
  let hp₁_ex := exists_hom_rep_of_mem_gradedQuotient_twist I_sub hI_sub n k₁ q₁ hq₁_mem
  let p₁ := hp₁_ex.choose
  have hp₁_hom : p₁.IsHomogeneous (k₁ + n) := hp₁_ex.choose_spec.1
  have hp₁_mk : mkGradedQuot I_sub hI_sub (n : ℤ) p₁ = q₁ := hp₁_ex.choose_spec.2
  have heq_loc :
      LocalizedModule.mk (mkGradedQuot I_sub hI_sub (n : ℤ) p₁) (simplexPow ℂ σ₀ k₁) =
      LocalizedModule.mk (mkGradedQuot I_sub hI_sub (n : ℤ) p) (simplexPow ℂ σ₀ k) := by
    rw [hp₁_mk]
    exact hq₁_val.symm.trans hval
  rw [LocalizedModule.mk_eq] at heq_loc
  rcases heq_loc with ⟨⟨_, t, rfl⟩, ht⟩
  have hmem_J :
      (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
          (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p) ∈ J_n := by
    apply hle
    have ht1 : (simplexProd ℂ σ₀ ^ t) •
        ((simplexProd ℂ σ₀ ^ k) • (Submodule.Quotient.mk p₁ : PolyRing ℂ M.N ⧸ I_sub)) =
        (simplexProd ℂ σ₀ ^ t) •
        ((simplexProd ℂ σ₀ ^ k₁) • (Submodule.Quotient.mk p : PolyRing ℂ M.N ⧸ I_sub)) := ht
    rw [simplexProd_vertexSimplex] at ht1
    have h0 : (Submodule.Quotient.mk
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
          ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
            (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)) : PolyRing ℂ M.N ⧸ I_sub) = 0 := by
      rw [mul_sub, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ht1
    exact (Submodule.Quotient.mk_eq_zero I_sub).mp h0
  have hhom :
      ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
        ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
          (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)).IsHomogeneous (t + (k + (k₁ + n))) := by
    have hX : ∀ e : ℕ, ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ e).IsHomogeneous e := fun e => by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (M.N + 1))).pow e
    have h1 := (hX k).mul hp₁_hom
    have h2 : ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p).IsHomogeneous (k + (k₁ + n)) := by
      have h := (hX k₁).mul hp
      have hdeg : k₁ + (k + n) = k + (k₁ + n) := by ring
      rwa [hdeg] at h
    exact (hX t).mul (h1.sub h2)
  have hphi_mem := (mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hhom).mp hmem_J
  funext lam
  have hlam : M.phi ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ t *
      ((MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k * p₁ -
        (MvPolynomial.X 0 : PolyRing ℂ M.N) ^ k₁ * p)) ∈
      centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n :=
    (Submodule.mem_iInf _).mp hphi_mem lam
  simp only [map_mul, map_sub, map_pow, M.phi_X_zero, one_pow, one_mul] at hlam
  exact Ideal.Quotient.eq.mpr hlam

theorem globalQuotToLocalSub_surjective (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Function.Surjective (globalQuotToLocalSub M P d₀ d_aff g n) := by
  let J₁_pow := concreteCentreIdeal M P d₀ d_aff g 1 ^ n
  let hJ₁_pow := isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n
  let I_sub := baseModelIdeal M ⊔ J₁_pow
  let hI_sub := isGradedSubmodule_base_sup_pow M P d₀ d_aff g n
  let q_map : GradedSHom
      ((gradedQuotient (GradedSModule.polyModule ℂ M.N) J₁_pow hJ₁_pow).twist (n : ℤ))
      ((gradedQuotient (GradedSModule.polyModule ℂ M.N) I_sub hI_sub).twist (n : ℤ)) :=
    { toLinearMap := Submodule.factor (le_sup_right : J₁_pow ≤ I_sub)
      map_piece := fun d x hx => by
        rcases hx with ⟨f, hf, rfl⟩
        exact ⟨f, hf, rfl⟩ }
  intro y
  rcases globalQuotToLocalPowTwist_surjective M hphi P hP d₀ d_aff g hg n n y with ⟨c, hc⟩
  refine ⟨cechH0Map q_map c, ?_⟩
  rcases (c.1 (vertexSimplex 0)).prop with ⟨k, q, hq_mem, hq_val⟩
  rcases exists_hom_rep_of_mem_gradedQuotient_twist J₁_pow hJ₁_pow n k q hq_mem with ⟨p, hp_hom, hp_mk⟩
  have hval_c : (c.1 (vertexSimplex 0)).val =
      LocalizedModule.mk (mkGradedQuot J₁_pow hJ₁_pow (n : ℤ) p) (simplexPow ℂ (vertexSimplex 0) k) := by
    rw [hq_val, hp_mk]
  have hval_qc : ((cechH0Map q_map c).1 (vertexSimplex 0)).val =
      LocalizedModule.mk (mkGradedQuot I_sub hI_sub (n : ℤ) p) (simplexPow ℂ (vertexSimplex 0) k) := by
    change LocDegZero.mapLoc q_map (vertexSimplex 0) (c.1 (vertexSimplex 0)).val = _
    rw [hval_c, LocDegZero.mapLoc_mk]
    rfl
  rw [globalQuotToLocalSub_eq_of_rep M P d₀ d_aff g n (cechH0Map q_map c) k p hp_hom hval_qc,
      ← globalQuotToLocalPowTwist_eq_of_rep M P d₀ d_aff g n n c k p hp_hom hval_c, hc]

/-- **General Embedded Subvariety Jet Surjectivity (`subvariety_jet_surjectivity_of_bivariate_H1_zero`):**
Eventual `CechH 1` vanishing on `bihomSliceModule (subvarietyBlowupIdeal M gens k_seg) _ k_seg (n*(1-k₀)) n`
implies eventual surjectivity of `ev_formal n` at exact scale `n * R`. -/
theorem subvariety_jet_surjectivity_of_bivariate_H1_zero
    {k_seg k₀_gen : ℕ} {Λ : Type*} [Fintype Λ]
    (hk_seg : 1 ≤ k_seg)
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (hX_ne : ∀ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ∉ baseModelIdeal M)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a)
    (d_all : Λ → Fin (m + 1) → ℕ)
    (hd0 : ∀ lam : Λ, d_all lam 0 ≤ d₀ lam)
    (hds : ∀ lam : Λ, ∀ i : Fin m, d_all lam i.succ ≤ d_aff lam i)
    (hd_all : ∀ lam a, R ≤ v a * (d_all lam a : ℝ))
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P d₀ d_aff g 1) k₀_gen)
    (hgen_not : ∃ j₀ : Fin (M_gen + 1), gens j₀ ∉ baseModelIdeal M)
    (hH1_sub : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule (subvarietyBlowupIdeal M gens k_seg)
        (isBihomogeneousIdeal_subvarietyBlowupIdeal M gens hgens k_seg)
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
  rcases subvariety_leray_edge1_injective M hphi P hy₀ d₀ d_aff g hg hk_seg
      gens hgens hspan hgen_not hX_ne hH1_sub with ⟨n_edge, hn_edge⟩
  rcases serre_poly_surjects_quotient_cechH0 (baseModelIdeal M)
      (baseModelIdeal_isGradedSubmodule M) with ⟨n_base, hn_base⟩
  refine ⟨max n_edge n_base, fun n hn => ?_⟩
  have hn_e : n_edge ≤ n := le_trans (le_max_left _ _) hn
  have hn_b : n_base ≤ n := le_trans (le_max_right _ _) hn
  let J₁_pow := concreteCentreIdeal M P d₀ d_aff g 1 ^ n
  let hJ₁_pow := isGradedSubmodule_pow _ (concreteCentreIdeal_isGradedSubmodule M P d₀ d_aff g 1) n
  let I_sub := baseModelIdeal M ⊔ J₁_pow
  let hI_sub := isGradedSubmodule_base_sup_pow M P d₀ d_aff g n
  let M' := (subvarietyIdealModule M J₁_pow hJ₁_pow).twist (n : ℤ)
  let M_mid := (subvarietyBaseModule M).twist (n : ℤ)
  let M'' := (gradedQuotient (GradedSModule.polyModule ℂ M.N) I_sub hI_sub).twist (n : ℤ)
  let f_inc : GradedSHom M' M_mid :=
    { toLinearMap := Submodule.subtype _
      map_piece := fun _ _ hx => hx }
  let g_quot : GradedSHom M_mid M'' :=
    { toLinearMap := Submodule.factor (le_sup_left : baseModelIdeal M ≤ I_sub)
      map_piece := fun _ _ hx => by
        rcases hx with ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩ }
  have hf_inj : Function.Injective f_inc := Subtype.val_injective
  have hg_surj : Function.Surjective g_quot := by
    intro y
    rcases Submodule.Quotient.mk_surjective _ y with ⟨p, rfl⟩
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have hexact : ∀ u : M_mid.carrier, g_quot u = 0 ↔ ∃ u' : M'.carrier, f_inc u' = u := by
    intro u
    rcases Ideal.Quotient.mk_surjective (I := baseModelIdeal M) u with ⟨p, rfl⟩
    constructor
    · intro h0
      have hp_sub : p ∈
          (baseModelIdeal M : Submodule (PolyRing ℂ M.N) (PolyRing ℂ M.N)) ⊔
          (J₁_pow : Submodule (PolyRing ℂ M.N) (PolyRing ℂ M.N)) :=
        (Submodule.Quotient.mk_eq_zero I_sub).mp h0
      rcases Submodule.mem_sup.mp hp_sub with ⟨a, ha, b, hb, hp_eq⟩
      have hu_mem : Ideal.Quotient.mk (baseModelIdeal M) p ∈
          subvarietyIdealSubmodule M J₁_pow := by
        refine (mem_subvarietyIdealSubmodule_iff M J₁_pow _).mpr ⟨b, hb, ?_⟩
        rw [← hp_eq, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, zero_add]
      exact ⟨⟨Ideal.Quotient.mk (baseModelIdeal M) p, hu_mem⟩, rfl⟩
    · rintro ⟨⟨_, hu_mem⟩, hfu⟩
      rcases (mem_subvarietyIdealSubmodule_iff M J₁_pow _).mp hu_mem with ⟨b, hb, hbu⟩
      have hpb : Ideal.Quotient.mk (baseModelIdeal M) p = Ideal.Quotient.mk (baseModelIdeal M) b :=
        hfu.symm.trans hbu.symm
      have hdiff : p - b ∈ baseModelIdeal M := (Ideal.Quotient.eq).mp hpb
      have hp_sub : p ∈ I_sub := by
        have h1 : p = (p - b) + b := by ring
        rw [h1]; exact Submodule.add_mem_sup hdiff hb
      exact (Submodule.Quotient.mk_eq_zero I_sub).mpr hp_sub
  have hH0_g_surj : Function.Surjective (cechH0Map g_quot) :=
    cechH0_surjective_of_cechH1_subsingleton f_inc g_quot hf_inj hg_surj hexact (hn_edge n hn_e)
  intro target
  have hjet_surj : ∀ lam : Λ, ∃ q_lam : R_EA A_c B_c m ⧸ (centreWeightedIdeal (P lam) (d₀ lam) (d_aff lam) (g lam) ^ n),
      centreIdealPowQuotientToJet v hv R (d_all lam) (hd_all lam) n
        (concreteLocalToFormal (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
          (d_all lam) (hd0 lam) (hds lam) n q_lam) = target lam := by
    intro lam
    rcases centreIdealPowQuotientToJet_surjective v hv R (d_all lam) (hd_all lam) n (target lam) with
      ⟨f_lam, hf_lam⟩
    rcases concrete_localToFormal_surjective (P lam) (hy₀ lam) (d₀ lam) (d_aff lam) (g lam)
        (d_all lam) (hd0 lam) (hds lam) n f_lam with ⟨q_lam, hq_lam⟩
    exact ⟨q_lam, by rw [hq_lam, hf_lam]⟩
  choose q_target hq_target using hjet_surj
  rcases globalQuotToLocalSub_surjective M hphi P hP d₀ d_aff g hg n q_target with ⟨c_sub, hc_sub⟩
  rcases hH0_g_surj c_sub with ⟨c_base, hc_base⟩
  rcases hn_base n hn_b c_base with ⟨p, hp⟩
  refine ⟨M.phiHomogeneous n p, ?_⟩
  funext lam
  rw [hev_formal n (M.phiHomogeneous n p) lam]
  let q_base : GradedSHom ((GradedSModule.polyModule ℂ M.N).twist (n : ℤ)) M_mid :=
    (gradedQuotientMk (GradedSModule.polyModule ℂ M.N)
      (baseModelIdeal M) (baseModelIdeal_isGradedSubmodule M)).twist (n : ℤ)
  have hc_sub_eq : cechH0Map g_quot (cechH0Map q_base (polyDegToCechH0 ℂ M.N n p)) = c_sub :=
    (congrArg (cechH0Map g_quot) hp).trans hc_base
  have hval_csub : (c_sub.1 (vertexSimplex 0)).val =
      LocalizedModule.mk (mkGradedQuot I_sub hI_sub (n : ℤ) p.1)
        (simplexPow ℂ (vertexSimplex 0) 0) := by
    rw [← hc_sub_eq]
    change LocDegZero.mapLoc g_quot (vertexSimplex 0)
        (LocDegZero.mapLoc q_base (vertexSimplex 0)
          (LocalizedModule.mk p.1 (simplexPow ℂ (vertexSimplex 0) 0))) = _
    rw [LocDegZero.mapLoc_mk q_base (vertexSimplex 0) p.1,
        LocDegZero.mapLoc_mk g_quot (vertexSimplex 0)]
    rfl
  have hp_hom : p.1.IsHomogeneous (0 + n) := by rw [zero_add]; exact p.2
  have hgl := congrFun (globalQuotToLocalSub_eq_of_rep M P d₀ d_aff g n c_sub 0 p.1 hp_hom hval_csub) lam
  rw [hc_sub] at hgl
  have hsec : (M.phiHomogeneous n p).1 = M.phi p.1 := rfl
  rw [hsec, ← hgl, hq_target lam]

/-- **Required Theorem 4 (`canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero`):**
Canonical specialization of `subvariety_jet_surjectivity_of_bivariate_H1_zero` to
`M = ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR` requiring only
`3 * w₀ ≤ R` and `∀ i, w i ≤ R`. -/
theorem canonical_subvariety_jet_surjectivity_of_bivariate_H1_zero
    {k_seg k₀_gen : ℕ} {Λ : Type*} [Fintype Λ]
    (hk_seg : 1 ≤ k_seg)
    (hR0 : 3 * w₀ ≤ R) (hRw : ∀ i : Fin m, w i ≤ R)
    (P : Λ → AffinePoint ℂ A_c B_c m) (hP : Function.Injective P)
    (hy₀ : ∀ lam : Λ, (P lam).y₀ ≠ 0)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g : Λ → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0)
    (v : Fin (m + 1) → ℝ) (hv : ∀ a, 0 ≤ v a)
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
    (hgen_not : ∃ j₀ : Fin (M_gen + 1),
      gens j₀ ∉ baseModelIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR))
    (hH1_sub : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Subsingleton (CechH 1 (bihomSliceModule
        (subvarietyBlowupIdeal (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) gens k_seg)
        (isBihomogeneousIdeal_subvarietyBlowupIdeal
          (ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR) gens hgens k_seg)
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
  let M := ConcreteProjectiveModel.mkCanonical A_c B_c m w₀ hw₀ w hw R hR
  have hX_ne : ∀ i : Fin (M.N + 1), (MvPolynomial.X i : PolyRing ℂ M.N) ∉ baseModelIdeal M := by
    intro i hmem
    rw [baseModelIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi ⊥
      (MvPolynomial.isHomogeneous_X ℂ i), Ideal.mem_bot, M.phi_X] at hmem
    exact mkCanonical_basisSec_ne_zero A_c B_c m w₀ hw₀ w hw R hR i hmem
  exact subvariety_jet_surjectivity_of_bivariate_H1_zero hk_seg M
    (ConcreteProjectiveModel.mkCanonical_phi_surjective A_c B_c m w₀ hw₀ w hw R hR hR0 hRw)
    hX_ne P hP hy₀ d₀ d_aff g hg v hv d_all hd0 hds hd_all
    gens hgens hspan hgen_not hH1_sub ev_formal hev_formal

end SubvarietyJetSurjectivity

end EllipticLog.SubvarietyLerayEdge
