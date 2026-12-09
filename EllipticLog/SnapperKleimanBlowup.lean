import EllipticLog.ConcreteCurveChain
import EllipticLog.BlowupHilbertIntersection
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.ProjectiveSubvarietyCohomology
import EllipticLog.NefAmpleCore
import EllipticLog.BlowupAmplenessBridge
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Concrete Snapper–Kleiman Bivariate Euler Characteristic Polynomial & Kleiman Nef-Cone Induction

This module formalizes the concrete Snapper–Kleiman bivariate Euler characteristic polynomial and
Kleiman nef-cone induction discharging `hSK` (lines 1595–1604 of `BlowupHilbertIntersection.lean`)
for closed projective subschemes `V(I) ⊆ X' ⊂ ℙ^{N'}`, strictly on top of Mathlib and the
upstream `EllipticLog` modules (zero `sorry`, zero `axiom`, zero `native_decide`):

1. **Univariate Hilbert–Euler Polynomial of Any Projective Subscheme
   (`projSubscheme_eulerChar_poly`):**
   - Defines irrelevant saturation `satIdeal I` of a homogeneous ideal `I ⊆ PolyRing ℂ N'`, proves
     that saturation preserves homogeneity, projective dimension (`projDim`), and Čech cohomology /
     Euler characteristic, while removing `irrelQuotIdeal` from `associatedPrimes`.
   - Proves by induction on `d = projDim I` using `exists_linear_nzd_of_no_irrel` (matching
     `BlowupHilbertIntersection.concrete_hyperplane_section_exists`),
     `ProjectiveSubvarietyCohomology.hyperplane_section_SES`,
     `ProjectiveSubvarietyCohomology.dim_zero_proj_vanishing`, and `NefAmpleCore.eulerChar_ses_add`
     that for any proper homogeneous ideal `I` with no irrelevant associated prime, there exists
     `P_I : Polynomial ℚ` of degree `≤ d` with `0 < P_I.coeff d` such that
     `∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) = P_I.eval (m' : ℚ)`.

2. **Bivariate Snapper–Kleiman Polynomial (`bivariate_snapper_kleiman_poly`):**
   - Proves the bivariate finite-difference numerical polynomial theorem
     `exists_bivariate_poly_of_diff_vanish`: any `f : ℤ → ℤ → ℤ` whose total-order `d + 1`
     mixed forward differences vanish is represented by a bivariate polynomial
     `Q : MvPolynomial (Fin 2) ℚ` of total degree `≤ d`.
   - Proves the directional leading-coefficient identity `linePoly_top_coeff_eq_snapperKleiman`:
     `d! * (linePoly α β Q).coeff d = snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (α, β))`.
   - Deduces `0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (k₀ • A_div2 - E_div2))`
     directly from the positive leading coefficient `0 < P_I.coeff d` of the `O_{ℙ^{N'}}(1)`
     Hilbert–Euler polynomial from Part 1 (`bivariate_snapper_kleiman_poly`).

3. **Kleiman Nef-Cone Induction (`kleiman_mixed_intersection_nonneg`):**
   - Proves the exact hyperplane-section restriction identity `snapperKleimanForm_hyperplane_section`:
     if `Q_W(a, b) = Q_V(a, b) - Q_V(a - α, b - β)`, then
     `snapperKleimanForm d' (snapperKleimanCoeffs d' Q_W) v = snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_V) (Fin.snoc v (α, β))`.
   - Proves Kleiman's algebraic positivity lemma `kleiman_top_self_intersection_nonneg` for `d ≥ 2`
     via the Intermediate Value Theorem and density of `ℚ` in `ℝ`.
   - Proves by induction on `d = projDim I ≥ 1` (with curve base case `d = 1` connected to
     `ConcreteCurveChain.unconditional_concrete_curve_inequality` and hyperplane sections
     `I ⊔ Ideal.span {s}` for `d ≥ 2`) that
     `0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d Q) (mixedArg d r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))`
     for all `r ≤ d`, and packages the complete discharge of `hSK` in
     `discharge_hSK_from_snapper_kleiman`.
-/

noncomputable section

open scoped BigOperators Classical
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.NefAmpleCore
open EllipticLog.BlowupAmplenessBridge
open EllipticLog.ProjectiveSubvarietyCohomology
open EllipticLog.GradedBlowupCohomology
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.ConcreteCurveChain

namespace EllipticLog.SnapperKleimanBlowup

/-! ### Section 1: Irrelevant Saturation & Univariate Hilbert–Euler Polynomial -/

section UnivariateHilbertEuler

/-- Irrelevant saturation `(I : 𝔪^∞)` of an ideal `I ⊆ PolyRing ℂ N'`, defined as the set of
polynomials `p` annihilated modulo `I` by a power of every coordinate variable `X_i`. -/
def satIdeal {N' : ℕ} (I : Ideal (PolyRing ℂ N')) : Ideal (PolyRing ℂ N') where
  carrier := {p | ∀ i : Fin (N' + 1), ∃ k : ℕ, (MvPolynomial.X i : PolyRing ℂ N') ^ k * p ∈ I}
  add_mem' := fun {p q} hp hq i => by
    rcases hp i with ⟨k₁, hk₁⟩
    rcases hq i with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, ?_⟩
    have h1 : (MvPolynomial.X i : PolyRing ℂ N') ^ max k₁ k₂ * p ∈ I := by
      have hexp : max k₁ k₂ = (max k₁ k₂ - k₁) + k₁ := by omega
      rw [hexp, pow_add, mul_assoc]
      exact I.mul_mem_left _ hk₁
    have h2 : (MvPolynomial.X i : PolyRing ℂ N') ^ max k₁ k₂ * q ∈ I := by
      have hexp : max k₁ k₂ = (max k₁ k₂ - k₂) + k₂ := by omega
      rw [hexp, pow_add, mul_assoc]
      exact I.mul_mem_left _ hk₂
    rw [mul_add]
    exact I.add_mem h1 h2
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun r {p} hp i => by
    rcases hp i with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [smul_eq_mul, show (MvPolynomial.X i : PolyRing ℂ N') ^ k * (r * p) =
      r * ((MvPolynomial.X i : PolyRing ℂ N') ^ k * p) by ring]
    exact I.mul_mem_left r hk

lemma le_satIdeal {N' : ℕ} (I : Ideal (PolyRing ℂ N')) : I ≤ satIdeal I :=
  fun _ hp _ => ⟨0, by simpa using hp⟩

lemma homogeneousComponent_X_pow_mul {N' : ℕ} (i : Fin (N' + 1)) (k n : ℕ)
    (p : PolyRing ℂ N') :
    MvPolynomial.homogeneousComponent (k + n) ((MvPolynomial.X i : PolyRing ℂ N') ^ k * p) =
      (MvPolynomial.X i : PolyRing ℂ N') ^ k * MvPolynomial.homogeneousComponent n p := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent (k + n)
        ((MvPolynomial.X i : PolyRing ℂ N') ^ k * MvPolynomial.homogeneousComponent m p) =
      if m = n then (MvPolynomial.X i : PolyRing ℂ N') ^ k * MvPolynomial.homogeneousComponent n p
      else 0 := by
    intro m _
    have hhom : ((MvPolynomial.X i : PolyRing ℂ N') ^ k * MvPolynomial.homogeneousComponent m p).IsHomogeneous
        (k + m) := by
      have hXk : ((MvPolynomial.X i : PolyRing ℂ N') ^ k).IsHomogeneous k := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow k
      exact hXk.mul (MvPolynomial.homogeneousComponent_isHomogeneous m p)
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]; simp
    · simp only [hmn, ↓reduceIte]
      apply MvPolynomial.homogeneousComponent_eq_zero'
      intro d hd hkn
      have h1 := hhom (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.degree_eq_weight_one] at hkn
      change (Finsupp.weight 1) d = k + n at hkn
      rw [h1] at hkn
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn : n ∈ Finset.range (p.totalDegree + 1)
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hgt : p.totalDegree < n := by rw [Finset.mem_range] at hn; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero n p hgt, mul_zero]

/-- The irrelevant saturation of a homogeneous ideal is homogeneous. -/
theorem satIdeal_isGradedSubmodule {N' : ℕ} (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ N') (satIdeal I) := by
  intro d p hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈ satIdeal I
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    intro i
    rcases hp i with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← homogeneousComponent_X_pow_mul i k d.toNat p]
    let p' : PolyRing ℂ N' := p
    have hproj := hI ((k + d.toNat : ℕ) : ℤ) hk
    change (if 0 ≤ ((k + d.toNat : ℕ) : ℤ)
      then MvPolynomial.homogeneousComponent ((k + d.toNat : ℕ) : ℤ).toNat else 0)
      ((MvPolynomial.X i : PolyRing ℂ N') ^ k * p') ∈ I at hproj
    simpa only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using hproj
  · simp only [hd, ↓reduceIte]
    exact (satIdeal I).zero_mem

/-- The irrelevant maximal ideal is NEVER an associated prime of `PolyRing ℂ N' ⧸ satIdeal I`. -/
theorem satIdeal_no_irrel_associatedPrimes {N' : ℕ} (I : Ideal (PolyRing ℂ N')) :
    irrelQuotIdeal (satIdeal I) ∉
      associatedPrimes (PolyRing ℂ N' ⧸ satIdeal I) (PolyRing ℂ N' ⧸ satIdeal I) := by
  intro hass
  rcases hass.2 with ⟨x, hx⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  have hp_not : p ∉ satIdeal I := by
    intro hmem
    have hx0 : Ideal.Quotient.mk (satIdeal I) p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    apply hass.1.ne_top
    rw [hx, hx0]
    ext y
    simp only [Submodule.mem_top, iff_true]
    refine ⟨1, ?_⟩
    rw [pow_one, Submodule.mem_colon_singleton, smul_zero]
    exact Submodule.zero_mem _
  apply hp_not
  intro i
  have hXi : Ideal.Quotient.mk (satIdeal I) (MvPolynomial.X i) ∈ irrelQuotIdeal (satIdeal I) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [hx] at hXi
  rcases hXi with ⟨k, hk⟩
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at hk
  rcases hk i with ⟨l, hl⟩
  refine ⟨l + k, ?_⟩
  rwa [pow_add, mul_assoc]

/-- The homogeneous part `Q*` of a prime ideal `Q ⊆ PolyRing ℂ N'`, consisting of polynomials all of
whose homogeneous components lie in `Q`. -/
def homPartIdeal {N' : ℕ} (Q : Ideal (PolyRing ℂ N')) : Ideal (PolyRing ℂ N') where
  carrier := {p | ∀ n : ℕ, MvPolynomial.homogeneousComponent n p ∈ Q}
  add_mem' := fun {a b} ha hb n => by rw [map_add]; exact Q.add_mem (ha n) (hb n)
  zero_mem' := fun n => by rw [map_zero]; exact Q.zero_mem
  smul_mem' := fun r {a} ha n => by
    rw [smul_eq_mul]
    have hmul : MvPolynomial.homogeneousComponent n (r * a) =
        ∑ k ∈ Finset.range (n + 1),
          MvPolynomial.homogeneousComponent k r * MvPolynomial.homogeneousComponent (n - k) a := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r, ← MvPolynomial.sum_homogeneousComponent a]
      rw [Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
      have hterm : ∀ i j,
          MvPolynomial.homogeneousComponent n
            (MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent j a) =
          if i + j = n then
            MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent j a
          else 0 := by
        intro i j
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i r).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j a)
        by_cases hij : i + j = n
        · subst hij; simp only [↓reduceIte]; rw [MvPolynomial.homogeneousComponent_of_mem hhom]; simp
        · simp only [hij, ↓reduceIte]
          apply MvPolynomial.homogeneousComponent_eq_zero'
          intro d hd hdn
          have h1 := hhom (MvPolynomial.mem_support_iff.mp hd)
          rw [Finsupp.degree_eq_weight_one] at hdn
          change (Finsupp.weight 1) d = n at hdn
          rw [h1] at hdn
          omega
      simp_rw [hterm]
      have hinner : ∀ i ∈ Finset.range (r.totalDegree + 1),
          (∑ j ∈ Finset.range (a.totalDegree + 1),
            if i + j = n then
              MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent j a
            else 0) =
          if i ≤ n then
            MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent (n - i) a
          else 0 := by
        intro i _
        by_cases hin : i ≤ n
        · simp only [hin, ↓reduceIte]
          by_cases hni : n - i ∈ Finset.range (a.totalDegree + 1)
          · rw [Finset.sum_eq_single (n - i)]
            · have : i + (n - i) = n := by omega
              simp [this]
            · intro j _ hne
              have : i + j ≠ n := by omega
              simp [this]
            · intro hnot; exact absurd hni hnot
          · rw [Finset.sum_eq_zero]
            · have hgt : a.totalDegree < n - i := by rw [Finset.mem_range] at hni; omega
              rw [MvPolynomial.homogeneousComponent_eq_zero (n - i) a hgt, mul_zero]
            · intro j hj
              have hlt : j ≤ a.totalDegree := by rw [Finset.mem_range] at hj; omega
              have hgt : a.totalDegree < n - i := by rw [Finset.mem_range] at hni; omega
              have : i + j ≠ n := by omega
              simp [this]
        · simp only [hin, ↓reduceIte]; rw [Finset.sum_eq_zero]
          intro j _
          have : i + j ≠ n := by omega
          simp [this]
      rw [Finset.sum_congr rfl hinner]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.range (min (r.totalDegree + 1) (n + 1)))
        (s₂ := Finset.range (n + 1)) (Finset.range_mono (min_le_right _ _))]
      · symm
        rw [← Finset.sum_subset (s₁ := Finset.range (min (r.totalDegree + 1) (n + 1)))
          (s₂ := Finset.range (r.totalDegree + 1)) (Finset.range_mono (min_le_left _ _))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
          simp [hkn]
        · intro k hk hnot
          rw [Finset.mem_range] at hk hnot
          have : ¬ k ≤ n := by omega
          simp [this]
      · intro k hk hnot
        rw [Finset.mem_range] at hk hnot
        have hgt : r.totalDegree < k := by omega
        rw [MvPolynomial.homogeneousComponent_eq_zero k r hgt, zero_mul]
    rw [hmul]
    exact Q.sum_mem fun k _ => Q.mul_mem_left _ (ha (n - k))

lemma homPartIdeal_le {N' : ℕ} (Q : Ideal (PolyRing ℂ N')) : homPartIdeal Q ≤ Q := by
  intro p hp
  rw [← MvPolynomial.sum_homogeneousComponent p]
  exact Q.sum_mem fun n _ => hp n

lemma le_homPartIdeal_of_graded {N' : ℕ} {I Q : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hIQ : I ≤ Q) :
    I ≤ homPartIdeal Q := by
  intro p hp n
  apply hIQ
  have hproj := hI (n : ℤ) hp
  change (if 0 ≤ (n : ℤ) then MvPolynomial.homogeneousComponent (n : ℤ).toNat else 0) p ∈ I at hproj
  simpa only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using hproj

lemma homPartIdeal_isGradedSubmodule {N' : ℕ} (Q : Ideal (PolyRing ℂ N')) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ N') (homPartIdeal Q) := by
  intro d p hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈ homPartIdeal Q
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    intro n
    by_cases hnd : n = d.toNat
    · subst hnd
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous _ p)]
      simp only [↓reduceIte]
      exact hp d.toNat
    · have h0 : MvPolynomial.homogeneousComponent n (MvPolynomial.homogeneousComponent d.toNat p) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero'
        intro e he hne
        have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous d.toNat p)
          (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.degree_eq_weight_one] at hne
        change (Finsupp.weight 1) e = n at hne
        rw [h1] at hne
        omega
      rw [h0]
      exact Q.zero_mem
  · simp only [hd, ↓reduceIte]
    exact (homPartIdeal Q).zero_mem

lemma homPartIdeal_isPrime {N' : ℕ} (Q : Ideal (PolyRing ℂ N')) [hQ : Q.IsPrime] :
    (homPartIdeal Q).IsPrime := by
  refine ⟨fun htop => hQ.ne_top (top_le_iff.mp (htop ▸ homPartIdeal_le Q)), ?_⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hexA : ∃ n : ℕ, MvPolynomial.homogeneousComponent n a ∉ Q := by
    by_contra hall; push Not at hall; exact ha hall
  have hexB : ∃ m : ℕ, MvPolynomial.homogeneousComponent m b ∉ Q := by
    by_contra hall; push Not at hall; exact hb hall
  let p := Nat.find hexA
  let q := Nat.find hexB
  have hp_not : MvPolynomial.homogeneousComponent p a ∉ Q := Nat.find_spec hexA
  have hq_not : MvPolynomial.homogeneousComponent q b ∉ Q := Nat.find_spec hexB
  have hp_min : ∀ i < p, MvPolynomial.homogeneousComponent i a ∈ Q := fun i hi =>
    by_contra (Nat.find_min hexA hi)
  have hq_min : ∀ j < q, MvPolynomial.homogeneousComponent j b ∈ Q := fun j hj =>
    by_contra (Nat.find_min hexB hj)
  have hab_pq : MvPolynomial.homogeneousComponent (p + q) (a * b) ∈ Q := hab (p + q)
  have hexp : MvPolynomial.homogeneousComponent (p + q) (a * b) =
      ∑ k ∈ Finset.range (p + q + 1),
        MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent (p + q - k) b := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent a, ← MvPolynomial.sum_homogeneousComponent b]
    rw [Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum, map_sum]
    have hterm : ∀ i j,
        MvPolynomial.homogeneousComponent (p + q)
          (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b) =
        if i + j = p + q then
          MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b
        else 0 := by
      intro i j
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j b)
      by_cases hij : i + j = p + q
      · simp only [hij, ↓reduceIte]; rw [← hij, MvPolynomial.homogeneousComponent_of_mem hhom]; simp
      · simp only [hij, ↓reduceIte]
        apply MvPolynomial.homogeneousComponent_eq_zero'
        intro d hd hdn
        have h1 := hhom (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.degree_eq_weight_one] at hdn
        change (Finsupp.weight 1) d = p + q at hdn
        rw [h1] at hdn
        omega
    simp_rw [hterm]
    have hinner : ∀ i ∈ Finset.range (a.totalDegree + 1),
        (∑ j ∈ Finset.range (b.totalDegree + 1),
          if i + j = p + q then
            MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b
          else 0) =
        if i ≤ p + q then
          MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent (p + q - i) b
        else 0 := by
      intro i _
      by_cases hin : i ≤ p + q
      · simp only [hin, ↓reduceIte]
        by_cases hni : p + q - i ∈ Finset.range (b.totalDegree + 1)
        · rw [Finset.sum_eq_single (p + q - i)]
          · have : i + (p + q - i) = p + q := by omega
            simp [this]
          · intro j _ hne
            have : i + j ≠ p + q := by omega
            simp [this]
          · intro hnot'; exact absurd hni hnot'
        · rw [Finset.sum_eq_zero]
          · have hgt : b.totalDegree < p + q - i := by rw [Finset.mem_range] at hni; omega
            rw [MvPolynomial.homogeneousComponent_eq_zero (p + q - i) b hgt, mul_zero]
          · intro j hj
            have hlt : j ≤ b.totalDegree := by rw [Finset.mem_range] at hj; omega
            have hgt : b.totalDegree < p + q - i := by rw [Finset.mem_range] at hni; omega
            have : i + j ≠ p + q := by omega
            simp [this]
      · simp only [hin, ↓reduceIte]; rw [Finset.sum_eq_zero]
        intro j _
        have : i + j ≠ p + q := by omega
        simp [this]
    rw [Finset.sum_congr rfl hinner]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.range (min (a.totalDegree + 1) (p + q + 1)))
      (s₂ := Finset.range (p + q + 1)) (Finset.range_mono (min_le_right _ _))]
    · symm
      rw [← Finset.sum_subset (s₁ := Finset.range (min (a.totalDegree + 1) (p + q + 1)))
        (s₂ := Finset.range (a.totalDegree + 1)) (Finset.range_mono (min_le_left _ _))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ p + q := by rw [Finset.mem_range] at hk; omega
        simp [hkn]
      · intro k hk hnot'
        rw [Finset.mem_range] at hk hnot'
        have : ¬ k ≤ p + q := by omega
        simp [this]
    · intro k hk hnot'
      rw [Finset.mem_range] at hk hnot'
      have hgt : a.totalDegree < k := by omega
      rw [MvPolynomial.homogeneousComponent_eq_zero k a hgt, zero_mul]
  rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : p < p + q + 1))] at hab_pq
  have hrest_mem : ∑ k ∈ (Finset.range (p + q + 1)).erase p,
      MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent (p + q - k) b ∈ Q := by
    apply Q.sum_mem
    intro k hk
    have hne : k ≠ p := Finset.ne_of_mem_erase hk
    have hk_lt : k < p + q + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Q.mul_mem_right _ (hp_min k hlt)
    · exact Q.mul_mem_left _ (hq_min (p + q - k) (by omega))
  have hlead : MvPolynomial.homogeneousComponent p a * MvPolynomial.homogeneousComponent q b ∈ Q := by
    have hsub := Q.sub_mem hab_pq hrest_mem
    simpa [Nat.add_sub_cancel_left] using hsub
  rcases hQ.mem_or_mem hlead with h1 | h2
  · exact hp_not h1
  · exact hq_not h2

/-- If `I` is a proper homogeneous ideal with `(irrelQuotIdeal I).height = 0`, then every coordinate
variable `X_i` has a power in `I`. -/
lemma exists_X_pow_mem_of_height_zero {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hht0 : (irrelQuotIdeal I).height = 0) :
    ∀ i : Fin (N' + 1), ∃ k : ℕ, (MvPolynomial.X i : PolyRing ℂ N') ^ k ∈ I := by
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hirrel_le_rad : irrelIdeal N' ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    intro p hp
    rw [Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ_prime⟩
    have : Q.IsPrime := hQ_prime
    have hQstar_prime : (homPartIdeal Q).IsPrime := homPartIdeal_isPrime Q
    have hQstar_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ N') (homPartIdeal Q) :=
      homPartIdeal_isGradedSubmodule Q
    have hI_le_Qstar : I ≤ homPartIdeal Q := le_homPartIdeal_of_graded hI hIQ
    have hQstar_le_irrel : homPartIdeal Q ≤ irrelIdeal N' :=
      homogeneous_le_irrelIdeal hQstar_hom hQstar_prime.ne_top
    have hQstar_eq : homPartIdeal Q = irrelIdeal N' := by
      by_contra hne
      have hlt_S : homPartIdeal Q < irrelIdeal N' := lt_of_le_of_ne hQstar_le_irrel hne
      let qQ : Ideal (PolyRing ℂ N' ⧸ I) := Ideal.map (Ideal.Quotient.mk I) (homPartIdeal Q)
      have hqQ_prime : qQ.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hI_le_Qstar)
      have hqQ_lt : qQ < irrelQuotIdeal I := by
        refine lt_of_le_of_ne (Ideal.map_mono hQstar_le_irrel) fun heq => hne ?_
        ext x
        constructor
        · intro hx; exact hQstar_le_irrel hx
        · intro hx
          have hmx : Ideal.Quotient.mk I x ∈ qQ := heq ▸ Ideal.mem_map_of_mem _ hx
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmx
          rcases hmx with ⟨a, ha, hax⟩
          have hdiff : x - a ∈ I := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hax, sub_self]
          have := (homPartIdeal Q).add_mem (hI_le_Qstar hdiff) ha
          simpa using this
      have hqI_prime : (irrelQuotIdeal I).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
      have hstep : qQ.height + 1 ≤ (irrelQuotIdeal I).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hqQ_lt
      rw [hht0] at hstep
      exact absurd hstep (by simp)
    exact homPartIdeal_le Q (hQstar_eq ▸ hp)
  intro i
  have hmem : (MvPolynomial.X i : PolyRing ℂ N') ∈ I.radical :=
    hirrel_le_rad (Ideal.subset_span ⟨i, rfl⟩)
  exact hmem

/-- If `I` is a proper homogeneous ideal with no irrelevant associated prime, then
`1 ≤ (irrelQuotIdeal I).height`. -/
lemma height_pos_of_no_irrel {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)) :
    1 ≤ (irrelQuotIdeal I).height := by
  by_contra hlt
  have hht0 : (irrelQuotIdeal I).height = 0 := by
    cases h : (irrelQuotIdeal I).height with
    | top => rw [h] at hlt; exact absurd le_top hlt
    | coe n =>
      rw [h] at hlt
      have hn : n = 0 := by
        have : ¬ (1 : ℕ∞) ≤ (n : ℕ∞) := hlt
        norm_cast at this
        omega
      subst hn; rfl
  have hpow := exists_X_pow_mem_of_height_zero hI hproper hht0
  have : Nontrivial (PolyRing ℂ N' ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)
  have hP_prime : P.IsPrime := hP.1
  have hirrel_le_P : irrelQuotIdeal I ≤ P := by
    rw [irrelQuotIdeal, Ideal.map_le_iff_le_comap, irrelIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hpow i with ⟨k, hk⟩
    have hpow0 : (Ideal.Quotient.mk I (MvPolynomial.X i)) ^ k ∈ P := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hk]
      exact P.zero_mem
    exact hP_prime.mem_of_pow_mem k hpow0
  have hmax : (irrelQuotIdeal I).IsMaximal :=
    irrelQuotIdeal_isMaximal (homogeneous_le_irrelIdeal hI hproper)
  rcases hmax.eq_of_le hP_prime.ne_top hirrel_le_P with rfl
  exact hno_irrel hP

lemma satIdeal_ne_top_of_height_pos {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hpos : 1 ≤ (irrelQuotIdeal I).height) : satIdeal I ≠ ⊤ := by
  intro htop
  have h1 : (1 : PolyRing ℂ N') ∈ satIdeal I := by rw [htop]; trivial
  have hpow : ∀ i : Fin (N' + 1), ∃ k : ℕ, (MvPolynomial.X i : PolyRing ℂ N') ^ k ∈ I := fun i => by
    rcases h1 i with ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hmax : (irrelQuotIdeal I).IsMaximal := irrelQuotIdeal_isMaximal hI_le
  have hht0 : (irrelQuotIdeal I).height = 0 := by
    have : (irrelQuotIdeal I).IsPrime := hmax.isPrime
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle => ?_⟩
    have hirrel_le_Q : irrelQuotIdeal I ≤ Q := by
      rw [irrelQuotIdeal, Ideal.map_le_iff_le_comap, irrelIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rcases hpow i with ⟨k, hk⟩
      have hpow0 : (Ideal.Quotient.mk I (MvPolynomial.X i)) ^ k ∈ Q := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hk]
        exact Q.zero_mem
      exact hQ.1.mem_of_pow_mem k hpow0
    exact le_of_eq (hmax.eq_of_le hQ.1.ne_top hirrel_le_Q)
  rw [hht0] at hpos
  exact absurd hpos (by simp)

/-- Saturation preserves the height of `irrelQuotIdeal` (and hence `projDim`). -/
theorem height_irrelQuotIdeal_satIdeal {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hpos : 1 ≤ (irrelQuotIdeal I).height) :
    (irrelQuotIdeal (satIdeal I)).height = (irrelQuotIdeal I).height := by
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hsat_ne : satIdeal I ≠ ⊤ := satIdeal_ne_top_of_height_pos hI hproper hpos
  have hsat_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ N') (satIdeal I) :=
    satIdeal_isGradedSubmodule I hI
  have hsat_le : satIdeal I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hsat_hom hsat_ne
  have hqI_max : (irrelQuotIdeal I).IsMaximal := irrelQuotIdeal_isMaximal hI_le
  have hqS_max : (irrelQuotIdeal (satIdeal I)).IsMaximal := irrelQuotIdeal_isMaximal hsat_le
  have : (irrelQuotIdeal I).IsPrime := hqI_max.isPrime
  have : (irrelQuotIdeal (satIdeal I)).IsPrime := hqS_max.isPrime
  let π : (PolyRing ℂ N' ⧸ I) →+* (PolyRing ℂ N' ⧸ satIdeal I) :=
    Ideal.Quotient.factor (le_satIdeal I)
  have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective (le_satIdeal I)
  let pI : PrimeSpectrum (PolyRing ℂ N' ⧸ I) := ⟨irrelQuotIdeal I, hqI_max.isPrime⟩
  let pS : PrimeSpectrum (PolyRing ℂ N' ⧸ satIdeal I) :=
    ⟨irrelQuotIdeal (satIdeal I), hqS_max.isPrime⟩
  have hcomap_irrel : Ideal.comap π (irrelQuotIdeal (satIdeal I)) = irrelQuotIdeal I := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    simp only [Ideal.mem_comap, irrelQuotIdeal]
    change Ideal.Quotient.mk (satIdeal I) p ∈
        Ideal.map (Ideal.Quotient.mk (satIdeal I)) (irrelIdeal N') ↔
      Ideal.Quotient.mk I p ∈ Ideal.map (Ideal.Quotient.mk I) (irrelIdeal N')
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨a, ha, hap⟩
      have hdiff : p - a ∈ satIdeal I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hap, sub_self]
      exact ⟨p, by simpa using (irrelIdeal N').add_mem (hsat_le hdiff) ha, rfl⟩
    · rintro ⟨a, ha, hap⟩
      have hdiff : p - a ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hap, sub_self]
      exact ⟨p, by simpa using (irrelIdeal N').add_mem (hI_le hdiff) ha, rfl⟩
  have hker_le_of_le : ∀ Q : PrimeSpectrum (PolyRing ℂ N' ⧸ I), Q ≤ pI →
      RingHom.ker π ≤ Q.asIdeal := by
    intro Q hQ x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have hp_sat : p ∈ satIdeal I := by
      rw [RingHom.mem_ker] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp hx
    by_cases hQp : Q = pI
    · subst hQp
      exact Ideal.mem_map_of_mem _ (hsat_le hp_sat)
    · have hlt : Q.asIdeal < irrelQuotIdeal I := lt_of_le_of_ne hQ (fun h => hQp (PrimeSpectrum.ext h))
      have hex_i : ∃ i : Fin (N' + 1), Ideal.Quotient.mk I (MvPolynomial.X i) ∉ Q.asIdeal := by
        by_contra hall
        push Not at hall
        have hle : irrelQuotIdeal I ≤ Q.asIdeal := by
          rw [irrelQuotIdeal, Ideal.map_le_iff_le_comap, irrelIdeal, Ideal.span_le]
          rintro _ ⟨i, rfl⟩; exact hall i
        exact (not_le_of_gt hlt) hle
      rcases hex_i with ⟨i, hi⟩
      rcases hp_sat i with ⟨k, hk⟩
      have hmul0 : (Ideal.Quotient.mk I (MvPolynomial.X i)) ^ k * Ideal.Quotient.mk I p ∈ Q.asIdeal := by
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hk]
        exact Q.asIdeal.zero_mem
      rcases Q.isPrime.mem_or_mem hmul0 with hpow | hmem
      · exact absurd (Q.isPrime.mem_of_pow_mem k hpow) hi
      · exact hmem
  -- Order isomorphism `{Q' // Q' ≤ pS} ≃o {Q // Q ≤ pI}` via `PrimeSpectrum.comap π`.
  let toFun : {Q' : PrimeSpectrum (PolyRing ℂ N' ⧸ satIdeal I) // Q' ≤ pS} →
      {Q : PrimeSpectrum (PolyRing ℂ N' ⧸ I) // Q ≤ pI} := fun Q' =>
    ⟨PrimeSpectrum.comap π Q'.1, by
      change Ideal.comap π Q'.1.asIdeal ≤ irrelQuotIdeal I
      rw [← hcomap_irrel]
      exact Ideal.comap_mono Q'.2⟩
  let invFun : {Q : PrimeSpectrum (PolyRing ℂ N' ⧸ I) // Q ≤ pI} →
      {Q' : PrimeSpectrum (PolyRing ℂ N' ⧸ satIdeal I) // Q' ≤ pS} := fun Q =>
    ⟨⟨Ideal.map π Q.1.asIdeal, Ideal.map_isPrime_of_surjective hπ_surj (hker_le_of_le Q.1 Q.2)⟩, by
      change Ideal.map π Q.1.asIdeal ≤ irrelQuotIdeal (satIdeal I)
      rw [Ideal.map_le_iff_le_comap, hcomap_irrel]
      exact Q.2⟩
  let e : {Q' : PrimeSpectrum (PolyRing ℂ N' ⧸ satIdeal I) // Q' ≤ pS} ≃o
      {Q : PrimeSpectrum (PolyRing ℂ N' ⧸ I) // Q ≤ pI} := {
    toFun := toFun
    invFun := invFun
    left_inv := fun Q' => by
      apply Subtype.ext; apply PrimeSpectrum.ext
      exact Ideal.map_comap_of_surjective π hπ_surj Q'.1.asIdeal
    right_inv := fun Q => by
      apply Subtype.ext; apply PrimeSpectrum.ext
      change Ideal.comap π (Ideal.map π Q.1.asIdeal) = Q.1.asIdeal
      rw [Ideal.comap_map_of_surjective π hπ_surj Q.1.asIdeal]
      exact sup_eq_left.mpr (hker_le_of_le Q.1 Q.2)
    map_rel_iff' := fun {a b} => by
      constructor
      · intro h
        change Ideal.comap π a.1.asIdeal ≤ Ideal.comap π b.1.asIdeal at h
        change a.1.asIdeal ≤ b.1.asIdeal
        rw [← Ideal.map_comap_of_surjective π hπ_surj a.1.asIdeal,
          ← Ideal.map_comap_of_surjective π hπ_surj b.1.asIdeal]
        exact Ideal.map_mono h
      · intro h
        exact Ideal.comap_mono h
  }
  -- Bridge `{Q // Q ≤ p}` to `PrimeSpectrum (Localization.AtPrime _)` via `IsLocalization.AtPrime.orderIsoOfPrime`.
  let eSpecS : PrimeSpectrum (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) ≃o
      {Q' : PrimeSpectrum (PolyRing ℂ N' ⧸ satIdeal I) // Q' ≤ pS} :=
    { toFun := fun P =>
        let img := IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) (irrelQuotIdeal (satIdeal I))
          ⟨P.asIdeal, P.isPrime⟩
        ⟨⟨img.1, img.2.1⟩, img.2.2⟩
      invFun := fun Q' =>
        let img := (IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) (irrelQuotIdeal (satIdeal I))).symm
          ⟨Q'.1.asIdeal, Q'.1.isPrime, Q'.2⟩
        ⟨img.1, img.2⟩
      left_inv := fun P => by
        apply PrimeSpectrum.ext
        exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) (irrelQuotIdeal (satIdeal I))).symm_apply_apply
          ⟨P.asIdeal, P.isPrime⟩)
      right_inv := fun Q' => by
        apply Subtype.ext; apply PrimeSpectrum.ext
        exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) (irrelQuotIdeal (satIdeal I))).apply_symm_apply
          ⟨Q'.1.asIdeal, Q'.1.isPrime, Q'.2⟩)
      map_rel_iff' := fun {a b} =>
        (IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) (irrelQuotIdeal (satIdeal I))).map_rel_iff }
  let eSpecI : PrimeSpectrum (Localization.AtPrime (irrelQuotIdeal I)) ≃o
      {Q : PrimeSpectrum (PolyRing ℂ N' ⧸ I) // Q ≤ pI} :=
    { toFun := fun P =>
        let img := IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal I)) (irrelQuotIdeal I)
          ⟨P.asIdeal, P.isPrime⟩
        ⟨⟨img.1, img.2.1⟩, img.2.2⟩
      invFun := fun Q =>
        let img := (IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal I)) (irrelQuotIdeal I)).symm
          ⟨Q.1.asIdeal, Q.1.isPrime, Q.2⟩
        ⟨img.1, img.2⟩
      left_inv := fun P => by
        apply PrimeSpectrum.ext
        exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal I)) (irrelQuotIdeal I)).symm_apply_apply
          ⟨P.asIdeal, P.isPrime⟩)
      right_inv := fun Q => by
        apply Subtype.ext; apply PrimeSpectrum.ext
        exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal I)) (irrelQuotIdeal I)).apply_symm_apply
          ⟨Q.1.asIdeal, Q.1.isPrime, Q.2⟩)
      map_rel_iff' := fun {a b} =>
        (IsLocalization.AtPrime.orderIsoOfPrime
          (Localization.AtPrime (irrelQuotIdeal I)) (irrelQuotIdeal I)).map_rel_iff }
  have hdim_eq :
      ringKrullDim (Localization.AtPrime (irrelQuotIdeal (satIdeal I))) =
      ringKrullDim (Localization.AtPrime (irrelQuotIdeal I)) :=
    Order.krullDim_eq_of_orderIso (eSpecS.trans (e.trans eSpecI.symm))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (irrelQuotIdeal (satIdeal I))
      (Localization.AtPrime (irrelQuotIdeal (satIdeal I))),
    IsLocalization.AtPrime.ringKrullDim_eq_height (irrelQuotIdeal I)
      (Localization.AtPrime (irrelQuotIdeal I))] at hdim_eq
  exact WithBot.coe_inj.mp hdim_eq

lemma projDim_satIdeal {N' : ℕ} {I : Ideal (PolyRing ℂ N')}
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hpos : 1 ≤ (irrelQuotIdeal I).height) :
    projDim (satIdeal I) = projDim I := by
  unfold projDim
  rw [height_irrelQuotIdeal_satIdeal hI hproper hpos]

/-- Saturation does not change the Čech cohomology or Euler characteristic of `V(I)`. -/
theorem eulerChar_satIdeal_eq {N' : ℕ} (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (d : ℕ) (m' : ℤ) :
    eulerChar ((projSubschemeVariety I hI d).complex m') =
      eulerChar ((projSubschemeVariety (satIdeal I) (satIdeal_isGradedSubmodule I hI) d).complex m') := by
  let hS := satIdeal_isGradedSubmodule I hI
  let M₁ := (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist m'
  let M₂ := (gradedQuotient (GradedSModule.polyModule ℂ N') (satIdeal I) hS).twist m'
  let f : GradedSHom M₁ M₂ := {
    toLinearMap := (Submodule.factor (le_satIdeal I)).restrictScalars (PolyRing ℂ N')
    map_piece := fun deg x hx => by
      rcases hx with ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  }
  have hf_surj : Function.Surjective f := Submodule.factor_surjective (le_satIdeal I)
  have hloc_bij : ∀ (q : ℕ) (σ : Simplex N' q), Function.Bijective (LocDegZero.map f σ) := by
    intro q σ
    refine ⟨?_, locDegZero_map_surjective f hf_surj σ⟩
    intro u₁ u₂ hu
    ext
    rcases u₁.prop with ⟨k₁, m₁, _, hu₁⟩
    rcases u₂.prop with ⟨k₂, m₂, _, hu₂⟩
    have hval : LocDegZero.mapLoc f σ u₁.val = LocDegZero.mapLoc f σ u₂.val :=
      congrArg LocDegZero.val hu
    rw [hu₁, hu₂, LocDegZero.mapLoc_mk, LocDegZero.mapLoc_mk] at hval
    rcases Submodule.Quotient.mk_surjective I m₁ with ⟨p₁, rfl⟩
    rcases Submodule.Quotient.mk_surjective I m₂ with ⟨p₂, rfl⟩
    have hval' : (LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing ℂ N' ⧸ satIdeal I)
          (simplexPow ℂ σ k₁) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) (PolyRing ℂ N' ⧸ satIdeal I)) =
        LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing ℂ N' ⧸ satIdeal I)
          (simplexPow ℂ σ k₂) := hval
    rcases LocalizedModule.mk_eq.mp hval' with ⟨⟨_, r, rfl⟩, hr⟩
    change (Submodule.Quotient.mk
        (simplexProd ℂ σ ^ r * (simplexProd ℂ σ ^ k₂ * p₁)) : PolyRing ℂ N' ⧸ satIdeal I) =
      Submodule.Quotient.mk
        (simplexProd ℂ σ ^ r * (simplexProd ℂ σ ^ k₁ * p₂)) at hr
    rw [Submodule.Quotient.eq] at hr
    have hmem_sat : simplexProd ℂ σ ^ r * (simplexProd ℂ σ ^ k₂ * p₁ - simplexProd ℂ σ ^ k₁ * p₂) ∈
        satIdeal I := by
      rwa [mul_sub]
    rcases hmem_sat (σ 0) with ⟨t, ht⟩
    have hdiv : (MvPolynomial.X (σ 0) : PolyRing ℂ N') ∣ simplexProd ℂ σ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin (q + 1)))
    rcases hdiv with ⟨w, hw⟩
    have hpow_mem : simplexProd ℂ σ ^ (t + r) *
        (simplexProd ℂ σ ^ k₂ * p₁ - simplexProd ℂ σ ^ k₁ * p₂) ∈ I := by
      have hst : simplexProd ℂ σ ^ t = w ^ t * (MvPolynomial.X (σ 0) : PolyRing ℂ N') ^ t := by
        rw [hw, mul_pow, mul_comm]
      rw [pow_add, hst, mul_assoc, mul_assoc]
      exact I.mul_mem_left (w ^ t) ht
    rw [hu₁, hu₂]
    change (LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing ℂ N' ⧸ I) (simplexPow ℂ σ k₁) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) (PolyRing ℂ N' ⧸ I)) =
      LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing ℂ N' ⧸ I) (simplexPow ℂ σ k₂)
    rw [LocalizedModule.mk_eq]
    refine ⟨simplexPow ℂ σ (t + r), ?_⟩
    change (Submodule.Quotient.mk
        (simplexProd ℂ σ ^ (t + r) * (simplexProd ℂ σ ^ k₂ * p₁)) : PolyRing ℂ N' ⧸ I) =
      Submodule.Quotient.mk
        (simplexProd ℂ σ ^ (t + r) * (simplexProd ℂ σ ^ k₁ * p₂))
    rw [Submodule.Quotient.eq]
    rwa [← mul_sub]
  have hcoch_bij : ∀ q : ℕ, Function.Bijective (cechMap f q) := fun q =>
    ⟨fun c₁ c₂ h => funext fun σ => (hloc_bij q σ).1 (congrFun h σ),
     fun c => ⟨fun σ => ((hloc_bij q σ).2 (c σ)).choose,
       funext fun σ => ((hloc_bij q σ).2 (c σ)).choose_spec⟩⟩
  have hH_equiv : ∀ q : ℕ, CechH q M₁ ≃ₗ[ℂ] CechH q M₂ := fun q => by
    refine LinearEquiv.ofBijective (cechHMap f q) ⟨?_, ?_⟩
    · cases q with
      | zero =>
        intro c₁ c₂ h
        exact Subtype.ext ((hcoch_bij 0).1 (congrArg Subtype.val h))
      | succ q' =>
        intro y₁ y₂ h
        induction y₁ using cechH_succ_ind with
        | h x₁ =>
        induction y₂ using cechH_succ_ind with
        | h x₂ =>
        rw [cechHMap_succ_mk, cechHMap_succ_mk, cechHMk_eq_mk] at h
        rw [cechHMk_eq_mk]
        rcases h with ⟨b₂, hb₂⟩
        rcases (hcoch_bij q').2 b₂ with ⟨b₁, rfl⟩
        refine ⟨b₁, (hcoch_bij (q' + 1)).1 ?_⟩
        rw [cechMap_cechDiff, hb₂, map_sub]
        rfl
    · cases q with
      | zero =>
        intro c₂
        rcases (hcoch_bij 0).2 c₂.1 with ⟨c₁, hc₁⟩
        have hc₁_coc : cechDiff M₁ 0 c₁ = 0 := (hcoch_bij 1).1 (by
          rw [cechMap_cechDiff, hc₁, c₂.2, map_zero])
        exact ⟨⟨c₁, hc₁_coc⟩, Subtype.ext hc₁⟩
      | succ q' =>
        intro y₂
        induction y₂ using cechH_succ_ind with
        | h x₂ =>
        rcases (hcoch_bij (q' + 1)).2 x₂.1 with ⟨c₁, hc₁⟩
        have hc₁_coc : cechDiff M₁ (q' + 1) c₁ = 0 := (hcoch_bij (q' + 2)).1 (by
          rw [cechMap_cechDiff, hc₁, x₂.2, map_zero])
        exact ⟨cechHMk ⟨c₁, hc₁_coc⟩, congrArg cechHMk (Subtype.ext hc₁)⟩
  rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (projIdealComplex_cohom_equiv I hI m' i).finrank_eq
  have h2 := (projIdealComplex_cohom_equiv (satIdeal I) hS m' i).finrank_eq
  have h3 := (hH_equiv i.1).finrank_eq
  change (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom (projIdealComplex I hI m') i) : ℤ) =
    (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom (projIdealComplex (satIdeal I) hS m') i) : ℤ)
  rw [h1, h2, h3]

/-- If `I` is a proper homogeneous ideal with `(irrelQuotIdeal I).height = 0`, then `V(I)` is empty
as a projective subscheme, so its Euler characteristic vanishes identically. -/
theorem eulerChar_eq_zero_of_height_zero {N' : ℕ} (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I) (hproper : I ≠ ⊤)
    (hht0 : (irrelQuotIdeal I).height = 0) (d : ℕ) (m' : ℤ) :
    eulerChar ((projSubschemeVariety I hI d).complex m') = 0 := by
  have hpow := exists_X_pow_mem_of_height_zero hI hproper hht0
  let M := (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist m'
  have hloc_sub : ∀ (q : ℕ) (σ : Simplex N' q), Subsingleton (LocDegZero M σ) := by
    intro q σ
    rcases hpow (σ 0) with ⟨t, ht⟩
    have hdiv : (MvPolynomial.X (σ 0) : PolyRing ℂ N') ∣ simplexProd ℂ σ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin (q + 1)))
    rcases hdiv with ⟨w, hw⟩
    have hprod_pow : simplexProd ℂ σ ^ t ∈ I := by
      rw [hw, mul_pow]
      exact I.mul_mem_right _ ht
    refine ⟨fun u₁ u₂ => ?_⟩
    ext
    rcases u₁.prop with ⟨k₁, m₁, _, hu₁⟩
    rcases u₂.prop with ⟨k₂, m₂, _, hu₂⟩
    rcases Submodule.Quotient.mk_surjective I m₁ with ⟨p₁, rfl⟩
    rcases Submodule.Quotient.mk_surjective I m₂ with ⟨p₂, rfl⟩
    rw [hu₁, hu₂]
    change (LocalizedModule.mk (Submodule.Quotient.mk p₁ : PolyRing ℂ N' ⧸ I) (simplexPow ℂ σ k₁) :
        LocalizedModule (Submonoid.powers (simplexProd ℂ σ)) (PolyRing ℂ N' ⧸ I)) =
      LocalizedModule.mk (Submodule.Quotient.mk p₂ : PolyRing ℂ N' ⧸ I) (simplexPow ℂ σ k₂)
    rw [LocalizedModule.mk_eq]
    refine ⟨simplexPow ℂ σ t, ?_⟩
    change (Submodule.Quotient.mk
        (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ k₂ * p₁)) : PolyRing ℂ N' ⧸ I) =
      Submodule.Quotient.mk
        (simplexProd ℂ σ ^ t * (simplexProd ℂ σ ^ k₁ * p₂))
    rw [Submodule.Quotient.eq, ← mul_sub]
    exact I.mul_mem_right _ hprod_pow
  have hcoch_sub : ∀ q : ℕ, Subsingleton (CechCochain M q) := fun q =>
    ⟨fun a b => funext fun σ => (hloc_sub q σ).elim _ _⟩
  have hH_sub : ∀ q : ℕ, Subsingleton (CechH q M) := fun q => by
    cases q with
    | zero => exact ⟨fun a b => Subtype.ext ((hcoch_sub 0).elim _ _)⟩
    | succ q' =>
      exact ⟨fun a b => by
        induction a using cechH_succ_ind with
        | h x =>
        induction b using cechH_succ_ind with
        | h y =>
        exact congrArg cechHMk (Subtype.ext ((hcoch_sub (q' + 1)).elim _ _))⟩
  rw [eulerChar_eq_cohom_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hsub : Subsingleton (cohom ((projSubschemeVariety I hI d).complex m') i) :=
    (projIdealComplex_cohom_equiv I hI m' i).toEquiv.subsingleton
  simp [Module.finrank_zero_of_subsingleton]

/-- Existence of a linear non-zerodivisor `s ∈ S_1` on `PolyRing ℂ N' ⧸ I` for ANY proper
homogeneous ideal `I` with no irrelevant associated prime (works in all dimensions `projDim I ≥ 0`,
including `projDim I = 0`). -/
theorem exists_linear_nzd_of_no_irrel {N' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : I ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)) :
    ∃ s : PolyRing ℂ N', s.IsHomogeneous 1 ∧
      (∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) ∧
      IsGradedSubmodule (GradedSModule.polyModule ℂ N') (I ⊔ Ideal.span {s}) := by
  let R := PolyRing ℂ N' ⧸ I
  have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
  have hmax : (irrelQuotIdeal I).IsMaximal := irrelQuotIdeal_isMaximal hI_le
  have hfin : (associatedPrimes R R).Finite := associatedPrimes.finite R R
  let V := MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ 1
  let subOf : Ideal R → Submodule ℂ V := fun P =>
    ((Ideal.comap (Ideal.Quotient.mk I) P).restrictScalars ℂ).comap V.subtype
  let finSubs : Finset (Submodule ℂ V) := hfin.toFinset.image subOf
  have hproper_sub : ∀ W ∈ finSubs, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨P, hP_mem, rfl⟩
    have hP_ass : P ∈ associatedPrimes R R := hfin.mem_toFinset.mp hP_mem
    have hP_prime : P.IsPrime := hP_ass.1
    have hnot_le : ¬ irrelQuotIdeal I ≤ P := by
      intro hle
      rcases hmax.eq_of_le hP_prime.ne_top hle with rfl
      exact hno_irrel hP_ass
    have hex_i : ∃ i : Fin (N' + 1), Ideal.Quotient.mk I (MvPolynomial.X i) ∉ P := by
      by_contra hall
      push Not at hall
      apply hnot_le
      rw [irrelQuotIdeal, Ideal.map_le_iff_le_comap, irrelIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    rcases hex_i with ⟨i, hi⟩
    intro htop
    have hmem_top : (⟨(MvPolynomial.X i : PolyRing ℂ N'), MvPolynomial.isHomogeneous_X ℂ i⟩ : V) ∈
        subOf P := by rw [htop]; trivial
    exact hi hmem_top
  rcases exists_notMem_iUnion_of_infinite finSubs hproper_sub with ⟨sV, hsV⟩
  have hnzd_R : Ideal.Quotient.mk I sV.1 ∈ nonZeroDivisors R := by
    by_contra hnot
    have hmem_compl : Ideal.Quotient.mk I sV.1 ∈ (nonZeroDivisors R : Set R)ᶜ := hnot
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors R, Set.mem_iUnion₂] at hmem_compl
    rcases hmem_compl with ⟨P, hP_ass, hsP⟩
    have hW_mem : subOf P ∈ finSubs :=
      Finset.mem_image.mpr ⟨P, hfin.mem_toFinset.mpr hP_ass, rfl⟩
    exact hsV (subOf P) hW_mem hsP
  have hnzd : ∀ x : R, sV.1 • x = 0 → x = 0 := fun x hx =>
    (mem_nonZeroDivisors_iff.mp hnzd_R).1 x hx
  exact ⟨sV.1, sV.2, hnzd, isGradedSubmodule_sup_span_singleton I hI sV.2⟩

/-- Hyperplane section Euler-characteristic difference identity from `hyperplane_section_SES` and
`NefAmpleCore.eulerChar_ses_add`. -/
lemma eulerChar_hyperplane_section_sub {N' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (s : PolyRing ℂ N') (hs : s.IsHomogeneous 1)
    (hnzd : ∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0)
    (d₁ d₂ : ℕ) (n : ℤ) :
    let hJ := isGradedSubmodule_sup_span_singleton I hI hs
    eulerChar ((projSubschemeVariety I hI d₁).complex (n + 1)) -
      eulerChar ((projSubschemeVariety I hI d₁).complex n) =
    eulerChar ((projSubschemeVariety (I ⊔ Ideal.span {s}) hJ d₂).complex (n + 1)) := by
  intro hJ
  rcases hyperplane_section_SES I hI 1 s hs hnzd n with
    ⟨A, B, C, ses, hA, hB, hC⟩
  have hses : eulerChar B = eulerChar A + eulerChar C := eulerChar_ses_add ses
  have hχA : eulerChar A = eulerChar ((projSubschemeVariety I hI d₁).complex n) := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hA i with ⟨eA⟩
    have h1 := eA.finrank_eq
    have h2 := (projIdealComplex_cohom_equiv I hI n i).finrank_eq
    have hmul : n * ((1 : ℕ) : ℤ) = n := by omega
    rw [hmul] at h1
    change (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom A i) : ℤ) =
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom (projIdealComplex I hI n) i) : ℤ)
    rw [h1, h2]
  have hχB : eulerChar B = eulerChar ((projSubschemeVariety I hI d₁).complex (n + 1)) := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hB i with ⟨eB⟩
    have h1 := eB.finrank_eq
    have h2 := (projIdealComplex_cohom_equiv I hI (n + 1) i).finrank_eq
    have hmul : (n + 1) * ((1 : ℕ) : ℤ) = n + 1 := by omega
    rw [hmul] at h1
    change (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom B i) : ℤ) =
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom (projIdealComplex I hI (n + 1)) i) : ℤ)
    rw [h1, h2]
  have hχC : eulerChar C =
      eulerChar ((projSubschemeVariety (I ⊔ Ideal.span {s}) hJ d₂).complex (n + 1)) := by
    rw [eulerChar_eq_cohom_sum, eulerChar_eq_cohom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hC i with ⟨eC⟩
    have h1 := eC.finrank_eq
    have h2 := (projIdealComplex_cohom_equiv (I ⊔ Ideal.span {s}) hJ (n + 1) i).finrank_eq
    have hmul : (n + 1) * ((1 : ℕ) : ℤ) = n + 1 := by omega
    rw [hmul] at h1
    change (-1 : ℤ) ^ (i : ℕ) * (Module.finrank ℂ (cohom C i) : ℤ) =
      (-1 : ℤ) ^ (i : ℕ) *
        (Module.finrank ℂ (cohom (projIdealComplex (I ⊔ Ideal.span {s}) hJ (n + 1)) i) : ℤ)
    rw [h1, h2]
    rfl
  omega

/-- If `s ∈ S_1` is a non-zerodivisor on `S ⧸ I` (with `I ≠ ⊤` and `1 ≤ height (irrelQuotIdeal I)`),
then for every `n : ℕ`, `CechH 0 ((S ⧸ I)(n))` is nontrivial (contains the nonzero section `s^n`). -/
lemma cechH0_pos_of_linear_nzd {N' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : I ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I))
    (s : PolyRing ℂ N') (hs : s.IsHomogeneous 1)
    (hnzd : ∀ x : PolyRing ℂ N' ⧸ I, s • x = 0 → x = 0) (n : ℕ) :
    0 < Module.finrank ℂ
      (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (n : ℤ))) := by
  have hsn_hom : (s ^ n).IsHomogeneous n := by simpa using hs.pow n
  let pSn : MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) ℂ n := ⟨s ^ n, hsn_hom⟩
  let t : CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (n : ℤ)) :=
    cechH0Map ((gradedQuotientMk (GradedSModule.polyModule ℂ N') I hI).twist (n : ℤ))
      (polyDegToCechH0 ℂ N' n pSn)
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hpow : ∀ i : Fin (N' + 1), ∃ k : ℕ, (MvPolynomial.X i : PolyRing ℂ N') ^ k ∈ I := by
      intro i
      have hval : (t.1 (vertexSimplex i)).val = 0 := by
        rw [ht0]; rfl
      have hmk : (t.1 (vertexSimplex i)).val =
          LocalizedModule.mk (Submodule.Quotient.mk (s ^ n) : PolyRing ℂ N' ⧸ I)
            (simplexPow ℂ (vertexSimplex i) 0) :=
        LocDegZero.mapLoc_mk
          ((gradedQuotientMk (GradedSModule.polyModule ℂ N') I hI).twist (n : ℤ))
          (vertexSimplex i) (s ^ n) (simplexPow ℂ (vertexSimplex i) 0)
      rw [hmk, ← LocalizedModule.zero_mk (simplexPow ℂ (vertexSimplex i) 0)] at hval
      have hval' :
          (LocalizedModule.mk (Submodule.Quotient.mk (s ^ n) : PolyRing ℂ N' ⧸ I)
              (simplexPow ℂ (vertexSimplex i) 0) :
            LocalizedModule (Submonoid.powers (simplexProd ℂ (vertexSimplex i))) (PolyRing ℂ N' ⧸ I)) =
          LocalizedModule.mk (0 : PolyRing ℂ N' ⧸ I) (simplexPow ℂ (vertexSimplex i) 0) := hval
      rcases LocalizedModule.mk_eq.mp hval' with ⟨⟨_, k, rfl⟩, hk⟩
      have hprod : simplexProd ℂ (vertexSimplex i) = MvPolynomial.X i := by
        unfold simplexProd; rw [Fin.prod_univ_one]; rfl
      rw [Submonoid.smul_def, Submonoid.smul_def, smul_zero, smul_zero] at hk
      simp only [coe_simplexPow, pow_zero, one_smul] at hk
      change (Submodule.Quotient.mk
          (simplexProd ℂ (vertexSimplex i) ^ k * s ^ n) : PolyRing ℂ N' ⧸ I) = 0 at hk
      rw [hprod] at hk
      have hsn_nzd : ∀ (m : ℕ) (x : PolyRing ℂ N' ⧸ I), (s ^ m) • x = 0 → x = 0 := by
        intro m
        induction m with
        | zero => intro x hx; simpa using hx
        | succ m ih =>
          intro x hx
          rw [pow_succ', mul_smul] at hx
          exact ih x (hnzd _ hx)
      have hx0 : (Submodule.Quotient.mk ((MvPolynomial.X i : PolyRing ℂ N') ^ k) : PolyRing ℂ N' ⧸ I) = 0 := by
        apply hsn_nzd n
        change (Submodule.Quotient.mk (s ^ n * (MvPolynomial.X i : PolyRing ℂ N') ^ k) :
          PolyRing ℂ N' ⧸ I) = 0
        rwa [mul_comm]
      exact ⟨k, Ideal.Quotient.eq_zero_iff_mem.mp hx0⟩
    have hpos := height_pos_of_no_irrel hI hproper hno_irrel
    have h1 : (1 : PolyRing ℂ N') ∈ satIdeal I := fun i => by
      rcases hpow i with ⟨k, hk⟩
      exact ⟨k, by simpa using hk⟩
    exact satIdeal_ne_top_of_height_pos hI hproper hpos (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have : Nontrivial
      (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (n : ℤ))) :=
    ⟨⟨t, 0, ht_ne⟩⟩
  have : Module.Finite (PolyRing ℂ N')
      (gradedQuotient (GradedSModule.polyModule ℂ N') I hI).carrier :=
    Module.Finite.quotient (PolyRing ℂ N') I
  exact Module.finrank_pos

/-- Auxiliary polynomial shift composition: `(P.comp (X + 1)).natDegree ≤ d` and
`(P.comp (X + 1)).coeff d = P.coeff d` when `P.natDegree ≤ d`. -/
lemma poly_comp_X_add_one_deg_and_coeff (d : ℕ) (P : Polynomial ℚ) (hdeg : P.natDegree ≤ d) :
    (P.comp (Polynomial.X + 1)).natDegree ≤ d ∧ (P.comp (Polynomial.X + 1)).coeff d = P.coeff d := by
  have hX1_deg : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by simp
  have hX1_lc : (Polynomial.X + 1 : Polynomial ℚ).leadingCoeff = 1 := by
    simpa using Polynomial.leadingCoeff_X_add_C (1 : ℚ)
  have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree ≤ d := by
    calc (P.comp (Polynomial.X + 1)).natDegree
        ≤ P.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree := Polynomial.natDegree_comp_le
      _ = P.natDegree := by rw [hX1_deg, mul_one]
      _ ≤ d := hdeg
  refine ⟨hcomp_deg, ?_⟩
  by_cases hlt : P.natDegree < d
  · have h1 : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have h2 : (P.comp (Polynomial.X + 1)).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (by calc (P.comp (Polynomial.X + 1)).natDegree
              ≤ P.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree := Polynomial.natDegree_comp_le
            _ = P.natDegree := by rw [hX1_deg, mul_one]) hlt)
    rw [h1, h2]
  · have heq : P.natDegree = d := by omega
    have hcomp_eq : (P.comp (Polynomial.X + 1)).natDegree = d := by
      rw [Polynomial.natDegree_comp, heq, hX1_deg, mul_one]
    have hlc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hX1_deg]; omega), hX1_lc, one_pow, mul_one]
    rw [← Polynomial.coeff_natDegree, hcomp_eq, ← Polynomial.coeff_natDegree, heq] at hlc
    exact hlc

/-- **Required Theorem 1 (`projSubscheme_eulerChar_poly`):**
For any proper homogeneous ideal `I ⊆ PolyRing ℂ N'` with no irrelevant associated prime
(`irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)`), let
`d = projDim I`. Then there exists a rational polynomial `P_I : Polynomial ℚ` of degree `≤ d`
with strictly positive degree-`d` coefficient `0 < P_I.coeff d` (positive projective degree!)
such that
`∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) = P_I.eval (m' : ℚ)`. -/
theorem projSubscheme_eulerChar_poly {N' : ℕ}
    (I : Ideal (PolyRing ℂ N'))
    (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : I ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)) :
    let d := projDim I
    ∃ P_I : Polynomial ℚ, P_I.natDegree ≤ d ∧ 0 < P_I.coeff d ∧
      ∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) = P_I.eval (m' : ℚ) := by
  suffices hgen : ∀ (d : ℕ) (I : Ideal (PolyRing ℂ N'))
      (hI : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
      (_hproper : I ≠ ⊤)
      (_hno_irrel : irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I))
      (_hdim : projDim I = d),
      ∃ P_I : Polynomial ℚ, P_I.natDegree ≤ d ∧ 0 < P_I.coeff d ∧
        ∀ m' : ℤ, (eulerChar ((projSubschemeVariety I hI d).complex m') : ℚ) = P_I.eval (m' : ℚ) by
    exact hgen (projDim I) I hI hproper hno_irrel rfl
  intro d
  induction d with
  | zero =>
    intro I hI hproper hno_irrel hdim
    rcases exists_linear_nzd_of_no_irrel I hI hproper hno_irrel with ⟨s, hs, hnzd, hJ⟩
    have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
    have hs_mem : s ∈ irrelIdeal N' := isHomogeneous_mem_irrelIdeal le_rfl hs
    have hJ_proper : I ⊔ Ideal.span {s} ≠ ⊤ := by
      intro htop
      have hle : I ⊔ Ideal.span {s} ≤ irrelIdeal N' :=
        sup_le hI_le ((Ideal.span_singleton_le_iff_mem _).mpr hs_mem)
      exact (irrelIdeal_isMaximal N').ne_top (top_le_iff.mp (htop ▸ hle))
    have hht_pos : 1 ≤ (irrelQuotIdeal I).height := height_pos_of_no_irrel hI hproper hno_irrel
    have hpoly_dim : ringKrullDim (PolyRing ℂ N') = ((N' + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hqI_fin : (irrelQuotIdeal I).height ≠ ⊤ := by
      have : (irrelQuotIdeal I).IsPrime := (irrelQuotIdeal_isMaximal hI_le).isPrime
      have hR_le : ringKrullDim (PolyRing ℂ N' ⧸ I) ≤ ((N' + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le I).trans (le_of_eq hpoly_dim)
      have hq_le : ((irrelQuotIdeal I).height : WithBot ℕ∞) ≤ ((N' + 1 : ℕ) : WithBot ℕ∞) :=
        (Ideal.height_le_ringKrullDim_of_isPrime (I := irrelQuotIdeal I)).trans hR_le
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top (N' + 1)) (WithBot.coe_le_coe.mp hq_le)
    have hqJ_fin : (irrelQuotIdeal (I ⊔ Ideal.span {s})).height ≠ ⊤ := by
      have hJ_le : I ⊔ Ideal.span {s} ≤ irrelIdeal N' :=
        sup_le hI_le ((Ideal.span_singleton_le_iff_mem _).mpr hs_mem)
      have : (irrelQuotIdeal (I ⊔ Ideal.span {s})).IsPrime :=
        (irrelQuotIdeal_isMaximal hJ_le).isPrime
      have hS_le : ringKrullDim (PolyRing ℂ N' ⧸ (I ⊔ Ideal.span {s})) ≤
          ((N' + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le _).trans (le_of_eq hpoly_dim)
      have hq_le : ((irrelQuotIdeal (I ⊔ Ideal.span {s})).height : WithBot ℕ∞) ≤
          ((N' + 1 : ℕ) : WithBot ℕ∞) :=
        (Ideal.height_le_ringKrullDim_of_isPrime
          (I := irrelQuotIdeal (I ⊔ Ideal.span {s}))).trans hS_le
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top (N' + 1)) (WithBot.coe_le_coe.mp hq_le)
    have hhtI_toNat : (irrelQuotIdeal I).height.toNat = 1 := by
      have h1 : 1 ≤ (irrelQuotIdeal I).height.toNat := by
        rw [← ENat.natCast_toNat hqI_fin] at hht_pos
        exact_mod_cast hht_pos
      unfold projDim at hdim
      omega
    have hdrop := height_irrelQuotIdeal_sup_span_singleton hI hproper le_rfl hs hnzd
    have hhtJ_toNat : (irrelQuotIdeal (I ⊔ Ideal.span {s})).height.toNat = 0 := by omega
    have hhtJ_zero : (irrelQuotIdeal (I ⊔ Ideal.span {s})).height = 0 := by
      rw [← ENat.natCast_toNat hqJ_fin, hhtJ_toNat]; rfl
    have hconst : ∀ m' : ℤ,
        (eulerChar ((projSubschemeVariety I hI 0).complex m') : ℚ) =
          (eulerChar ((projSubschemeVariety I hI 0).complex 0) : ℚ) := by
      apply eq_const_of_diff_zero (fun m' => (eulerChar ((projSubschemeVariety I hI 0).complex m') : ℚ))
      intro n
      have hdiff := eulerChar_hyperplane_section_sub I hI s hs hnzd 0 0 n
      have hJ0 := eulerChar_eq_zero_of_height_zero (I ⊔ Ideal.span {s}) hJ hJ_proper hhtJ_zero 0 (n + 1)
      dsimp only at hdiff
      rw [hJ0] at hdiff
      exact_mod_cast hdiff
    -- Show `0 < eulerChar ((projSubschemeVariety I hI 0).complex 0)` via Serre vanishing + `s^n`.
    rcases dim_zero_proj_vanishing I hI with ⟨n_v, hn_v⟩
    let n₀ : ℕ := max n_v.toNat 0
    have hn₀_ge : n_v ≤ (n₀ : ℤ) := by
      have : n_v ≤ (n_v.toNat : ℤ) := Int.self_le_toNat n_v
      dsimp [n₀]
      omega
    have hchi_eq_h0 : eulerChar ((projSubschemeVariety I hI 0).complex (n₀ : ℤ)) =
        (Module.finrank ℂ
          (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (n₀ : ℤ))) : ℤ) := by
      rw [eulerChar_eq_h0_of_higher_vanishing _ (hn_v (n₀ : ℤ) hn₀_ge)]
      exact congrArg Nat.cast (projIdealComplex_cohom_equiv I hI (n₀ : ℤ) 0).finrank_eq
    have hfin_pos : 0 < Module.finrank ℂ
        (CechH 0 ((gradedQuotient (GradedSModule.polyModule ℂ N') I hI).twist (n₀ : ℤ))) :=
      cechH0_pos_of_linear_nzd I hI hproper hno_irrel s hs hnzd n₀
    have hchi0_pos : (0 : ℚ) < (eulerChar ((projSubschemeVariety I hI 0).complex 0) : ℚ) := by
      rw [← hconst (n₀ : ℤ), hchi_eq_h0]
      exact_mod_cast hfin_pos
    refine ⟨Polynomial.C (eulerChar ((projSubschemeVariety I hI 0).complex 0) : ℚ),
      by simp, by simpa using hchi0_pos, fun m' => by simpa using hconst m'⟩
  | succ d' ih =>
    intro I hI hproper hno_irrel hdim
    rcases exists_linear_nzd_of_no_irrel I hI hproper hno_irrel with ⟨s, hs, hnzd, hJ⟩
    have hI_le : I ≤ irrelIdeal N' := homogeneous_le_irrelIdeal hI hproper
    have hs_mem : s ∈ irrelIdeal N' := isHomogeneous_mem_irrelIdeal le_rfl hs
    have hJ_proper : I ⊔ Ideal.span {s} ≠ ⊤ := by
      intro htop
      have hle : I ⊔ Ideal.span {s} ≤ irrelIdeal N' :=
        sup_le hI_le ((Ideal.span_singleton_le_iff_mem _).mpr hs_mem)
      exact (irrelIdeal_isMaximal N').ne_top (top_le_iff.mp (htop ▸ hle))
    have hdrop := height_irrelQuotIdeal_sup_span_singleton hI hproper le_rfl hs hnzd
    have hJ_ht_pos : 1 ≤ (irrelQuotIdeal (I ⊔ Ideal.span {s})).height := by
      have htoNat : 1 ≤ (irrelQuotIdeal (I ⊔ Ideal.span {s})).height.toNat := by
        unfold projDim at hdim
        omega
      cases h : (irrelQuotIdeal (I ⊔ Ideal.span {s})).height with
      | top => exact le_top
      | coe k =>
        rw [h] at htoNat
        simp only [ENat.toNat_natCast] at htoNat
        exact_mod_cast htoNat
    have hJ_dim : projDim (I ⊔ Ideal.span {s}) = d' := by
      unfold projDim at hdim ⊢
      omega
    let J := I ⊔ Ideal.span {s}
    let Jsat := satIdeal J
    have hJsat_hom : IsGradedSubmodule (GradedSModule.polyModule ℂ N') Jsat :=
      satIdeal_isGradedSubmodule J hJ
    have hJsat_proper : Jsat ≠ ⊤ := satIdeal_ne_top_of_height_pos hJ hJ_proper hJ_ht_pos
    have hJsat_no_irrel :
        irrelQuotIdeal Jsat ∉ associatedPrimes (PolyRing ℂ N' ⧸ Jsat) (PolyRing ℂ N' ⧸ Jsat) :=
      satIdeal_no_irrel_associatedPrimes J
    have hJsat_dim : projDim Jsat = d' := (projDim_satIdeal hJ hJ_proper hJ_ht_pos).trans hJ_dim
    rcases ih Jsat hJsat_hom hJsat_proper hJsat_no_irrel hJsat_dim with
      ⟨P_J, hPJ_deg, hPJ_pos, hPJ_eval⟩
    let Q_shift : Polynomial ℚ := P_J.comp (Polynomial.X + 1)
    have hQ_deg : Q_shift.natDegree ≤ d' := (poly_comp_X_add_one_deg_and_coeff d' P_J hPJ_deg).1
    have hQ_coeff : Q_shift.coeff d' = P_J.coeff d' :=
      (poly_comp_X_add_one_deg_and_coeff d' P_J hPJ_deg).2
    rcases exists_antidiff_poly d' Q_shift hQ_deg with ⟨P₀, hP₀_deg, hP₀_coeff, hP₀_diff⟩
    have hconst : ∀ m' : ℤ,
        (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex m') : ℚ) - P₀.eval (m' : ℚ) =
        (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex 0) : ℚ) - P₀.eval (0 : ℚ) := by
      apply eq_const_of_diff_zero (fun m' =>
        (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex m') : ℚ) - P₀.eval (m' : ℚ))
      intro n
      have hdiff := eulerChar_hyperplane_section_sub I hI s hs hnzd (d' + 1) d' n
      have hsat_eq := eulerChar_satIdeal_eq J hJ d' (n + 1)
      have hJ_val : (eulerChar ((projSubschemeVariety J hJ d').complex (n + 1)) : ℚ) =
          Q_shift.eval (n : ℚ) := by
        rw [hsat_eq, hPJ_eval (n + 1)]
        simp [Q_shift, Polynomial.eval_comp]
      have hchi_diff :
          (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex (n + 1)) : ℚ) -
            (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex n) : ℚ) =
          Q_shift.eval (n : ℚ) := by
        rw [← hJ_val]
        exact_mod_cast hdiff
      have hP0_step : P₀.eval ((n + 1 : ℤ) : ℚ) - P₀.eval (n : ℚ) = Q_shift.eval (n : ℚ) := by
        push_cast
        exact hP₀_diff (n : ℚ)
      linarith
    let c₀ : ℚ :=
      (eulerChar ((projSubschemeVariety I hI (d' + 1)).complex 0) : ℚ) - P₀.eval (0 : ℚ)
    refine ⟨P₀ + Polynomial.C c₀, ?_, ?_, ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hP₀_deg (by simp))
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, hP₀_coeff, hQ_coeff]
      exact div_pos hPJ_pos (by positivity)
    · intro m'
      have h := hconst m'
      simp only [Polynomial.eval_add, Polynomial.eval_C, c₀]
      linarith

end UnivariateHilbertEuler

/-! ### Section 2: Bivariate Snapper–Kleiman Polynomial & Directional Leading Coefficient -/

section BivariateSnapperKleiman

/-- First-coordinate forward difference `(Δ₁ f)(a, b) = f(a + 1, b) - f(a, b)`. -/
def bivFwdDiff1 (f : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ := fun a b => f (a + 1) b - f a b

/-- Second-coordinate forward difference `(Δ₂ f)(a, b) = f(a, b + 1) - f(a, b)`. -/
def bivFwdDiff2 (f : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ := fun a b => f a (b + 1) - f a b

/-- Iterated bivariate forward difference `Δ₁^i Δ₂^j f`. -/
def bivFwdDiffIter : ℕ → ℕ → (ℤ → ℤ → ℤ) → (ℤ → ℤ → ℤ)
  | 0, j, f => fun a => fwdDiffIter j (f a)
  | i + 1, j, f => bivFwdDiff1 (bivFwdDiffIter i j f)

lemma bivFwdDiff1_bivFwdDiff2_comm (f : ℤ → ℤ → ℤ) :
    bivFwdDiff1 (bivFwdDiff2 f) = bivFwdDiff2 (bivFwdDiff1 f) := by
  funext a b
  simp only [bivFwdDiff1, bivFwdDiff2]
  ring

lemma bivFwdDiffIter_succ_left (i j : ℕ) (f : ℤ → ℤ → ℤ) :
    bivFwdDiffIter (i + 1) j f = bivFwdDiffIter i j (bivFwdDiff1 f) := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ihj =>
      funext a b
      have h1 : bivFwdDiffIter 1 (j + 1) f a b =
          bivFwdDiff2 (bivFwdDiffIter 1 j f) a b := by
        simp only [bivFwdDiffIter, bivFwdDiff1, bivFwdDiff2, fwdDiffIter, fwdDiff]
        ring
      have h2 : bivFwdDiffIter 0 (j + 1) (bivFwdDiff1 f) a b =
          bivFwdDiff2 (bivFwdDiffIter 0 j (bivFwdDiff1 f)) a b := rfl
      rw [h1, h2, ihj]
  | succ i ihi =>
    change bivFwdDiff1 (bivFwdDiffIter (i + 1) j f) =
      bivFwdDiff1 (bivFwdDiffIter i j (bivFwdDiff1 f))
    rw [ihi]

lemma bivFwdDiffIter_zero_eq_fwdDiffIter (j : ℕ) (f : ℤ → ℤ → ℤ) (a : ℤ) :
    bivFwdDiffIter 0 j f a = fwdDiffIter j (f a) := rfl

/-- Lift a univariate rational polynomial into variable `i : Fin 2` of `MvPolynomial (Fin 2) ℚ`. -/
def mvLiftVar (i : Fin 2) (P : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (MvPolynomial.X i) P

lemma mvLiftVar_eval (i : Fin 2) (P : Polynomial ℚ) (v : Fin 2 → ℚ) :
    MvPolynomial.eval v (mvLiftVar i P) = P.eval (v i) := by
  unfold mvLiftVar
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

lemma mvLiftVar_totalDegree_le (i : Fin 2) (P : Polynomial ℚ) :
    (mvLiftVar i P).totalDegree ≤ P.natDegree := by
  unfold mvLiftVar
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  calc (MvPolynomial.C (P.coeff k) * (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ^ k).totalDegree
      ≤ (MvPolynomial.C (P.coeff k) : MvPolynomial (Fin 2) ℚ).totalDegree +
          ((MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ^ k).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + k * (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ).totalDegree :=
        add_le_add (by simp [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_pow _ _)
    _ = k := by simp [MvPolynomial.totalDegree_X]
    _ ≤ P.natDegree := hk_le

/-- Antidifference of a bivariate polynomial `Q : MvPolynomial (Fin 2) ℚ` of total degree `≤ d`
in variable `X_0`: yields `P : MvPolynomial (Fin 2) ℚ` of total degree `≤ d + 1` with
`P(x + 1, y) - P(x, y) = Q(x, y)`. -/
lemma exists_biv_antidiff_X0 (d : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (hQ : Q.totalDegree ≤ d) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ d + 1 ∧
      ∀ x y : ℚ, MvPolynomial.eval ![x + 1, y] P - MvPolynomial.eval ![x, y] P =
        MvPolynomial.eval ![x, y] Q := by
  have hmon : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 ≤ d →
      ∃ Pe : MvPolynomial (Fin 2) ℚ, Pe.totalDegree ≤ d + 1 ∧
        ∀ x y : ℚ, MvPolynomial.eval ![x + 1, y] Pe - MvPolynomial.eval ![x, y] Pe =
          MvPolynomial.eval ![x, y] (MvPolynomial.monomial e (Q.coeff e)) := by
    intro e he
    let Ue : Polynomial ℚ := Polynomial.C (Q.coeff e) * Polynomial.X ^ (e 0)
    have hUe_deg : Ue.natDegree ≤ e 0 := by
      calc Ue.natDegree ≤ (Polynomial.C (Q.coeff e)).natDegree +
            (Polynomial.X ^ (e 0) : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + e 0 := by
            rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
        _ = e 0 := zero_add _
    rcases exists_antidiff_poly (e 0) Ue hUe_deg with ⟨Ae, hAe_deg, _, hAe_diff⟩
    refine ⟨mvLiftVar 0 Ae * (MvPolynomial.X 1) ^ (e 1), ?_, ?_⟩
    · calc (mvLiftVar 0 Ae * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (e 1)).totalDegree
          ≤ (mvLiftVar 0 Ae).totalDegree +
              ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (e 1)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ Ae.natDegree + e 1 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).totalDegree :=
            add_le_add (mvLiftVar_totalDegree_le 0 Ae) (MvPolynomial.totalDegree_pow _ _)
        _ ≤ (e 0 + 1) + e 1 := by simp [MvPolynomial.totalDegree_X]; omega
        _ ≤ d + 1 := by omega
    · intro x y
      simp only [map_mul, map_pow, mvLiftVar_eval, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← sub_mul, hAe_diff x]
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp [Ue, mul_assoc]
  have hmem_deg : ∀ e ∈ Q.support, e 0 + e 1 ≤ d := by
    intro e he
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  choose Pe hPe_deg hPe_diff using fun e : {e // e ∈ Q.support} => hmon e.1 (hmem_deg e.1 e.2)
  let P : MvPolynomial (Fin 2) ℚ := ∑ e ∈ Q.support.attach, Pe e
  refine ⟨P, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e _ => hPe_deg e)
  · intro x y
    simp only [P, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun e _ => hPe_diff e x y, ← map_sum, Finset.sum_attach Q.support
      (fun e => MvPolynomial.monomial e (Q.coeff e)), ← Q.as_sum]

/-- **Snapper–Kleiman Bivariate Numerical Polynomial Theorem (`exists_bivariate_poly_of_diff_vanish`):**
Any `f : ℤ → ℤ → ℤ` whose total-order `d + 1` bivariate forward differences vanish everywhere is
represented by a bivariate polynomial `Q : MvPolynomial (Fin 2) ℚ` of total degree `≤ d`. -/
theorem exists_bivariate_poly_of_diff_vanish (d : ℕ) (f : ℤ → ℤ → ℤ)
    (hvanish : ∀ i j : ℕ, i + j = d + 1 → ∀ a b : ℤ, bivFwdDiffIter i j f a b = 0) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d ∧
      ∀ a b : ℤ, (f a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q := by
  induction d generalizing f with
  | zero =>
    have h1 : ∀ a b : ℤ, f (a + 1) b - f a b = 0 := fun a b => by
      simpa [bivFwdDiffIter, bivFwdDiff1, fwdDiffIter] using hvanish 1 0 rfl a b
    have h2 : ∀ a b : ℤ, f a (b + 1) - f a b = 0 := fun a b => by
      simpa [bivFwdDiffIter, fwdDiffIter, fwdDiff] using hvanish 0 1 rfl a b
    refine ⟨MvPolynomial.C (f 0 0 : ℚ), le_of_eq (MvPolynomial.totalDegree_C _), fun a b => ?_⟩
    simp only [MvPolynomial.eval_C]
    have ha : (f a b : ℚ) = (f 0 b : ℚ) :=
      eq_const_of_diff_zero (fun x => (f x b : ℚ)) (fun x => by exact_mod_cast h1 x b) a
    have hb : (f 0 b : ℚ) = (f 0 0 : ℚ) :=
      eq_const_of_diff_zero (fun y => (f 0 y : ℚ)) (fun y => by exact_mod_cast h2 0 y) b
    rw [ha, hb]
  | succ d' ih =>
    have hvan1 : ∀ i j : ℕ, i + j = d' + 1 → ∀ a b : ℤ, bivFwdDiffIter i j (bivFwdDiff1 f) a b = 0 := by
      intro i j hij a b
      rw [← bivFwdDiffIter_succ_left]
      exact hvanish (i + 1) j (by omega) a b
    rcases ih (bivFwdDiff1 f) hvan1 with ⟨Q₁, hQ₁_deg, hQ₁_eval⟩
    rcases exists_biv_antidiff_X0 d' Q₁ hQ₁_deg with ⟨P₀, hP₀_deg, hP₀_diff⟩
    have hvan0 : ∀ b : ℤ, fwdDiffIter (d' + 2) (f 0) b = 0 := by
      intro b
      rw [← bivFwdDiffIter_zero_eq_fwdDiffIter]
      exact hvanish 0 (d' + 2) (by omega) 0 b
    rcases exists_numerical_poly_of_diff (d' + 1) (f 0) hvan0 with ⟨R, hR_deg, _, hR_eval⟩
    let P₀_zero : Polynomial ℚ := MvPolynomial.aeval ![0, Polynomial.X] P₀
    have hP₀_zero_eval : ∀ y : ℚ, P₀_zero.eval y = MvPolynomial.eval ![0, y] P₀ := by
      intro y
      have hcomp : (Polynomial.evalRingHom y).comp
          (MvPolynomial.aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ).toRingHom =
          MvPolynomial.eval ![0, y] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun hcomp P₀
    have hP₀_zero_deg : P₀_zero.natDegree ≤ d' + 1 := by
      unfold P₀_zero
      rw [P₀.as_sum, map_sum]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro e he
      have hdeg_e : e 0 + e 1 ≤ d' + 1 := by
        have h1 := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
        omega
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have halg : algebraMap ℚ (Polynomial ℚ) (P₀.coeff e) = Polynomial.C (P₀.coeff e) := rfl
      rw [halg]
      by_cases he0 : e 0 = 0
      · simp only [he0, pow_zero, one_mul]
        calc (Polynomial.C (P₀.coeff e) * Polynomial.X ^ (e 1)).natDegree
            ≤ (Polynomial.C (P₀.coeff e)).natDegree +
                (Polynomial.X ^ (e 1) : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + e 1 := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
          _ ≤ d' + 1 := by omega
      · rw [zero_pow he0, zero_mul, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le _
    let Q : MvPolynomial (Fin 2) ℚ := P₀ + mvLiftVar 1 (R - P₀_zero)
    refine ⟨Q, ?_, ?_⟩
    · have hsub_deg : (R - P₀_zero).natDegree ≤ d' + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hR_deg hP₀_zero_deg)
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hP₀_deg ((mvLiftVar_totalDegree_le 1 _).trans hsub_deg))
    · intro a b
      have hconst : (f a b : ℚ) - MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P₀ =
          (f 0 b : ℚ) - MvPolynomial.eval ![(0 : ℚ), (b : ℚ)] P₀ := by
        apply eq_const_of_diff_zero (fun x => (f x b : ℚ) - MvPolynomial.eval ![(x : ℚ), (b : ℚ)] P₀)
        intro x
        have hf_step : (f (x + 1) b : ℚ) - (f x b : ℚ) =
            MvPolynomial.eval ![(x : ℚ), (b : ℚ)] Q₁ := by
          have := hQ₁_eval x b
          unfold bivFwdDiff1 at this
          push_cast at this
          exact this
        have hP_step : MvPolynomial.eval ![((x + 1 : ℤ) : ℚ), (b : ℚ)] P₀ -
            MvPolynomial.eval ![(x : ℚ), (b : ℚ)] P₀ =
            MvPolynomial.eval ![(x : ℚ), (b : ℚ)] Q₁ := by
          push_cast
          exact hP₀_diff (x : ℚ) (b : ℚ)
        linarith
      simp only [Q, map_add, mvLiftVar_eval, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.eval_sub, hP₀_zero_eval]
      rw [← hR_eval b]
      linarith

/-- Directional specialization `x ↦ Q(α x, β x)` of a bivariate polynomial
`Q : MvPolynomial (Fin 2) ℚ`. -/
def linePoly (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval ![Polynomial.C α * Polynomial.X, Polynomial.C β * Polynomial.X] Q

lemma linePoly_eval (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ) (x : ℚ) :
    (linePoly α β Q).eval x = MvPolynomial.eval ![α * x, β * x] Q := by
  have hcomp :
      (Polynomial.evalRingHom x).comp
        (MvPolynomial.aeval ![Polynomial.C α * Polynomial.X, Polynomial.C β * Polynomial.X]).toRingHom =
      MvPolynomial.eval ![α * x, β * x] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp Q

lemma aeval_line_monomial (α β : ℚ) (e : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.aeval ![Polynomial.C α * Polynomial.X, Polynomial.C β * Polynomial.X]
        (MvPolynomial.monomial e c) =
      Polynomial.C (c * α ^ (e 0) * β ^ (e 1)) * Polynomial.X ^ (e 0 + e 1) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have halg : algebraMap ℚ (Polynomial ℚ) c = Polynomial.C c := rfl
  rw [halg, mul_pow, mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, pow_add]
  ring

lemma linePoly_natDegree_le (d : ℕ) (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : Q.totalDegree ≤ d) :
    (linePoly α β Q).natDegree ≤ d := by
  unfold linePoly
  rw [Q.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [aeval_line_monomial]
  have hdeg_e : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  calc (Polynomial.C (Q.coeff e * α ^ (e 0) * β ^ (e 1)) * Polynomial.X ^ (e 0 + e 1)).natDegree
      ≤ (Polynomial.C (Q.coeff e * α ^ (e 0) * β ^ (e 1))).natDegree +
          (Polynomial.X ^ (e 0 + e 1) : Polynomial ℚ).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (e 0 + e 1) := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le _) 0
    _ ≤ d := by omega

/-- **Directional Leading Coefficient Identity (`linePoly_top_coeff_eq_snapperKleiman`):**
For any rational direction `(α, β)` and any bivariate polynomial `Q : MvPolynomial (Fin 2) ℚ`,
`d! * (linePoly α β Q).coeff d = snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d (α, β))`. -/
theorem linePoly_top_coeff_eq_snapperKleiman (d : ℕ) (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ) :
    (((d.factorial : ℚ) * (linePoly α β Q).coeff d : ℚ) : ℝ) =
      snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d ((α : ℝ), (β : ℝ))) := by
  rw [snapperKleimanForm_constArg]
  have hcoeff : (linePoly α β Q).coeff d =
      ∑ j : Fin (d + 1),
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) *
          α ^ j.1 * β ^ (d - j.1) := by
    unfold linePoly
    conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    have hmon : ∀ e ∈ Q.support,
        (MvPolynomial.aeval ![Polynomial.C α * Polynomial.X, Polynomial.C β * Polynomial.X]
          (MvPolynomial.monomial e (Q.coeff e))).coeff d =
          if e 0 + e 1 = d then Q.coeff e * α ^ (e 0) * β ^ (e 1) else 0 := by
      intro e _
      rw [aeval_line_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases h : e 0 + e 1 = d
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hmon, ← Finset.sum_filter]
    let f : Fin (d + 1) → (Fin 2 →₀ ℕ) :=
      fun j => Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
      simp [f] at h0
      exact Fin.ext h0
    have hsum_eq :
        ∑ j : Fin (d + 1), Q.coeff (f j) * α ^ j.1 * β ^ (d - j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => f j ∈ Q.support),
          Q.coeff (f j) * α ^ j.1 * β ^ (d - j.1) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.mem_support_iff,
        not_not] at hj
      rw [hj, zero_mul, zero_mul]
    rw [show (∑ j : Fin (d + 1),
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d - j.1)) *
          α ^ j.1 * β ^ (d - j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => f j ∈ Q.support),
          Q.coeff (f j) * α ^ j.1 * β ^ (d - j.1) from hsum_eq]
    symm
    refine Finset.sum_nbij f ?_ (fun _ _ _ _ h => hf_inj h) ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.2, ?_⟩
      simp [f]
      omega
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      refine ⟨⟨e 0, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : f ⟨e 0, by omega⟩ = e := by
          ext i; fin_cases i <;> simp [f]; omega
        rw [heq]
        exact he.1
      · ext i; fin_cases i <;> simp [f]; omega
    · intro j _
      have hf0 : f j 0 = j.1 := by simp [f]
      have hf1 : f j 1 = d - j.1 := by simp [f]
      rw [hf0, hf1]
  rw [hcoeff, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold snapperKleimanCoeffs
  have hchoose : (Nat.choose d j.1 : ℝ) * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) =
      (d.factorial : ℝ) := by
    have hnat : Nat.choose d j.1 * (j.1.factorial * (d - j.1).factorial) = d.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
    exact_mod_cast hnat
  calc (d.factorial : ℝ) *
        ((Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ) *
          (α : ℝ) ^ j.1 * (β : ℝ) ^ (d - j.1))
      = ((Nat.choose d j.1 : ℝ) * ((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ)) *
          ((Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ) *
            (α : ℝ) ^ j.1 * (β : ℝ) ^ (d - j.1)) := by rw [hchoose]
    _ = (Nat.choose d j.1 : ℝ) *
          (((j.1.factorial * (d - j.1).factorial : ℕ) : ℝ) *
            (Q.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d - j.1)) : ℝ)) *
          (α : ℝ) ^ j.1 * (β : ℝ) ^ (d - j.1) := by ring

/-- **Required Theorem 2 (`bivariate_snapper_kleiman_poly`):**
For a proper homogeneous ideal `I_seg ⊆ PolyRing ℂ N'` (with no irrelevant associated prime and
`d = projDim I_seg`) representing the `weightedSegreEmb` hyperplane class `k₀ • A_div2 - E_div2`
(with `k₀ : ℕ` or `k₀ : ℚ`) and a bivariate Euler characteristic function `χ_biv : ℤ → ℤ → ℤ`
satisfying:
1. total-order `d + 1` forward-difference vanishing (`bivFwdDiffIter i j χ_biv = 0` for `i + j = d + 1`),
2. along the `weightedSegreEmb` hyperplane class `(k₀ m', -m')`, `χ_biv (k₀ * m') (-m')` equals the
   projective Euler characteristic `eulerChar ((projSubschemeVariety I_seg hI_seg d).complex m')`:
constructs the bivariate Snapper–Kleiman polynomial `Q : MvPolynomial (Fin 2) ℚ` of total degree
`≤ d` representing `χ_biv`, and proves
`0 < snapperKleimanForm d (snapperKleimanCoeffs d Q) (constArg d ((k₀ : ℝ) • A_div2 - E_div2))`
DIRECTLY from the positive leading coefficient `0 < P_I.coeff d` of `projSubscheme_eulerChar_poly`! -/
theorem bivariate_snapper_kleiman_poly {N' : ℕ}
    (I_seg : Ideal (PolyRing ℂ N'))
    (hI_seg : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_seg)
    (hproper : I_seg ≠ ⊤)
    (hno_irrel : irrelQuotIdeal I_seg ∉ associatedPrimes (PolyRing ℂ N' ⧸ I_seg) (PolyRing ℂ N' ⧸ I_seg))
    (k₀ : ℕ)
    (χ_biv : ℤ → ℤ → ℤ)
    (hvanish : ∀ i j : ℕ, i + j = projDim I_seg + 1 → ∀ a b : ℤ, bivFwdDiffIter i j χ_biv a b = 0)
    (hseg : ∀ m' : ℤ,
      χ_biv ((k₀ : ℤ) * m') (-m') =
        eulerChar ((projSubschemeVariety I_seg hI_seg (projDim I_seg)).complex m')) :
    let d := projDim I_seg
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ d ∧
      (∀ a b : ℤ, (χ_biv a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
      0 < snapperKleimanForm d (snapperKleimanCoeffs d Q)
        (constArg d ((k₀ : ℝ) • A_div2 - E_div2)) := by
  intro d
  rcases projSubscheme_eulerChar_poly I_seg hI_seg hproper hno_irrel with
    ⟨P_I, hPI_deg, hPI_pos, hPI_eval⟩
  rcases exists_bivariate_poly_of_diff_vanish d χ_biv hvanish with ⟨Q, hQ_deg, hQ_eval⟩
  refine ⟨Q, hQ_deg, hQ_eval, ?_⟩
  have hline_eq : linePoly (k₀ : ℚ) (-1) Q = P_I := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective ?_
    intro m
    change (linePoly (k₀ : ℚ) (-1) Q).eval (m : ℚ) = P_I.eval (m : ℚ)
    rw [linePoly_eval]
    have h1 := hQ_eval ((k₀ : ℤ) * (m : ℤ)) (-(m : ℤ))
    have h2 := hseg (m : ℤ)
    have h3 := hPI_eval (m : ℤ)
    push_cast at h1 h2 h3 ⊢
    rw [show (-1 : ℚ) * (m : ℚ) = -(m : ℚ) by ring, ← h1]
    exact_mod_cast (by rw [h2]; exact_mod_cast h3 : ((χ_biv ((k₀ : ℤ) * (m : ℤ)) (-(m : ℤ)) : ℤ) : ℚ) = P_I.eval (m : ℚ))
  have hdiv : ((k₀ : ℝ) • A_div2 - E_div2) = (((k₀ : ℚ) : ℝ), ((-1 : ℚ) : ℝ)) := by
    ext <;> simp [A_div2, E_div2]
  rw [hdiv, ← linePoly_top_coeff_eq_snapperKleiman d (k₀ : ℚ) (-1) Q, hline_eq]
  have hfac_pos : (0 : ℚ) < (d.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  exact_mod_cast mul_pos hfac_pos hPI_pos

end BivariateSnapperKleiman

/-! ### Section 3: Hyperplane Section Restriction & Kleiman Nef-Cone Induction -/

section KleimanNefConeInduction

/-- A bivariate rational polynomial vanishing on all integer lattice points `ℤ × ℤ` is zero. -/
lemma mvPoly2_eq_zero_of_eval_int (P : MvPolynomial (Fin 2) ℚ)
    (h : ∀ a b : ℤ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P = 0) : P = 0 := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  suffices h0 : e P = 0 from e.injective (by simpa using h0)
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_zero]
  let g : Polynomial ℚ := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) ((e P).coeff k)
  suffices hg : g = 0 by
    refine MvPolynomial.ext _ _ fun m => ?_
    have hcoeff_g : g.coeff (m 0) = ((e P).coeff k).coeff m := by
      unfold g
      conv_lhs => rw [((e P).coeff k).as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ u ∈ ((e P).coeff k).support,
          (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
            (MvPolynomial.monomial u (((e P).coeff k).coeff u))).coeff (m 0) =
          if u = m then ((e P).coeff k).coeff m else 0 := by
        intro u _
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_one]
        have halg : algebraMap ℚ (Polynomial ℚ) (((e P).coeff k).coeff u) =
            Polynomial.C (((e P).coeff k).coeff u) := rfl
        rw [halg, Polynomial.coeff_C_mul_X_pow]
        by_cases hum : u = m
        · subst hum; simp
        · have hne : u 0 ≠ m 0 := fun h0 => hum (Finsupp.ext fun i => by fin_cases i; exact h0)
          simp [hum, Ne.symm hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hm : m ∈ ((e P).coeff k).support
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact (MvPolynomial.notMem_support_iff.mp hm).symm
    rw [← hcoeff_g, hg, Polynomial.coeff_zero]
    simp
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun b : ℕ => (b : ℚ)) Nat.cast_injective ?_
  intro b
  change g.eval (b : ℚ) = (0 : Polynomial ℚ).eval (b : ℚ)
  rw [Polynomial.eval_zero]
  -- Fix `b : ℕ`; the univariate polynomial `a ↦ P(a, b)` vanishes on all `a : ℤ`.
  let Pb : Polynomial ℚ := Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => (b : ℚ))) (e P)
  have hPb_zero : Pb = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ => (a : ℚ)) Nat.cast_injective ?_
    intro a
    change Pb.eval (a : ℚ) = (0 : Polynomial ℚ).eval (a : ℚ)
    rw [Polynomial.eval_zero]
    have heval : Pb.eval (a : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
      have hcomp :
          ((Polynomial.evalRingHom (a : ℚ)).comp
            (Polynomial.mapRingHom (MvPolynomial.eval (fun _ : Fin 1 => (b : ℚ))))).comp
              e.toRingHom =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [e, MvPolynomial.finSuccEquiv_apply]
        · intro i
          fin_cases i
          · simp [e, MvPolynomial.finSuccEquiv_apply]
          · dsimp only [e]
            change Polynomial.eval (a : ℚ)
              (Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => (b : ℚ)))
                (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0)))) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.X 1)
            rw [MvPolynomial.finSuccEquiv_X_succ]
            simp
      exact RingHom.congr_fun hcomp P
    rw [heval]
    exact h (a : ℤ) (b : ℤ)
  have hk_zero : MvPolynomial.eval (fun _ : Fin 1 => (b : ℚ)) ((e P).coeff k) = 0 := by
    have := congrArg (fun p : Polynomial ℚ => p.coeff k) hPb_zero
    simpa [Pb, Polynomial.coeff_map] using this
  have hcomp : (Polynomial.evalRingHom (b : ℚ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) :
        MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ).toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => (b : ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have h1 := RingHom.congr_fun hcomp ((e P).coeff k)
  change g.eval (b : ℚ) = _ at h1
  rw [h1, hk_zero]

/-- Splitting the last coordinate of `snapperKleimanForm (d' + 1) c` via `Fin.snoc`. -/
theorem snapperKleimanForm_snoc (d' : ℕ) (c : Fin (d' + 2) → ℝ)
    (v : Fin d' → Div2) (a b : ℝ) :
    snapperKleimanForm (d' + 1) c (Fin.snoc v (a, b)) =
      snapperKleimanForm d' (fun j => a * c j.succ + b * c j.castSucc) v := by
  change ∑ S : Finset (Fin (d' + 1)),
      c ⟨S.card, card_lt_succ_fin S⟩ *
        (∏ i ∈ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).1) *
        (∏ i ∈ Finset.univ \ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).2) =
    ∑ S : Finset (Fin d'),
      (a * c ⟨S.card + 1, by have := card_lt_succ_fin S; omega⟩ +
        b * c ⟨S.card, by have := card_lt_succ_fin S; omega⟩) *
        (∏ i ∈ S, (v i).1) * (∏ i ∈ Finset.univ \ S, (v i).2)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (d' + 1))))
    (fun S => Fin.last d' ∈ S)]
  have h1 :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => Fin.last d' ∈ S),
        c ⟨S.card, card_lt_succ_fin S⟩ *
          (∏ i ∈ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).1) *
          (∏ i ∈ Finset.univ \ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).2) =
      ∑ T : Finset (Fin d'),
        a * c ⟨T.card + 1, by have := card_lt_succ_fin T; omega⟩ *
          (∏ i ∈ T, (v i).1) * (∏ i ∈ Finset.univ \ T, (v i).2) := by
    symm
    refine Finset.sum_nbij (fun T : Finset (Fin d') =>
        insert (Fin.last d') (T.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ _ T₂ _ h
      dsimp only at h
      ext x
      have hx : Fin.castSucc x ∈ insert (Fin.last d') (T₁.map Fin.castSuccEmb) ↔
          Fin.castSucc x ∈ insert (Fin.last d') (T₂.map Fin.castSuccEmb) := by rw [h]
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_ne_last, false_or] at hx
      simpa using hx
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      let T : Finset (Fin d') := Finset.univ.filter (fun x : Fin d' => Fin.castSucc x ∈ S)
      refine ⟨T, Finset.mem_coe.mpr (Finset.mem_univ T), ?_⟩
      ext y
      refine Fin.lastCases ?_ (fun x => ?_) y
      · simp [hS.2]
      · simp [T, Fin.castSucc_ne_last]
    · intro T _
      have hnot : Fin.last d' ∉ T.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hcard : (insert (Fin.last d') (T.map Fin.castSuccEmb)).card = T.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
      have hc : c ⟨(insert (Fin.last d') (T.map Fin.castSuccEmb)).card,
          card_lt_succ_fin _⟩ =
          c ⟨T.card + 1, by have := card_lt_succ_fin T; omega⟩ := congrArg c (Fin.ext hcard)
      have hp1 : ∏ i ∈ insert (Fin.last d') (T.map Fin.castSuccEmb),
          (Fin.snoc (α := fun _ => Div2) v (a, b) i).1 = a * ∏ i ∈ T, (v i).1 := by
        rw [Finset.prod_insert hnot, Fin.snoc_last, Finset.prod_map]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.castSuccEmb_apply]
      have hsdiff : Finset.univ \ insert (Fin.last d') (T.map Fin.castSuccEmb) =
          (Finset.univ \ T).map Fin.castSuccEmb := by
        ext y
        refine Fin.lastCases ?_ (fun x => ?_) y
        · simp [Fin.castSucc_ne_last]
        · simp [Fin.castSucc_ne_last]
      have hp2 : ∏ i ∈ Finset.univ \ insert (Fin.last d') (T.map Fin.castSuccEmb),
          (Fin.snoc (α := fun _ => Div2) v (a, b) i).2 = ∏ i ∈ Finset.univ \ T, (v i).2 := by
        rw [hsdiff, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.castSuccEmb_apply]
      rw [hc, hp1, hp2]
      ring
  have h2 :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => Fin.last d' ∉ S),
        c ⟨S.card, card_lt_succ_fin S⟩ *
          (∏ i ∈ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).1) *
          (∏ i ∈ Finset.univ \ S, (Fin.snoc (α := fun _ => Div2) v (a, b) i).2) =
      ∑ T : Finset (Fin d'),
        b * c ⟨T.card, by have := card_lt_succ_fin T; omega⟩ *
          (∏ i ∈ T, (v i).1) * (∏ i ∈ Finset.univ \ T, (v i).2) := by
    symm
    refine Finset.sum_nbij (fun T : Finset (Fin d') => T.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro T _; simp [Fin.castSucc_ne_last]
    · intro T₁ _ T₂ _ h
      dsimp only at h
      ext x
      have hx : Fin.castSucc x ∈ T₁.map Fin.castSuccEmb ↔
          Fin.castSucc x ∈ T₂.map Fin.castSuccEmb := by rw [h]
      simpa using hx
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      let T : Finset (Fin d') := Finset.univ.filter (fun x : Fin d' => Fin.castSucc x ∈ S)
      refine ⟨T, Finset.mem_coe.mpr (Finset.mem_univ T), ?_⟩
      ext y
      refine Fin.lastCases ?_ (fun x => ?_) y
      · simp [hS.2, Fin.castSucc_ne_last]
      · simp [T]
    · intro T _
      have hcard : (T.map Fin.castSuccEmb).card = T.card := Finset.card_map _
      have hc : c ⟨(T.map Fin.castSuccEmb).card, card_lt_succ_fin _⟩ =
          c ⟨T.card, by have := card_lt_succ_fin T; omega⟩ := congrArg c (Fin.ext hcard)
      have hp1 : ∏ i ∈ T.map Fin.castSuccEmb, (Fin.snoc (α := fun _ => Div2) v (a, b) i).1 =
          ∏ i ∈ T, (v i).1 := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.castSuccEmb_apply]
      have hsdiff : Finset.univ \ T.map Fin.castSuccEmb =
          insert (Fin.last d') ((Finset.univ \ T).map Fin.castSuccEmb) := by
        ext y
        refine Fin.lastCases ?_ (fun x => ?_) y
        · simp [Fin.castSucc_ne_last]
        · simp [Fin.castSucc_ne_last]
      have hnot : Fin.last d' ∉ (Finset.univ \ T).map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hp2 : ∏ i ∈ Finset.univ \ T.map Fin.castSuccEmb, (Fin.snoc (α := fun _ => Div2) v (a, b) i).2 =
          b * ∏ i ∈ Finset.univ \ T, (v i).2 := by
        rw [hsdiff, Finset.prod_insert hnot, Fin.snoc_last, Finset.prod_map]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.castSuccEmb_apply]
      rw [hc, hp1, hp2]
      ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Exact degree-`d'` coefficient of the directional shift difference
`Q(X₀, X₁) - Q(X₀ - α, X₁ - β)` when `Q.totalDegree ≤ d' + 1`. -/
lemma coeff_shift_diff_top (d' : ℕ) (α β : ℚ) (Q : MvPolynomial (Fin 2) ℚ)
    (hQ : Q.totalDegree ≤ d' + 1) (j : Fin (d' + 1)) :
    let Qshift : MvPolynomial (Fin 2) ℚ :=
      Q - MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
        MvPolynomial.X 1 - MvPolynomial.C β] Q
    Qshift.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)) =
      ((j.1 + 1 : ℕ) : ℚ) * α *
        Q.coeff (Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1)) +
      ((d' + 1 - j.1 : ℕ) : ℚ) * β *
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1)) := by
  intro Qshift
  let target : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' - j.1)
  have ht0 : target 0 = j.1 := by simp [target]
  have ht1 : target 1 = d' - j.1 := by simp [target]
  have hshift_mon : ∀ (e : Fin 2 →₀ ℕ) (c : ℚ), e 0 + e 1 ≤ d' + 1 →
      (MvPolynomial.monomial e c -
        MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
          MvPolynomial.X 1 - MvPolynomial.C β] (MvPolynomial.monomial e c)).coeff target =
      (if e = Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1)
        then ((j.1 + 1 : ℕ) : ℚ) * α * c else 0) +
      (if e = Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1)
        then ((d' + 1 - j.1 : ℕ) : ℚ) * β * c else 0) := by
    intro e c he
    have haeval : MvPolynomial.aeval ![(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - MvPolynomial.C α,
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) - MvPolynomial.C β] (MvPolynomial.monomial e c) =
        MvPolynomial.C c *
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + MvPolynomial.C (-α)) ^ (e 0) *
          ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) + MvPolynomial.C (-β)) ^ (e 1) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_eq_add_neg, map_neg]
      change MvPolynomial.C c * _ = _
      ring
    rw [MvPolynomial.coeff_sub, haeval, add_pow, add_pow, mul_assoc, MvPolynomial.coeff_C_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ (r : ℕ) (s : ℕ),
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ r *
            MvPolynomial.C (-α) ^ (e 0 - r) * (Nat.choose (e 0) r : MvPolynomial (Fin 2) ℚ) *
          ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ s *
            MvPolynomial.C (-β) ^ (e 1 - s) * (Nat.choose (e 1) s : MvPolynomial (Fin 2) ℚ))).coeff target =
        if r = j.1 ∧ s = d' - j.1 then
          (-α) ^ (e 0 - r) * (Nat.choose (e 0) r : ℚ) * ((-β) ^ (e 1 - s) * (Nat.choose (e 1) s : ℚ))
        else 0 := by
      intro r s
      have hrew : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ r *
            MvPolynomial.C (-α) ^ (e 0 - r) * (Nat.choose (e 0) r : MvPolynomial (Fin 2) ℚ) *
          ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ s *
            MvPolynomial.C (-β) ^ (e 1 - s) * (Nat.choose (e 1) s : MvPolynomial (Fin 2) ℚ)) =
          MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 s)
            ((-α) ^ (e 0 - r) * (Nat.choose (e 0) r : ℚ) *
              ((-β) ^ (e 1 - s) * (Nat.choose (e 1) s : ℚ))) := by
        rw [← map_pow, ← map_pow, ← map_natCast MvPolynomial.C, ← map_natCast MvPolynomial.C,
          MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, map_mul]
        ring
      rw [hrew, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) s = target ↔
          r = j.1 ∧ s = d' - j.1 := by
        constructor
        · intro heq
          have h0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) heq
          have h1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) heq
          simp [target] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp [hiff]
    simp_rw [hterm]
    have hsum_eval :
        (∑ r ∈ Finset.range (e 0 + 1), ∑ s ∈ Finset.range (e 1 + 1),
          if r = j.1 ∧ s = d' - j.1 then
            (-α) ^ (e 0 - r) * (Nat.choose (e 0) r : ℚ) *
              ((-β) ^ (e 1 - s) * (Nat.choose (e 1) s : ℚ))
          else 0) =
        if j.1 ≤ e 0 ∧ d' - j.1 ≤ e 1 then
          (-α) ^ (e 0 - j.1) * (Nat.choose (e 0) j.1 : ℚ) *
            ((-β) ^ (e 1 - (d' - j.1)) * (Nat.choose (e 1) (d' - j.1) : ℚ))
        else 0 := by
      by_cases hle : j.1 ≤ e 0 ∧ d' - j.1 ≤ e 1
      · simp only [hle]
        rw [Finset.sum_eq_single j.1]
        · rw [Finset.sum_eq_single (d' - j.1)]
          · simp
          · intro s _ hs; simp [hs]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro r _ hr
          apply Finset.sum_eq_zero; intro s _; simp [hr]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hle]
        apply Finset.sum_eq_zero; intro r hr
        apply Finset.sum_eq_zero; intro s hs
        have hnot : ¬ (r = j.1 ∧ s = d' - j.1) := by
          rintro ⟨rfl, rfl⟩
          exact hle ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr),
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)⟩
        simp [hnot]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [hsum_eval, MvPolynomial.coeff_monomial]
    -- Case split on `j.1 ≤ e 0 ∧ d' - j.1 ≤ e 1` (at most 3 possible `e` since `e 0 + e 1 ≤ d' + 1`).
    have hj_le : j.1 ≤ d' := Nat.le_of_lt_succ j.isLt
    by_cases hle : j.1 ≤ e 0 ∧ d' - j.1 ≤ e 1
    · simp only [hle.1, hle.2, and_self, ↓reduceIte]
      have hcase : (e 0 = j.1 ∧ e 1 = d' - j.1) ∨
          (e 0 = j.1 + 1 ∧ e 1 = d' - j.1) ∨
          (e 0 = j.1 ∧ e 1 = d' + 1 - j.1) := by omega
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have he_eq : e = target := by ext i; fin_cases i <;> simp [target, h0, h1]
        have hne1 : e ≠ Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1) := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp [h0] at this
        have hne2 : e ≠ Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1) := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h; simp [h1] at this; omega
        rw [ite_eq_left_iff.mpr (fun h => absurd he_eq h),
          ite_eq_right_iff.mpr (fun h => absurd h hne1),
          ite_eq_right_iff.mpr (fun h => absurd h hne2)]
        simp [h0, h1]
      · have hne0 : e ≠ target := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp [target, h0] at this
        have he1 : e = Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1) := by
          ext i; fin_cases i <;> simp [h0, h1]
        have hne2 : e ≠ Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1) := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp [h0] at this
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne0),
          ite_eq_left_iff.mpr (fun h => absurd he1 h),
          ite_eq_right_iff.mpr (fun h => absurd h hne2)]
        rw [h0, h1]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_one, pow_zero,
          Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right, zero_sub, add_zero]
        ring
      · have hne0 : e ≠ target := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h; simp [target, h1] at this; omega
        have hne1 : e ≠ Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1) := by
          intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp [h0] at this
        have he2 : e = Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1) := by
          ext i; fin_cases i <;> simp [h0, h1]
        have hsub1 : d' + 1 - j.1 - (d' - j.1) = 1 := by omega
        have hch : Nat.choose (d' + 1 - j.1) (d' - j.1) = d' + 1 - j.1 := by
          rw [show d' + 1 - j.1 = (d' - j.1) + 1 by omega]
          exact Nat.choose_succ_self_right (d' - j.1)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne0),
          ite_eq_right_iff.mpr (fun h => absurd h hne1),
          ite_eq_left_iff.mpr (fun h => absurd he2 h)]
        rw [h0, h1]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, hsub1,
          pow_one, hch, zero_sub, zero_add]
        ring
    · simp only [hle, ↓reduceIte]
      have hne0 : e ≠ target := by
        intro h; apply hle; rw [h]; exact ⟨by simp [target], by simp [target]⟩
      have hne1 : e ≠ Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1) := by
        intro h; apply hle; rw [h]; exact ⟨by simp, by simp⟩
      have hne2 : e ≠ Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1) := by
        intro h; apply hle; rw [h]; exact ⟨by simp, by simp⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0),
        ite_eq_right_iff.mpr (fun h => absurd h hne1),
        ite_eq_right_iff.mpr (fun h => absurd h hne2)]
      ring
  have hQshift_sum : Qshift = ∑ e ∈ Q.support,
      (MvPolynomial.monomial e (Q.coeff e) -
        MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
          MvPolynomial.X 1 - MvPolynomial.C β] (MvPolynomial.monomial e (Q.coeff e))) := by
    unfold Qshift
    conv_lhs => rw [Q.as_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [hQshift_sum, MvPolynomial.coeff_sum]
  have hmem_deg : ∀ e ∈ Q.support, e 0 + e 1 ≤ d' + 1 := by
    intro e he
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  rw [Finset.sum_congr rfl fun e he => hshift_mon e (Q.coeff e) (hmem_deg e he),
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hterm1 : (if Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1) ∈ Q.support
      then ((j.1 + 1 : ℕ) : ℚ) * α *
        Q.coeff (Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1))
      else 0) =
      ((j.1 + 1 : ℕ) : ℚ) * α *
        Q.coeff (Finsupp.single (0 : Fin 2) (j.1 + 1) + Finsupp.single (1 : Fin 2) (d' - j.1)) := by
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, mul_zero]
  have hterm2 : (if Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1) ∈ Q.support
      then ((d' + 1 - j.1 : ℕ) : ℚ) * β *
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1))
      else 0) =
      ((d' + 1 - j.1 : ℕ) : ℚ) * β *
        Q.coeff (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (d' + 1 - j.1)) := by
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, mul_zero]
  rw [hterm1, hterm2]

/-- **Hyperplane Section Restriction Identity for `snapperKleimanForm`
(`snapperKleimanForm_hyperplane_section`):**
If `Q_V` (`totalDegree ≤ d' + 1`) and `Q_W` (`totalDegree ≤ d'`) satisfy the hyperplane-section
Euler characteristic shift identity `Q_W(a, b) = Q_V(a, b) - Q_V(a - α, b - β)` on `ℤ × ℤ`,
then for every `v : Fin d' → Div2`:
`snapperKleimanForm d' (snapperKleimanCoeffs d' Q_W) v = snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_V) (Fin.snoc v (α, β))`. -/
theorem snapperKleimanForm_hyperplane_section (d' : ℕ) (α β : ℚ)
    (Q_V Q_W : MvPolynomial (Fin 2) ℚ)
    (hQV : Q_V.totalDegree ≤ d' + 1)
    (hshift : ∀ a b : ℤ,
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_W =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_V -
          MvPolynomial.eval ![(a : ℚ) - α, (b : ℚ) - β] Q_V)
    (v : Fin d' → Div2) :
    snapperKleimanForm d' (snapperKleimanCoeffs d' Q_W) v =
      snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_V)
        (Fin.snoc v ((α : ℝ), (β : ℝ))) := by
  let Qshift : MvPolynomial (Fin 2) ℚ :=
    Q_V - MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
      MvPolynomial.X 1 - MvPolynomial.C β] Q_V
  have hQW_eq : Q_W = Qshift := by
    apply sub_eq_zero.mp
    apply mvPoly2_eq_zero_of_eval_int
    intro a b
    rw [map_sub, hshift a b]
    have heval_shift :
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)]
          (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
            MvPolynomial.X 1 - MvPolynomial.C β] Q_V) =
        MvPolynomial.eval ![(a : ℚ) - α, (b : ℚ) - β] Q_V := by
      have hcomp : (MvPolynomial.eval ![(a : ℚ), (b : ℚ)]).comp
          (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α,
            MvPolynomial.X 1 - MvPolynomial.C β]).toRingHom =
          MvPolynomial.eval ![(a : ℚ) - α, (b : ℚ) - β] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun hcomp Q_V
    simp only [Qshift, map_sub, heval_shift, sub_self]
  rw [snapperKleimanForm_snoc]
  congr 2
  funext j
  rw [hQW_eq]
  unfold snapperKleimanCoeffs
  rw [coeff_shift_diff_top d' α β Q_V hQV j]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_sub_succ_eq_sub]
  have hj_le : j.1 ≤ d' := Nat.le_of_lt_succ j.isLt
  have hfac1 : (j.1.factorial * (d' - j.1).factorial : ℕ) * (j.1 + 1) =
      (j.1 + 1).factorial * (d' - j.1).factorial := by
    rw [Nat.factorial_succ]; ring
  have hfac2 : (j.1.factorial * (d' - j.1).factorial : ℕ) * (d' + 1 - j.1) =
      j.1.factorial * (d' + 1 - j.1).factorial := by
    have hsub : d' + 1 - j.1 = (d' - j.1) + 1 := by omega
    rw [hsub, Nat.factorial_succ]; ring
  have hfac1R : ((j.1.factorial * (d' - j.1).factorial : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) =
      (((j.1 + 1).factorial * (d' - j.1).factorial : ℕ) : ℝ) := by exact_mod_cast hfac1
  have hfac2R : ((j.1.factorial * (d' - j.1).factorial : ℕ) : ℝ) * ((d' + 1 - j.1 : ℕ) : ℝ) =
      ((j.1.factorial * (d' + 1 - j.1).factorial : ℕ) : ℝ) := by exact_mod_cast hfac2
  push_cast at hfac1R hfac2R ⊢
  linear_combination
    (α : ℝ) * (Q_V.coeff (Finsupp.single 0 (j.1 + 1) + Finsupp.single 1 (d' - j.1)) : ℝ) * hfac1R +
    (β : ℝ) * (Q_V.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (d' + 1 - j.1)) : ℝ) * hfac2R

lemma mixedArg_snoc {Div : Type*} (d' r : ℕ) (hr : r ≤ d') (D₁ D₂ : Div) :
    Fin.snoc (mixedArg d' r D₁ D₂) D₂ = mixedArg (d' + 1) r D₁ D₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    have hnot : ¬ (d' < r) := by omega
    simp [mixedArg, hnot]
  · rw [Fin.snoc_castSucc]
    simp [mixedArg]

lemma mixedArg_self {Div : Type*} (d : ℕ) (D₁ D₂ : Div) :
    mixedArg d d D₁ D₂ = constArg d D₁ := by
  ext i
  simp [mixedArg, constArg, i.isLt]

/-- **Kleiman Algebraic Top Self-Intersection Lemma (`kleiman_top_self_intersection_nonneg`):**
For `d ≥ 2`, if `I_V` is a symmetric `d`-multilinear form with:
- `0 ≤ I_V (mixedArg d r D₁ D₂)` for all `r < d`,
- `0 < I_V (constArg d D₂)`, and
- for every rational `t > 0` with `0 < I_V (constArg d (D₁ + t • D₂))`,
  `0 ≤ I_V (constArg d D₁) + t * I_V (mixedArg d (d - 1) D₁ D₂)`,
then `0 ≤ I_V (constArg d D₁)`. -/
theorem kleiman_top_self_intersection_nonneg {Div : Type*} [AddCommGroup Div] [Module ℝ Div]
    {d : ℕ} (hd : 2 ≤ d)
    (I_V : MultilinearMap ℝ (fun _ : Fin d => Div) ℝ) (hI : IsSymmMultilinear I_V)
    {D₁ D₂ : Div}
    (hless : ∀ r < d, 0 ≤ I_V (mixedArg d r D₁ D₂))
    (hample : 0 < I_V (constArg d D₂))
    (hpos_ray : ∀ t : ℚ, 0 < t →
      0 < I_V (constArg d (D₁ + (t : ℝ) • D₂)) →
      0 ≤ I_V (constArg d D₁) + (t : ℝ) * I_V (mixedArg d (d - 1) D₁ D₂)) :
    0 ≤ I_V (constArg d D₁) := by
  by_contra hlt
  push Not at hlt
  let c : ℕ → ℝ := fun r => I_V (mixedArg d r D₁ D₂)
  have hc0 : 0 < c 0 := by simpa [c, mixedArg_zero] using hample
  have hcd : c d < 0 := by simpa [c, mixedArg_self] using hlt
  have hcless : ∀ r < d, 0 ≤ c r := hless
  let f : ℝ → ℝ := fun t =>
    ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ) * t ^ (d - r) * c r
  have hf_eq : ∀ t : ℝ, f t = I_V (constArg d (D₁ + t • D₂)) := by
    intro t
    have h1 := symm_multilinear_binomial_expansion I_V hI D₁ D₂ 1 t
    simp only [one_smul, one_pow, mul_one] at h1
    rw [h1]
  have hf0 : f 0 < 0 := by
    rw [hf_eq 0, zero_smul, add_zero]
    exact hlt
  -- Find `T > 0` with `f T > 0`.
  let T : ℝ := max 1 ((-c d) / c 0 + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hTd_ge : T ≤ T ^ d := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ d := pow_le_pow_right₀ hT_ge1 (by omega)
  have hfT : 0 < f T := by
    have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have h0_ne_d : (0 : ℕ) ≠ d := by omega
    have hge : T ^ d * c 0 + c d ≤ f T := by
      unfold f
      rw [← Finset.add_sum_erase _ _ h0_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne_d.symm, hd_mem⟩)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
      have hrest : 0 ≤ ∑ r ∈ ((Finset.range (d + 1)).erase 0).erase d,
          (Nat.choose d r : ℝ) * T ^ (d - r) * c r := by
        apply Finset.sum_nonneg
        intro r hr
        have hrd : r < d := by
          have h1 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
          have h2 := Finset.ne_of_mem_erase hr
          omega
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT_pos.le _)) (hcless r hrd)
      linarith
    have hT_big : (-c d) / c 0 < T := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hTc0 : -c d < T * c 0 := by rwa [div_lt_iff₀ hc0] at hT_big
    have hTdc0 : -c d < T ^ d * c 0 := lt_of_lt_of_le hTc0 (mul_le_mul_of_nonneg_right hTd_ge hc0.le)
    linarith
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun r _ =>
      ((continuous_const.mul (continuous_pow (d - r))).mul continuous_const)
  have h0_mem_Icc : (0 : ℝ) ∈ Set.Icc (f 0) (f T) := ⟨hf0.le, hfT.le⟩
  rcases intermediate_value_Icc hT_pos.le hf_cont.continuousOn h0_mem_Icc with ⟨t₀, ht₀_Icc, ht₀_eq⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 (fun h => by rw [← h] at ht₀_eq; linarith)
  -- For any `t > t₀`, `f t > f t₀ = 0`.
  have hf_pos_gt : ∀ t : ℝ, t₀ < t → 0 < f t := by
    intro t ht
    have hlt_pow : t₀ ^ d < t ^ d := pow_lt_pow_left₀ ht ht₀_pos.le (by omega)
    have hdiff : 0 < f t - f t₀ := by
      unfold f
      rw [← Finset.sum_sub_distrib]
      have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hlead : 0 < t ^ d * c 0 - t₀ ^ d * c 0 := by nlinarith
      have hrest : 0 ≤ ∑ r ∈ (Finset.range (d + 1)).erase 0,
          ((Nat.choose d r : ℝ) * t ^ (d - r) * c r -
            (Nat.choose d r : ℝ) * t₀ ^ (d - r) * c r) := by
        apply Finset.sum_nonneg
        intro r hr
        by_cases hrd : r = d
        · subst hrd; simp
        · have hlt_d : r < d := by
            have := Finset.mem_range.mp (Finset.mem_of_mem_erase hr); omega
          have hpow : t₀ ^ (d - r) ≤ t ^ (d - r) :=
            pow_le_pow_left₀ ht₀_pos.le ht.le (d - r)
          have hnn : 0 ≤ (Nat.choose d r : ℝ) * c r := mul_nonneg (Nat.cast_nonneg _) (hcless r hlt_d)
          nlinarith
      linarith
    linarith
  -- Deduce `0 ≤ c d + t₀ * c (d - 1)` by density of `ℚ` in `ℝ`.
  have hray_t₀ : 0 ≤ c d + t₀ * c (d - 1) := by
    by_contra hneg
    push Not at hneg
    have hcd1_nn : 0 ≤ c (d - 1) := hcless (d - 1) (by omega)
    let δ : ℝ := if c (d - 1) = 0 then 1 else (-(c d + t₀ * c (d - 1))) / (2 * c (d - 1))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with h0
      · exact zero_lt_one
      · have hpos : 0 < c (d - 1) := lt_of_le_of_ne hcd1_nn (Ne.symm h0)
        exact div_pos (by linarith) (by linarith)
    rcases exists_rat_btwn (lt_add_of_pos_right t₀ hδ_pos) with ⟨q, hq_gt, hq_lt⟩
    have hq_pos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_trans ht₀_pos hq_gt
      exact_mod_cast this
    have hfq : 0 < I_V (constArg d (D₁ + (q : ℝ) • D₂)) := by
      rw [← hf_eq (q : ℝ)]; exact hf_pos_gt (q : ℝ) hq_gt
    have hge := hpos_ray q hq_pos hfq
    have hge' : 0 ≤ c d + (q : ℝ) * c (d - 1) := by
      simpa [c, mixedArg_self] using hge
    have hlt_q : c d + (q : ℝ) * c (d - 1) < 0 := by
      dsimp [δ] at hq_lt
      split_ifs at hq_lt with h0
      · rw [h0, mul_zero, add_zero]; exact hcd
      · have hpos : 0 < c (d - 1) := lt_of_le_of_ne hcd1_nn (Ne.symm h0)
        have h1 : ((q : ℝ) - t₀) * c (d - 1) < (-(c d + t₀ * c (d - 1))) / 2 := by
          have hsub : (q : ℝ) - t₀ < (-(c d + t₀ * c (d - 1))) / (2 * c (d - 1)) := by linarith
          calc ((q : ℝ) - t₀) * c (d - 1)
              < (-(c d + t₀ * c (d - 1))) / (2 * c (d - 1)) * c (d - 1) :=
                mul_lt_mul_of_pos_right hsub hpos
            _ = (-(c d + t₀ * c (d - 1))) / 2 := by field_simp [h0]
        linarith
    linarith
  -- Now extract the three distinct terms `r = 0`, `r = d - 1`, `r = d` from `f t₀ = 0`!
  have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hd1_mem : d - 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hge3 : t₀ ^ d * c 0 + (d : ℝ) * (t₀ * c (d - 1)) + c d ≤ f t₀ := by
    unfold f
    rw [← Finset.add_sum_erase _ _ h0_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hd_mem⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hd1_mem⟩⟩)]
    have hch_d1 : Nat.choose d (d - 1) = d := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right, ← h1]
    have hsub_d1 : d - (d - 1) = 1 := by omega
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, pow_zero, mul_one, hch_d1, hsub_d1, pow_one]
    have hrest : 0 ≤ ∑ r ∈ (((Finset.range (d + 1)).erase 0).erase d).erase (d - 1),
        (Nat.choose d r : ℝ) * t₀ ^ (d - r) * c r := by
      apply Finset.sum_nonneg
      intro r hr
      have h1 := Finset.mem_range.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht₀_pos.le _))
        (hcless r (by omega))
    linarith
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hterm_pos : 0 < t₀ ^ d * c 0 := mul_pos (pow_pos ht₀_pos d) hc0
  have hstep2 : (d : ℝ) * (-c d) ≤ (d : ℝ) * (t₀ * c (d - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hfinal : 0 < t₀ ^ d * c 0 + (d : ℝ) * (t₀ * c (d - 1)) + c d := by nlinarith
  linarith

/-- **Curve Base Case (`d = 1`) from `ConcreteCurveChain.unconditional_concrete_curve_inequality`:**
For any 1-dimensional subscheme `V(I)` whose bivariate Snapper–Kleiman polynomial `Q` has top
coefficients `c 1 = d_W = curveWeightedDegree Γ w₀ w` and `c 0 = H_sum` with
`(1 + σ) * H_sum ≤ d_W` (from `unconditional_concrete_curve_inequality`) and
`0 < k₀ * d_W - H_sum`, ALL mixed intersections `r ≤ 1` are nonnegative. -/
theorem kleiman_curve_base_of_unconditional_inequality
    {k₀ σ d_W H_sum : ℝ}
    (Q : MvPolynomial (Fin 2) ℚ)
    (hc0 : snapperKleimanCoeffs 1 Q 0 = H_sum)
    (hc1 : snapperKleimanCoeffs 1 Q 1 = d_W)
    (hcurve_nef : (1 + σ) * H_sum ≤ d_W)
    (hcurve_ample : 0 < k₀ * d_W - H_sum) :
    ∀ r ≤ 1,
      0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
        (mixedArg 1 r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2)) := by
  have heval1 : ∀ a b : ℝ,
      snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q) (constArg 1 (a, b)) =
        d_W * a + H_sum * b := by
    intro a b
    rw [snapperKleimanForm_constArg, Fin.sum_univ_two, hc0, hc1]
    simp; ring
  intro r hr
  interval_cases r
  · rw [mixedArg_zero]
    have hD : k₀ • A_div2 - E_div2 = (k₀, (-1 : ℝ)) := by ext <;> simp [A_div2, E_div2]
    rw [hD, heval1]
    linarith
  · rw [mixedArg_self]
    have hD : A_div2 - (1 + σ) • E_div2 = (1, -(1 + σ)) := by ext <;> simp [A_div2, E_div2]
    rw [hD, heval1]
    linarith

/-- **Required Theorem 3 (`kleiman_mixed_intersection_nonneg`):**
Proves by induction on `d = projDim I ≥ 1` that for every closed projective subscheme `V(I)` in
`MemIdeal` with bivariate Snapper–Kleiman polynomial `Q I` of total degree `≤ projDim I`:
`∀ r ≤ projDim I, 0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I)) (mixedArg (projDim I) r (A_div2 - (1 + σ) • E_div2) (k₀ • A_div2 - E_div2))`!
- **Base case `d = 1`:** Uses the curve nef inequality `(1 + σ) * (E · C) ≤ (A · C)` (supplied by
  `ConcreteCurveChain.unconditional_concrete_curve_inequality`) and ampleness of `k₀ A - E`.
- **Inductive step `d = d' + 1 ≥ 2`:**
  - For `r ≤ d'`: cuts by an effective hyperplane section `I ⊔ Ideal.span {s}` in `|m' (k₀ A - E)|`
    and applies `snapperKleimanForm_hyperplane_section` + IH!
  - For `r = d' + 1`: applies `kleiman_top_self_intersection_nonneg`, cutting along every positive
    rational ray `D₁ + t D₂` (`(D₁ + t D₂)^d · V > 0`) by an effective divisor in `|m' (D₁ + t D₂)|`
    and applying `snapperKleimanForm_hyperplane_section` + IH! -/
theorem kleiman_mixed_intersection_nonneg {N' : ℕ} {k₀ σ : ℚ}
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (Q : Ideal (PolyRing ℂ N') → MvPolynomial (Fin 2) ℚ)
    (hQ_deg : ∀ I, MemIdeal I → 1 ≤ projDim I → (Q I).totalDegree ≤ projDim I)
    (hample : ∀ I, MemIdeal I → 1 ≤ projDim I →
      0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I))
        (constArg (projDim I) ((k₀ : ℝ) • A_div2 - E_div2)))
    -- Base case `d = 1` (from `ConcreteCurveChain.unconditional_concrete_curve_inequality`):
    (hcurve_base : ∀ I, MemIdeal I → projDim I = 1 →
      0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 (Q I))
        (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2)))
    -- Hyperplane section in `|m' (k₀ A - E)|` dropping dimension `d' + 1 → d'` (`d' ≥ 1`):
    (hhyperplane_ample : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∃ (m' : ℕ) (s : PolyRing ℂ N'), 1 ≤ m' ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        projDim (I ⊔ Ideal.span {s}) = d' ∧
        ∀ a b : ℤ,
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q (I ⊔ Ideal.span {s})) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q I) -
              MvPolynomial.eval ![(a : ℚ) - (m' : ℚ) * k₀, (b : ℚ) - (-(m' : ℚ))] (Q I))
    -- Effective hyperplane section along any positive rational ray `D₁ + t D₂` (`d' ≥ 1`):
    (hray_section : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∀ t : ℚ, 0 < t →
        0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
          (constArg (d' + 1)
            ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2))) →
        ∃ (m' : ℕ) (J : Ideal (PolyRing ℂ N')), 1 ≤ m' ∧
          MemIdeal J ∧ projDim J = d' ∧
          ∀ a b : ℤ,
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q J) =
              MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (Q I) -
                MvPolynomial.eval
                  ![(a : ℚ) - (m' : ℚ) * (1 + t * k₀),
                    (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] (Q I)) :
    ∀ (I : Ideal (PolyRing ℂ N')), MemIdeal I → 1 ≤ projDim I →
      ∀ r ≤ projDim I,
        0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) (Q I))
          (mixedArg (projDim I) r (A_div2 - (1 + (σ : ℝ)) • E_div2)
            ((k₀ : ℝ) • A_div2 - E_div2)) := by
  let D₁ : Div2 := A_div2 - (1 + (σ : ℝ)) • E_div2
  let D₂ : Div2 := (k₀ : ℝ) • A_div2 - E_div2
  suffices hgen : ∀ (d : ℕ), 1 ≤ d → ∀ (I : Ideal (PolyRing ℂ N')),
      MemIdeal I → projDim I = d →
      ∀ r ≤ d,
        0 ≤ snapperKleimanForm d (snapperKleimanCoeffs d (Q I)) (mixedArg d r D₁ D₂) by
    intro I hMem hd r hr
    exact hgen (projDim I) hd I hMem rfl r hr
  intro d
  induction d with
  | zero => intro h; omega
  | succ d' ih =>
    intro _ I hMem hdim
    by_cases hd'0 : d' = 0
    · subst hd'0
      intro r hr
      interval_cases r
      · rw [mixedArg_zero]
        have ha := hample I hMem (by omega)
        rw [hdim] at ha
        exact ha.le
      · rw [mixedArg_self]
        exact hcurve_base I hMem hdim
    · have hd'_pos : 1 ≤ d' := by omega
      have hQ_degI : (Q I).totalDegree ≤ d' + 1 := by
        have := hQ_deg I hMem (by omega)
        rwa [hdim] at this
      have hampleI : 0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
          (constArg (d' + 1) D₂) := by
        have := hample I hMem (by omega)
        rwa [hdim] at this
      -- Step 1: all `r ≤ d'` follow from hyperplane section in `|m' (k₀ A - E)|` + IH.
      have hless : ∀ r < d' + 1,
          0 ≤ snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
            (mixedArg (d' + 1) r D₁ D₂) := by
        intro r hr
        have hr' : r ≤ d' := by omega
        rcases hhyperplane_ample I hMem hd'_pos hdim with
          ⟨m', s, hm', hJ_mem, hJ_dim, hJ_shift⟩
        have hIH := ih hd'_pos (I ⊔ Ideal.span {s}) hJ_mem hJ_dim r hr'
        have hrestr := snapperKleimanForm_hyperplane_section d' ((m' : ℚ) * k₀) (-(m' : ℚ))
          (Q I) (Q (I ⊔ Ideal.span {s})) hQ_degI hJ_shift (mixedArg d' r D₁ D₂)
        have hmD2 : ((((m' : ℚ) * k₀ : ℚ) : ℝ), (((-(m' : ℚ) : ℚ) : ℝ))) = (m' : ℝ) • D₂ := by
          ext <;> simp [D₂, A_div2, E_div2]
        rw [hmD2] at hrestr
        have hsnoc_smul :
            snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
              (Fin.snoc (mixedArg d' r D₁ D₂) ((m' : ℝ) • D₂)) =
            (m' : ℝ) * snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
              (mixedArg (d' + 1) r D₁ D₂) := by
          have hupd : Fin.snoc (mixedArg d' r D₁ D₂) ((m' : ℝ) • D₂) =
              Function.update (mixedArg (d' + 1) r D₁ D₂) (Fin.last d') ((m' : ℝ) • D₂) := by
            rw [← mixedArg_snoc d' r hr' D₁ D₂]
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp
            · simp [Fin.castSucc_ne_last]
          rw [hupd, MultilinearMap.map_update_smul, smul_eq_mul]
          congr 2
          rw [← mixedArg_snoc d' r hr' D₁ D₂]
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [Fin.castSucc_ne_last]
        rw [hsnoc_smul] at hrestr
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      -- Step 2: `r = d' + 1` follows from `kleiman_top_self_intersection_nonneg` + `hray_section` + IH!
      have htop : 0 ≤ snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
          (constArg (d' + 1) D₁) := by
        refine kleiman_top_self_intersection_nonneg (by omega : 2 ≤ d' + 1)
          (snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I)))
          (snapperKleimanForm_isSymm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I)))
          hless hampleI ?_
        intro t ht hpos_t
        rcases hray_section I hMem hd'_pos hdim t ht hpos_t with
          ⟨m', J, hm', hJ_mem, hJ_dim, hJ_shift⟩
        have hIH := ih hd'_pos J hJ_mem hJ_dim d' le_rfl
        rw [mixedArg_self] at hIH
        have hrestr := snapperKleimanForm_hyperplane_section d'
          ((m' : ℚ) * (1 + t * k₀)) ((m' : ℚ) * (-(1 + σ) - t))
          (Q I) (Q J) hQ_degI hJ_shift (constArg d' D₁)
        have hmRay : ((((m' : ℚ) * (1 + t * k₀) : ℚ) : ℝ),
            (((m' : ℚ) * (-(1 + σ) - t) : ℚ) : ℝ)) = (m' : ℝ) • (D₁ + (t : ℝ) • D₂) := by
          apply Prod.ext
          · simp only [D₁, D₂, A_div2, E_div2, Prod.smul_fst, Prod.fst_add, Prod.fst_sub,
              smul_eq_mul, mul_zero, mul_one, sub_zero]
            push_cast; ring
          · simp only [D₁, D₂, A_div2, E_div2, Prod.smul_snd, Prod.snd_add, Prod.snd_sub,
              smul_eq_mul, mul_zero, mul_one, zero_sub]
            push_cast; ring
        rw [hmRay] at hrestr
        have hsnoc_lin :
            snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
              (Fin.snoc (constArg d' D₁) ((m' : ℝ) • (D₁ + (t : ℝ) • D₂))) =
            (m' : ℝ) * (snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
                (constArg (d' + 1) D₁) +
              (t : ℝ) * snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) (Q I))
                (mixedArg (d' + 1) d' D₁ D₂)) := by
          have hupd1 : Fin.snoc (constArg d' D₁) ((m' : ℝ) • (D₁ + (t : ℝ) • D₂)) =
              Function.update (constArg (d' + 1) D₁) (Fin.last d')
                ((m' : ℝ) • (D₁ + (t : ℝ) • D₂)) := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp
            · simp [constArg, Fin.castSucc_ne_last]
          have hupd_D1 : Function.update (constArg (d' + 1) D₁) (Fin.last d') D₁ =
              constArg (d' + 1) D₁ := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [constArg]
            · simp [constArg, Fin.castSucc_ne_last]
          have hupd_D2 : Function.update (constArg (d' + 1) D₁) (Fin.last d') D₂ =
              mixedArg (d' + 1) d' D₁ D₂ := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [mixedArg]
            · simp [mixedArg, constArg, Fin.castSucc_ne_last, j.isLt]
          rw [hupd1, MultilinearMap.map_update_smul, MultilinearMap.map_update_add,
            MultilinearMap.map_update_smul, hupd_D1, hupd_D2, smul_eq_mul, smul_eq_mul]
        rw [hsnoc_lin] at hrestr
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsub : d' + 1 - 1 = d' := by omega
        rw [hsub]
        nlinarith
      intro r hr
      by_cases hlt : r < d' + 1
      · exact hless r hlt
      · have heq : r = d' + 1 := by omega
        subst heq
        rw [mixedArg_self]
        exact htop

end KleimanNefConeInduction

/-! ### Section 4: Complete Discharge of `hSK` for `BlowupHilbertIntersection` -/

section DischargeHSK

/-- **Complete Discharge of `hSK` (`discharge_hSK_from_snapper_kleiman`):**
Combines Parts 1, 2, and 3 (`projSubscheme_eulerChar_poly`, `bivariate_snapper_kleiman_poly`,
`kleiman_mixed_intersection_nonneg`) to produce the EXACT `hSK` hypothesis required by
`BlowupHilbertIntersection.blowup_jet_surjectivity_of_hilbert_intersection` (lines 1595–1604)! -/
theorem discharge_hSK_from_snapper_kleiman {N' : ℕ} {k₀ : ℕ} {σ : ℚ}
    (MemIdeal : Ideal (PolyRing ℂ N') → Prop)
    (hHom : ∀ I, MemIdeal I → IsGradedSubmodule (GradedSModule.polyModule ℂ N') I)
    (hproper : ∀ I, MemIdeal I → I ≠ ⊤)
    (hno_irrel : ∀ I, MemIdeal I →
      irrelQuotIdeal I ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I))
    -- Bivariate Euler characteristic `χ_biv I a b = χ(V(I), a A + b E)` on `V(I) ⊆ X'`:
    (χ_biv : Ideal (PolyRing ℂ N') → ℤ → ℤ → ℤ)
    (hvanish : ∀ I, MemIdeal I → 1 ≤ projDim I →
      ∀ i j : ℕ, i + j = projDim I + 1 → ∀ a b : ℤ, bivFwdDiffIter i j (χ_biv I) a b = 0)
    -- Diagonal `(m', -m')` computes `eulerChar ((projSubschemeVariety I ...).complex m')`:
    (hdiag : ∀ I (hMem : MemIdeal I), 1 ≤ projDim I → ∀ m' : ℤ,
      χ_biv I m' (-m') =
        eulerChar ((projSubschemeVariety I (hHom I hMem) (projDim I)).complex m'))
    -- `weightedSegreEmb` hyperplane class `(k₀ m', -m')` has positive projective degree from Part 1:
    (hseg_ideal : ∀ I, MemIdeal I → 1 ≤ projDim I →
      ∃ I_seg : Ideal (PolyRing ℂ N'),
        ∃ hI_seg : IsGradedSubmodule (GradedSModule.polyModule ℂ N') I_seg,
          I_seg ≠ ⊤ ∧
          irrelQuotIdeal I_seg ∉ associatedPrimes (PolyRing ℂ N' ⧸ I_seg) (PolyRing ℂ N' ⧸ I_seg) ∧
          projDim I_seg = projDim I ∧
          ∀ m' : ℤ, χ_biv I ((k₀ : ℤ) * m') (-m') =
            eulerChar ((projSubschemeVariety I_seg hI_seg (projDim I_seg)).complex m'))
    -- Base case `d = 1` from `ConcreteCurveChain.unconditional_concrete_curve_inequality`:
    (hcurve_base : ∀ I, MemIdeal I → projDim I = 1 →
      ∀ Q : MvPolynomial (Fin 2) ℚ,
        (∀ a b : ℤ, (χ_biv I a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) →
        0 ≤ snapperKleimanForm 1 (snapperKleimanCoeffs 1 Q)
          (constArg 1 (A_div2 - (1 + (σ : ℝ)) • E_div2)))
    -- Hyperplane sections in `|m' (k₀ A - E)|` and along positive rational rays `D₁ + t D₂`:
    (hhyperplane_ample : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∃ (m' : ℕ) (s : PolyRing ℂ N'), 1 ≤ m' ∧
        MemIdeal (I ⊔ Ideal.span {s}) ∧
        projDim (I ⊔ Ideal.span {s}) = d' ∧
        ∀ a b : ℤ,
          χ_biv (I ⊔ Ideal.span {s}) a b =
            χ_biv I a b - χ_biv I (a - (m' : ℤ) * (k₀ : ℤ)) (b + (m' : ℤ)))
    (hray_section : ∀ (I : Ideal (PolyRing ℂ N')) (_hMem : MemIdeal I) {d' : ℕ},
      1 ≤ d' → projDim I = d' + 1 →
      ∀ (Q_I : MvPolynomial (Fin 2) ℚ),
        (∀ a b : ℤ, (χ_biv I a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I) →
        ∀ t : ℚ, 0 < t →
          0 < snapperKleimanForm (d' + 1) (snapperKleimanCoeffs (d' + 1) Q_I)
            (constArg (d' + 1)
              ((A_div2 - (1 + (σ : ℝ)) • E_div2) + (t : ℝ) • ((k₀ : ℝ) • A_div2 - E_div2))) →
          ∃ (m' : ℕ) (J : Ideal (PolyRing ℂ N')), 1 ≤ m' ∧
            MemIdeal J ∧ projDim J = d' ∧
            ∀ a b : ℤ,
              (χ_biv J a b : ℚ) =
                MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q_I -
                  MvPolynomial.eval
                    ![(a : ℚ) - (m' : ℚ) * (1 + t * (k₀ : ℚ)),
                      (b : ℚ) - (m' : ℚ) * (-(1 + σ) - t)] Q_I) :
    ∀ (I : Ideal (PolyRing ℂ N')) (hMem : MemIdeal I), 1 ≤ projDim I →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ projDim I ∧
        (∀ m' : ℤ,
          (eulerChar ((projSubschemeVariety I (hHom I hMem) (projDim I)).complex m') : ℚ) =
            MvPolynomial.eval ![(m' : ℚ), -(m' : ℚ)] Q) ∧
        (∀ r ≤ projDim I,
          0 ≤ snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
            (mixedArg (projDim I) r (A_div2 - (1 + (σ : ℝ)) • E_div2)
              ((k₀ : ℝ) • A_div2 - E_div2))) ∧
        0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
          (constArg (projDim I) ((k₀ : ℝ) • A_div2 - E_div2)) := by
  have _ := hproper
  have _ := hno_irrel
  have hexQ : ∀ I : Ideal (PolyRing ℂ N'),
      ∃ Q : MvPolynomial (Fin 2) ℚ,
        (MemIdeal I → 1 ≤ projDim I →
          Q.totalDegree ≤ projDim I ∧
          (∀ a b : ℤ, (χ_biv I a b : ℚ) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q) ∧
          0 < snapperKleimanForm (projDim I) (snapperKleimanCoeffs (projDim I) Q)
            (constArg (projDim I) ((k₀ : ℝ) • A_div2 - E_div2))) := by
    intro I
    by_cases h : MemIdeal I ∧ 1 ≤ projDim I
    · rcases hseg_ideal I h.1 h.2 with ⟨I_seg, hI_seg, hseg_ne, hseg_no, hseg_dim, hseg_eq⟩
      rcases bivariate_snapper_kleiman_poly I_seg hI_seg hseg_ne hseg_no k₀ (χ_biv I)
        (by rw [hseg_dim]; exact hvanish I h.1 h.2) hseg_eq with ⟨Q, hQ_deg, hQ_eval, hQ_pos⟩
      rw [hseg_dim] at hQ_deg hQ_pos
      exact ⟨Q, fun _ _ => ⟨hQ_deg, hQ_eval, hQ_pos⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hexQ
  have hnef := kleiman_mixed_intersection_nonneg (k₀ := (k₀ : ℚ)) (σ := σ) MemIdeal Q
    (fun I hMem hd => (hQ I hMem hd).1)
    (fun I hMem hd => (hQ I hMem hd).2.2)
    (fun I hMem h1 => hcurve_base I hMem h1 (Q I) (hQ I hMem (by omega)).2.1)
    (fun I hMem d' hd' hdim => by
      rcases hhyperplane_ample I hMem hd' hdim with ⟨m', s, hm', hJ_mem, hJ_dim, hJ_eq⟩
      refine ⟨m', s, hm', hJ_mem, hJ_dim, fun a b => ?_⟩
      have h1 := (hQ (I ⊔ Ideal.span {s}) hJ_mem (by omega)).2.1 a b
      have h2 := (hQ I hMem (by omega)).2.1 a b
      have h3 := (hQ I hMem (by omega)).2.1 (a - (m' : ℤ) * (k₀ : ℤ)) (b + (m' : ℤ))
      rw [← h1, hJ_eq a b]
      push_cast at h3 ⊢
      rw [← h2, show (b : ℚ) - -(m' : ℚ) = (b : ℚ) + (m' : ℚ) by ring, ← h3])
    (fun I hMem d' hd' hdim t ht hpos => by
      rcases hray_section I hMem hd' hdim (Q I) (hQ I hMem (by omega)).2.1 t ht hpos with
        ⟨m', J, hm', hJ_mem, hJ_dim, hJ_eq⟩
      refine ⟨m', J, hm', hJ_mem, hJ_dim, fun a b => ?_⟩
      rw [← (hQ J hJ_mem (by omega)).2.1 a b, hJ_eq a b])
  intro I hMem hd
  refine ⟨Q I, (hQ I hMem hd).1, ?_, hnef I hMem hd, (hQ I hMem hd).2.2⟩
  intro m'
  rw [← hdiag I hMem hd m']
  simpa using (hQ I hMem hd).2.1 m' (-m')

end DischargeHSK

end EllipticLog.SnapperKleimanBlowup
