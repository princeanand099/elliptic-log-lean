import EllipticLog.ReesBlowup
import EllipticLog.BlowupIntersectionSystem
import EllipticLog.BlowupHilbertIntersection
import EllipticLog.LerayEdgeInjection
import EllipticLog.ConcreteBlowupAmpleness
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Ratliff–Rush Eventual Stabilization, Equal-Degree Homogeneous Generators, and Blow-up Ideal Primality

This module proves three concrete commutative-algebra theorems needed to instantiate
`LerayEdgeInjection.blowup_jet_surjectivity_no_hJpow`:

1. **Ratliff–Rush Eventual Stabilization (`exists_ratliff_rush_threshold`):**
   For any nonzero ideal `J = Ideal.span (Set.range gens)` in `PolyRing ℂ N` (proved more
   generally for any finitely generated nonzero ideal in a commutative Noetherian integral domain),
   there exists `n_rr : ℕ` such that for all `n ≥ n_rr`, `J ^ n` is Ratliff–Rush closed with
   respect to `gens`:
   ```lean
   ∀ (a : ℕ) (f : PolyRing ℂ N),
     (∀ j : Fin (M_gen + 1), f * gens j ^ a ∈ J ^ (a + n)) → f ∈ J ^ n
   ```
   The proof follows Ratliff–Rush (1978, Theorem 2.1) purely via Noetherianity of the Rees algebra
   `ReesAlgebra A J` (`ReesBlowup.reesAlgebra_isNoetherianRing`) and the Artin–Rees lemma
   (`ReesBlowup.artin_rees_ideal_inf`).

2. **Equal-Degree Homogeneous Generators (`exists_equal_deg_homog_gens`):**
   For any nonzero homogeneous ideal `J : Ideal (PolyRing ℂ N)`, there exist `k₀ ≥ 1`, `M_gen : ℕ`,
   and `gens : Fin (M_gen + 1) → PolyRing ℂ N` such that every `gens j` is nonzero and homogeneous
   of degree `k₀`, and `Ideal.span (Set.range gens) = idealTrunc J k₀`, where `idealTrunc J k₀ ≤ J`
   is the homogeneous degree-`≥ k₀` truncation of `J` (having the same saturation on `ℙ^N`).

3. **Blow-up Ideal Properness & No Irrelevant Associated Prime (`blowupProjIdeal_proper_no_irrel`):**
   For `gens : Fin (M_gen + 1) → PolyRing ℂ N` with at least one nonzero generator and any `k_seg : ℕ`,
   `BlowupIntersectionSystem.blowupProjIdeal gens k_seg` is a prime ideal (kernel of
   `blowupProjEvalHom` into the integral domain `Polynomial (PolyRing ℂ N)`), hence `≠ ⊤`, and
   admits a coordinate `MvPolynomial.X v ∉ blowupProjIdeal gens k_seg`, so
   `irrelQuotIdeal (blowupProjIdeal gens k_seg) ∉ associatedPrimes ...`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
open EllipticLog.CechSerre
open EllipticLog.CechSurjectivityBridge
open EllipticLog.ReesBlowup
open EllipticLog.GradedBlowupCohomology
open EllipticLog.BlowupIntersectionSystem
open EllipticLog.BlowupHilbertIntersection
open EllipticLog.LerayEdgeInjection

namespace EllipticLog.RatliffRushAndBlowupIdeal

/-! ### Section 1: Ratliff–Rush Eventual Stabilization (`exists_ratliff_rush_threshold`) -/

section RatliffRush

/-- Pigeonhole step: if `J = Ideal.span (Set.range gens)` and `f * gens j ^ a ∈ J ^ (a + n)` for
every `j : Fin (M_gen + 1)`, then `f * m ∈ J ^ ((M_gen + 1) * a + n)` for every
`m ∈ J ^ ((M_gen + 1) * a)`. -/
lemma mul_mem_pow_of_forall_mul_gen_pow_mem {A : Type*} [CommRing A] {M_gen : ℕ}
    (gens : Fin (M_gen + 1) → A) {J : Ideal A} (hspan : Ideal.span (Set.range gens) = J)
    {n a : ℕ} {f : A}
    (hf : ∀ j : Fin (M_gen + 1), f * gens j ^ a ∈ J ^ (a + n)) :
    ∀ m ∈ J ^ ((M_gen + 1) * a), f * m ∈ J ^ ((M_gen + 1) * a + n) := by
  have hprod_span : ∀ k : ℕ,
      J ^ k = Ideal.span { m : A | ∃ σ : Fin k → Fin (M_gen + 1), m = ∏ r : Fin k, gens (σ r) } := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      symm
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      apply le_antisymm
      · rw [pow_succ, ih, ← hspan]
        rw [Ideal.span_mul_span]
        rw [Ideal.span_le]
        rintro _ ⟨x, ⟨σ, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
        apply Ideal.subset_span
        refine ⟨Fin.snoc σ j, ?_⟩
        rw [Fin.prod_univ_castSucc]
        simp
      · rw [Ideal.span_le]
        rintro _ ⟨σ, rfl⟩
        have hfin : ∀ s : Finset (Fin (k + 1)),
            (∏ r ∈ s, gens (σ r)) ∈ J ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top]
            trivial
          | @insert r s hr ihs =>
            rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ']
            have hmem : gens (σ r) ∈ J := by
              rw [← hspan]
              exact Ideal.subset_span ⟨σ r, rfl⟩
            exact Ideal.mul_mem_mul hmem ihs
        simpa using hfin Finset.univ
  intro m hm
  rw [hprod_span ((M_gen + 1) * a)] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨σ, rfl⟩
    let k := (M_gen + 1) * a
    have hsum : ∑ j : Fin (M_gen + 1), (Finset.univ.filter (fun r : Fin k => σ r = j)).card = k := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (M_gen + 1)))) (fun _ _ => Finset.mem_univ _)
      simpa [k] using hcard.symm
    have hex_j : ∃ j : Fin (M_gen + 1), a ≤ (Finset.univ.filter (fun r : Fin k => σ r = j)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j : Fin (M_gen + 1), (Finset.univ.filter (fun r : Fin k => σ r = j)).card <
          ∑ _j : Fin (M_gen + 1), a := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        exact hall j
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt
      omega
    rcases hex_j with ⟨j, hj⟩
    rcases Finset.exists_subset_card_eq hj with ⟨S, hS_sub, hS_card⟩
    have hsplit : (∏ r : Fin k, gens (σ r)) =
        gens j ^ a * (∏ r ∈ Finset.univ \ S, gens (σ r)) := by
      have h1 : (∏ r : Fin k, gens (σ r)) =
          (∏ r ∈ S, gens (σ r)) * (∏ r ∈ Finset.univ \ S, gens (σ r)) :=
        (Finset.prod_mul_prod_compl S (fun r => gens (σ r))).symm
      rw [h1]
      congr 1
      have hconst : ∀ r ∈ S, gens (σ r) = gens j := fun r hr => by
        rw [(Finset.mem_filter.mp (hS_sub hr)).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hS_card]
    have hrem : (∏ r ∈ Finset.univ \ S, gens (σ r)) ∈ J ^ (k - a) := by
      have hcard_rem : (Finset.univ \ S).card = k - a := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hS_card]
      rw [← hcard_rem]
      have hfin : ∀ t : Finset (Fin k), (∏ r ∈ t, gens (σ r)) ∈ J ^ t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top]
          trivial
        | @insert r t hr iht =>
          rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ']
          have hmem : gens (σ r) ∈ J := by
            rw [← hspan]
            exact Ideal.subset_span ⟨σ r, rfl⟩
          exact Ideal.mul_mem_mul hmem iht
      exact hfin (Finset.univ \ S)
    rw [hsplit, ← mul_assoc]
    have hprod_mem : (f * gens j ^ a) * (∏ r ∈ Finset.univ \ S, gens (σ r)) ∈
        J ^ (a + n) * J ^ (k - a) :=
      Ideal.mul_mem_mul (hf j) hrem
    have hexp : a + n + (k - a) = k + n := by
      have hle : a ≤ k := Nat.le_mul_of_pos_left a (Nat.succ_pos M_gen)
      omega
    rwa [← pow_add, hexp] at hprod_mem
  | zero =>
    rw [mul_zero]
    exact Ideal.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [mul_add]
    exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ c ihx

/-- Helper constructor for homogeneous monomials `C m * X ^ k` in `ReesAlgebra A J`. -/
private def reesMon {A : Type*} [CommRing A] {J : Ideal A} (k : ℕ) (m : A) (hm : m ∈ J ^ k) :
    ReesAlgebra A J :=
  ⟨Polynomial.C m * Polynomial.X ^ k, C_mul_X_pow_mem_reesAlgebra hm⟩

/-- Characterization of the extended ideal `J · ReesAlgebra A J` by polynomial coefficients:
`p ∈ Ideal.map (algebraMap A (ReesAlgebra A J)) J ↔ ∀ m, (p : Polynomial A).coeff m ∈ J ^ (m + 1)`. -/
private lemma mem_map_ideal_reesAlgebra_iff {A : Type*} [CommRing A] (J : Ideal A)
    (p : ReesAlgebra A J) :
    p ∈ Ideal.map (algebraMap A (ReesAlgebra A J)) J ↔
      ∀ m : ℕ, (p : Polynomial A).coeff m ∈ J ^ (m + 1) := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩
      intro m
      change (Polynomial.C a).coeff m ∈ J ^ (m + 1)
      rw [Polynomial.coeff_C]
      split_ifs with hm
      · subst hm; simpa using ha
      · exact Ideal.zero_mem _
    | zero =>
      intro m
      simp
    | add x y _ _ ihx ihy =>
      intro m
      change ((x : Polynomial A) + (y : Polynomial A)).coeff m ∈ J ^ (m + 1)
      rw [Polynomial.coeff_add]
      exact Ideal.add_mem _ (ihx m) (ihy m)
    | smul r x _ ihx =>
      intro m
      change ((r : Polynomial A) * (x : Polynomial A)).coeff m ∈ J ^ (m + 1)
      rw [Polynomial.coeff_mul]
      apply Ideal.sum_mem
      intro ij hij
      have hadd : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hr : (r : Polynomial A).coeff ij.1 ∈ J ^ ij.1 := r.2 ij.1
      have hx : (x : Polynomial A).coeff ij.2 ∈ J ^ (ij.2 + 1) := ihx ij.2
      have hmul : (r : Polynomial A).coeff ij.1 * (x : Polynomial A).coeff ij.2 ∈
          J ^ ij.1 * J ^ (ij.2 + 1) :=
        Ideal.mul_mem_mul hr hx
      rw [← pow_add, show ij.1 + (ij.2 + 1) = m + 1 by omega] at hmul
      exact hmul
  · intro hp
    have hsum : (p : Polynomial A) =
        ∑ m ∈ Finset.range ((p : Polynomial A).natDegree + 1),
          Polynomial.C ((p : Polynomial A).coeff m) * Polynomial.X ^ m := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using (p : Polynomial A).as_sum_range
    have hp_eq : p =
        ∑ m ∈ Finset.range ((p : Polynomial A).natDegree + 1),
          reesMon m ((p : Polynomial A).coeff m) (p.2 m) := by
      apply Subtype.ext
      simpa [reesMon] using hsum
    rw [hp_eq]
    apply Ideal.sum_mem
    intro m _
    have hm : (p : Polynomial A).coeff m ∈ J * J ^ m := by
      have h1 := hp m
      rwa [pow_succ'] at h1
    have hmem_mon : ∀ b : A, (hb : b ∈ J * J ^ m) →
        reesMon m b (Ideal.mul_le_right hb) ∈
          Ideal.map (algebraMap A (ReesAlgebra A J)) J := by
      intro b hb
      induction hb using Submodule.mul_induction_on' with
      | mem_mul_mem a ha c hc =>
        have hfactor :
            reesMon m (a * c) (Ideal.mul_le_right (Ideal.mul_mem_mul ha hc)) =
            algebraMap A (ReesAlgebra A J) a * reesMon m c hc := by
          apply Subtype.ext
          change Polynomial.C (a * c) * Polynomial.X ^ m =
            Polynomial.C a * (Polynomial.C c * Polynomial.X ^ m)
          rw [map_mul, mul_assoc]
        rw [hfactor]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap A (ReesAlgebra A J)) ha)
      | add x hx y hy ihx ihy =>
        have hadd :
            reesMon m (x + y) (Ideal.mul_le_right (Ideal.add_mem _ hx hy)) =
            reesMon m x (Ideal.mul_le_right hx) + reesMon m y (Ideal.mul_le_right hy) := by
          apply Subtype.ext
          change Polynomial.C (x + y) * Polynomial.X ^ m =
            Polynomial.C x * Polynomial.X ^ m + Polynomial.C y * Polynomial.X ^ m
          rw [map_add, add_mul]
        rw [hadd]
        exact Ideal.add_mem _ ihx ihy
    exact hmem_mon ((p : Polynomial A).coeff m) hm

/-- The irrelevant ideal `I_+ = (J · X) ⊆ ReesAlgebra A J`. -/
private def reesIrrelIdeal {A : Type*} [CommRing A] (J : Ideal A) : Ideal (ReesAlgebra A J) :=
  Ideal.span { p : ReesAlgebra A J | ∃ a ∈ J, (p : Polynomial A) = Polynomial.C a * Polynomial.X }

/-- Every homogeneous element `C m * X ^ k` with `m ∈ J ^ k` lies in `reesIrrelIdeal J ^ k`. -/
private lemma C_mul_X_pow_mem_reesIrrelIdeal_pow {A : Type*} [CommRing A] (J : Ideal A) :
    ∀ (k : ℕ) (m : A) (hm : m ∈ J ^ k),
      reesMon k m hm ∈ reesIrrelIdeal J ^ k := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ k ih =>
    intro m hm
    have hmul_pow : ∀ b : A, (hb : b ∈ J * J ^ k) →
        reesMon (k + 1) b (by rw [pow_succ']; exact hb) ∈ reesIrrelIdeal J ^ (k + 1) := by
      intro b hb
      induction hb using Submodule.mul_induction_on' with
      | mem_mul_mem a ha c hc =>
        have h1 : a ∈ J ^ 1 := by rwa [pow_one]
        have hfactor :
            reesMon (k + 1) (a * c) (by rw [pow_succ']; exact Ideal.mul_mem_mul ha hc) =
            reesMon 1 a h1 * reesMon k c hc := by
          apply Subtype.ext
          change Polynomial.C (a * c) * Polynomial.X ^ (k + 1) =
            (Polynomial.C a * Polynomial.X ^ 1) * (Polynomial.C c * Polynomial.X ^ k)
          rw [map_mul, pow_one, pow_succ']
          ring
        rw [hfactor, pow_succ']
        have ha_mem : reesMon 1 a h1 ∈ reesIrrelIdeal J :=
          Ideal.subset_span ⟨a, ha, by simp [reesMon]⟩
        exact Ideal.mul_mem_mul ha_mem (ih c hc)
      | add x hx y hy ihx ihy =>
        have hadd :
            reesMon (k + 1) (x + y) (by rw [pow_succ']; exact Ideal.add_mem _ hx hy) =
            reesMon (k + 1) x (by rw [pow_succ']; exact hx) +
            reesMon (k + 1) y (by rw [pow_succ']; exact hy) := by
          apply Subtype.ext
          change Polynomial.C (x + y) * Polynomial.X ^ (k + 1) =
            Polynomial.C x * Polynomial.X ^ (k + 1) + Polynomial.C y * Polynomial.X ^ (k + 1)
          rw [map_add, add_mul]
        rw [hadd]
        exact Ideal.add_mem _ ihx ihy
    exact hmul_pow m (by rwa [pow_succ'] at hm)

/-- Every element of `reesIrrelIdeal J ^ k` has `coeff m = 0` for `m < k`. -/
private lemma coeff_eq_zero_of_mem_reesIrrelIdeal_pow {A : Type*} [CommRing A] (J : Ideal A) :
    ∀ (k : ℕ) (x : ReesAlgebra A J), x ∈ reesIrrelIdeal J ^ k →
      ∀ m < k, (x : Polynomial A).coeff m = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ _ m hm
    omega
  | succ k ih =>
    intro x hx
    rw [pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      intro m hm
      have ha0 : (a : Polynomial A).coeff 0 = 0 := by
        induction ha using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨c, _, hu_eq⟩
          rw [hu_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          simp
        | zero => simp
        | add u v _ _ ihu ihv =>
          change ((u : Polynomial A) + (v : Polynomial A)).coeff 0 = 0
          rw [Polynomial.coeff_add, ihu, ihv, add_zero]
        | smul r u _ ihu =>
          change ((r : Polynomial A) * (u : Polynomial A)).coeff 0 = 0
          rw [Polynomial.coeff_mul]
          simp [ihu]
      change ((a : Polynomial A) * (b : Polynomial A)).coeff m = 0
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      have hadd : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 = 0
      · rw [h1, ha0, zero_mul]
      · have h2 : ij.2 < k := by omega
        rw [ih b hb ij.2 h2, mul_zero]
    | add u _ v _ ihu ihv =>
      intro m hm
      change ((u : Polynomial A) + (v : Polynomial A)).coeff m = 0
      rw [Polynomial.coeff_add, ihu m hm, ihv m hm, add_zero]

/-- **One-Step Ratliff–Rush Stabilization (`exists_rr_step_threshold`):**
For any ideal `J` in a commutative Noetherian ring `A`, there exists `D : ℕ` such that for all
`d ≥ D`, all `k : ℕ`, and all `f ∈ J ^ d`, if `∀ m ∈ J ^ k, f * m ∈ J ^ (d + 1 + k)`, then
`f ∈ J ^ (d + 1)`. -/
theorem exists_rr_step_threshold {A : Type*} [CommRing A] [IsNoetherianRing A] (J : Ideal A) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (k : ℕ) (f : A),
      f ∈ J ^ d → (∀ m ∈ J ^ k, f * m ∈ J ^ (d + 1 + k)) → f ∈ J ^ (d + 1) := by
  let R := ReesAlgebra A J
  have : IsNoetherianRing R := reesAlgebra_isNoetherianRing J
  let J_R : Ideal R := Ideal.map (algebraMap A R) J
  let I_plus : Ideal R := reesIrrelIdeal J
  let K : ℕ →o Ideal R :=
    { toFun := fun k => J_R.colon (I_plus ^ k : Ideal R)
      monotone' := fun k₁ k₂ hle p hp => by
        rw [Submodule.mem_colon] at hp ⊢
        intro x hx
        exact hp x (Ideal.pow_le_pow_right hle hx) }
  rcases monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) K with ⟨k₀, hk₀⟩
  rcases (IsNoetherian.noetherian (K k₀)) with ⟨s, hs⟩
  let D₀ : ℕ := s.sup (fun q => (q : Polynomial A).natDegree)
  refine ⟨D₀ + k₀, fun d hd k f hf_mem hfk => ?_⟩
  let p : R := reesMon d f hf_mem
  have hp_mem_Kk : p ∈ K k := by
    change p ∈ J_R.colon (I_plus ^ k : Ideal R)
    rw [Submodule.mem_colon]
    intro x hx
    rw [mem_map_ideal_reesAlgebra_iff]
    intro m
    change ((Polynomial.C f * Polynomial.X ^ d) * (x : Polynomial A)).coeff m ∈ J ^ (m + 1)
    have hmul_eq : (Polynomial.C f * Polynomial.X ^ d) * (x : Polynomial A) =
        Polynomial.C f * ((x : Polynomial A) * Polynomial.X ^ d) := by ring
    rw [hmul_eq, Polynomial.coeff_C_mul]
    by_cases hmd : d ≤ m
    · rw [Polynomial.coeff_mul_X_pow' (x : Polynomial A) d m]
      simp only [hmd, ↓reduceIte]
      by_cases hmk : m - d < k
      · rw [coeff_eq_zero_of_mem_reesIrrelIdeal_pow J k x hx (m - d) hmk, mul_zero]
        exact Ideal.zero_mem _
      · have hge : k ≤ m - d := by omega
        have hx_mem : (x : Polynomial A).coeff (m - d) ∈ J ^ (m - d - k) * J ^ k := by
          have h1 : (x : Polynomial A).coeff (m - d) ∈ J ^ (m - d) := x.2 (m - d)
          rwa [← pow_add, Nat.sub_add_cancel hge]
        have hmul_x : ∀ w : A, w ∈ J ^ (m - d - k) * J ^ k → f * w ∈ J ^ (m + 1) := by
          intro w hw
          induction hw using Submodule.mul_induction_on' with
          | mem_mul_mem u hu v hv =>
            have hfv : f * v ∈ J ^ (d + 1 + k) := hfk v hv
            have hprod : u * (f * v) ∈ J ^ (m - d - k) * J ^ (d + 1 + k) :=
              Ideal.mul_mem_mul hu hfv
            rw [← pow_add, show m - d - k + (d + 1 + k) = m + 1 by omega] at hprod
            simpa [mul_left_comm, mul_assoc] using hprod
          | add u _ v _ ihu ihv =>
            rw [mul_add]
            exact Ideal.add_mem _ ihu ihv
        exact hmul_x ((x : Polynomial A).coeff (m - d)) hx_mem
    · rw [Polynomial.coeff_mul_X_pow' (x : Polynomial A) d m]
      simp [hmd]
  have hp_mem_K0 : p ∈ K k₀ := by
    have hle : K k ≤ K (max k k₀) := K.monotone (le_max_left k k₀)
    have heq : K k₀ = K (max k k₀) := hk₀ (max k k₀) (le_max_right k k₀)
    rw [heq]
    exact hle hp_mem_Kk
  rw [← hs, Submodule.mem_span_finset] at hp_mem_K0
  rcases hp_mem_K0 with ⟨r, _, hr_sum⟩
  have hf_eq : f = ∑ q ∈ s, ((r q : Polynomial A) * (q : Polynomial A)).coeff d := by
    have hcoeff := congrArg (fun u : R => (u : Polynomial A).coeff d) hr_sum.symm
    have hp_c : (p : Polynomial A).coeff d = f := by
      change (Polynomial.C f * Polynomial.X ^ d).coeff d = f
      simp
    rw [hp_c] at hcoeff
    rw [hcoeff]
    simp only [smul_eq_mul, AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
    rfl
  rw [hf_eq]
  apply Ideal.sum_mem
  intro q hq
  rw [Polynomial.coeff_mul]
  apply Ideal.sum_mem
  intro ij hij
  have hadd : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hdeg : (q : Polynomial A).natDegree < ij.2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    exact Ideal.zero_mem _
  · have hj_le : ij.2 ≤ D₀ :=
      le_trans (Nat.le_of_not_lt hdeg) (Finset.le_sup (f := fun u : R => (u : Polynomial A).natDegree) hq)
    have hi_ge : k₀ ≤ ij.1 := by omega
    have hr_mem : (r q : Polynomial A).coeff ij.1 ∈ J ^ (ij.1 - k₀) * J ^ k₀ := by
      have h1 : (r q : Polynomial A).coeff ij.1 ∈ J ^ ij.1 := (r q).2 ij.1
      rwa [← pow_add, Nat.sub_add_cancel hi_ge]
    have hq_mem_K0 : q ∈ K k₀ := by
      rw [← hs]
      exact Ideal.subset_span hq
    have hmul_coeff : ∀ w : A, w ∈ J ^ (ij.1 - k₀) * J ^ k₀ →
        w * (q : Polynomial A).coeff ij.2 ∈ J ^ (d + 1) := by
      intro w hw
      induction hw using Submodule.mul_induction_on' with
      | mem_mul_mem u hu v hv =>
        have hv_irrel : reesMon k₀ v hv ∈ I_plus ^ k₀ :=
          C_mul_X_pow_mem_reesIrrelIdeal_pow J k₀ v hv
        have hqv_JR : q * reesMon k₀ v hv ∈ J_R :=
          (Submodule.mem_colon.mp hq_mem_K0) _ hv_irrel
        have hqv_coeff : ((q : Polynomial A) * (Polynomial.C v * Polynomial.X ^ k₀)).coeff (ij.2 + k₀) ∈
            J ^ (ij.2 + k₀ + 1) :=
          (mem_map_ideal_reesAlgebra_iff J _).mp hqv_JR (ij.2 + k₀)
        have hsimp : ((q : Polynomial A) * (Polynomial.C v * Polynomial.X ^ k₀)).coeff (ij.2 + k₀) =
            v * (q : Polynomial A).coeff ij.2 := by
          have h1 : (q : Polynomial A) * (Polynomial.C v * Polynomial.X ^ k₀) =
              Polynomial.C v * ((q : Polynomial A) * Polynomial.X ^ k₀) := by ring
          rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow]
        rw [hsimp] at hqv_coeff
        have hprod : u * (v * (q : Polynomial A).coeff ij.2) ∈
            J ^ (ij.1 - k₀) * J ^ (ij.2 + k₀ + 1) :=
          Ideal.mul_mem_mul hu hqv_coeff
        rw [← pow_add, show ij.1 - k₀ + (ij.2 + k₀ + 1) = d + 1 by omega] at hprod
        simpa [mul_assoc] using hprod
      | add u _ v _ ihu ihv =>
        rw [add_mul]
        exact Ideal.add_mem _ ihu ihv
    exact hmul_coeff ((r q : Polynomial A).coeff ij.1) hr_mem

/-- **General Ratliff–Rush Theorem in a Noetherian Domain (`exists_ratliff_rush_threshold_domain`):**
For any nonzero ideal `J` in a commutative Noetherian integral domain `A`, there exists `n_rr : ℕ`
such that for all `n ≥ n_rr`, all `k : ℕ`, and all `f : A`,
`(∀ m ∈ J ^ k, f * m ∈ J ^ (k + n)) → f ∈ J ^ n`. -/
theorem exists_ratliff_rush_threshold_domain {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] (J : Ideal A) (hJ : J ≠ ⊥) :
    ∃ n_rr : ℕ, ∀ n ≥ n_rr, ∀ (k : ℕ) (f : A),
      (∀ m ∈ J ^ k, f * m ∈ J ^ (k + n)) → f ∈ J ^ n := by
  rcases exists_rr_step_threshold J with ⟨D, hD⟩
  have hind : ∀ (n : ℕ), D ≤ n → ∀ (k : ℕ) (f : A),
      f ∈ J ^ D → (∀ m ∈ J ^ k, f * m ∈ J ^ (k + n)) → f ∈ J ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _ _ hf _; exact hf
    | succ m hm ih =>
      intro k f hfD hfk
      have hfm : f ∈ J ^ m := ih k f hfD fun x hx =>
        Ideal.pow_le_pow_right (by omega) (hfk x hx)
      exact hD m hm k f hfm fun x hx => by
        have h1 := hfk x hx
        rwa [Nat.add_comm k (m + 1)] at h1
  have hex_g : ∃ g ∈ J, g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hJ
    rw [eq_bot_iff]
    intro x hx
    exact Ideal.mem_bot.mpr (hall x hx)
  rcases hex_g with ⟨g, hg_mem, hg_ne⟩
  have hgD_mem : g ^ D ∈ J ^ D := Ideal.pow_mem_pow hg_mem D
  have hgD_ne : g ^ D ≠ 0 := pow_ne_zero D hg_ne
  rcases artin_rees_ideal_inf J (Ideal.span {g ^ D}) with ⟨c, hc⟩
  refine ⟨c + D, fun n hn k f hfk => ?_⟩
  have hfgD_in_JD : f * g ^ D ∈ J ^ D := Ideal.mul_mem_left _ f hgD_mem
  have hfgD_pow : f * g ^ D ∈ J ^ (n + D) := by
    apply hind (n + D) (by omega) k (f * g ^ D) hfgD_in_JD
    intro m hm
    have hfm : f * m ∈ J ^ (k + n) := hfk m hm
    have hprod : (f * m) * g ^ D ∈ J ^ (k + n) * J ^ D := Ideal.mul_mem_mul hfm hgD_mem
    rw [← pow_add, show k + n + D = k + (n + D) by omega] at hprod
    simpa [mul_right_comm, mul_assoc] using hprod
  have hfgD_inf : f * g ^ D ∈ J ^ (n + D) ⊓ Ideal.span {g ^ D} :=
    ⟨hfgD_pow, Ideal.mul_mem_left _ f (Ideal.subset_span (Set.mem_singleton _))⟩
  rw [hc (n + D) (by omega)] at hfgD_inf
  have hle_mul : J ^ (n + D - c) * (J ^ c ⊓ Ideal.span {g ^ D}) ≤ J ^ D * Ideal.span {g ^ D} :=
    Ideal.mul_mono (Ideal.pow_le_pow_right (by omega)) inf_le_right
  have hfgD_mul : f * g ^ D ∈ J ^ D * Ideal.span {g ^ D} := hle_mul hfgD_inf
  have hmul_gen : ∀ z : A, z ∈ J ^ D * Ideal.span {g ^ D} → ∃ h ∈ J ^ D, z = h * g ^ D := by
    intro z hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rcases Ideal.mem_span_singleton.mp hb with ⟨r, rfl⟩
      exact ⟨a * r, Ideal.mul_mem_right r _ ha, by ring⟩
    | add x _ y _ ihx ihy =>
      rcases ihx with ⟨hx, hx_mem, hx_eq⟩
      rcases ihy with ⟨hy, hy_mem, hy_eq⟩
      exact ⟨hx + hy, Ideal.add_mem _ hx_mem hy_mem, by rw [hx_eq, hy_eq, add_mul]⟩
  rcases hmul_gen (f * g ^ D) hfgD_mul with ⟨h, hh_mem, hh_eq⟩
  have hf_eq_h : f = h := mul_right_cancel₀ hgD_ne hh_eq
  have hf_in_JD : f ∈ J ^ D := hf_eq_h ▸ hh_mem
  exact hind n (by omega) k f hf_in_JD hfk

/-- **Theorem 1: Ratliff–Rush Eventual Stabilization (`exists_ratliff_rush_threshold`):**
For any ideal `J : Ideal (PolyRing ℂ N)` generated by finitely many elements
`gens : Fin (M_gen + 1) → PolyRing ℂ N` with at least one nonzero generator, there exists
`n_rr : ℕ` such that for all `n ≥ n_rr`, `J ^ n` is Ratliff–Rush closed with respect to `gens`:
`∀ (a : ℕ) (f : PolyRing ℂ N), (∀ j, f * gens j ^ a ∈ J ^ (a + n)) → f ∈ J ^ n`. -/
theorem exists_ratliff_rush_threshold {N M_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N)
    {J : Ideal (PolyRing ℂ N)} (hspan : Ideal.span (Set.range gens) = J)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0) :
    ∃ n_rr : ℕ, ∀ n ≥ n_rr, ∀ (a : ℕ) (f : PolyRing ℂ N),
      (∀ j : Fin (M_gen + 1), f * gens j ^ a ∈ J ^ (a + n)) → f ∈ J ^ n := by
  have hJ_ne : J ≠ ⊥ := by
    rcases hgen_ne with ⟨j₀, hj₀⟩
    intro hbot
    have hmem : gens j₀ ∈ J := by
      rw [← hspan]
      exact Ideal.subset_span ⟨j₀, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact hj₀ hmem
  rcases exists_ratliff_rush_threshold_domain J hJ_ne with ⟨n_rr, hn_rr⟩
  refine ⟨n_rr, fun n hn a f hf => ?_⟩
  exact hn_rr n hn ((M_gen + 1) * a) f
    (mul_mem_pow_of_forall_mul_gen_pow_mem gens hspan hf)

end RatliffRush

/-! ### Section 2: Equal-Degree Homogeneous Generators (`exists_equal_deg_homog_gens`) -/

section EqualDegreeGenerators

/-- The degree-`≥ k₀` homogeneous truncation `J_{≥ k₀}` of an ideal `J : Ideal (PolyRing ℂ N)`:
polynomials in `J` whose homogeneous components of degree `< k₀` vanish. -/
def idealTrunc {N : ℕ} (J : Ideal (PolyRing ℂ N)) (k₀ : ℕ) : Ideal (PolyRing ℂ N) where
  carrier := { p : PolyRing ℂ N | p ∈ J ∧ ∀ d < k₀, MvPolynomial.homogeneousComponent d p = 0 }
  zero_mem' := ⟨J.zero_mem, fun _ _ => map_zero _⟩
  add_mem' := fun {p q} hp hq =>
    ⟨J.add_mem hp.1 hq.1, fun d hd => by rw [map_add, hp.2 d hd, hq.2 d hd, add_zero]⟩
  smul_mem' := fun a {p} hp => by
    refine ⟨Ideal.mul_mem_left J a hp.1, fun d hd => ?_⟩
    change MvPolynomial.homogeneousComponent d (a * p) = 0
    rw [← MvPolynomial.sum_homogeneousComponent a, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j p)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    by_cases hij : d = i + j
    · simp only [hij, ↓reduceIte]
      have hj : j < k₀ := by omega
      rw [hp.2 j hj, mul_zero]
    · simp [hij]

lemma idealTrunc_le {N : ℕ} (J : Ideal (PolyRing ℂ N)) (k₀ : ℕ) :
    idealTrunc J k₀ ≤ J := fun _ hp => hp.1

lemma idealTrunc_isGradedSubmodule {N : ℕ} (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J) (k₀ : ℕ) :
    IsGradedSubmodule (GradedSModule.polyModule ℂ N) (idealTrunc J k₀) := by
  intro d p hp
  change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈ idealTrunc J k₀
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    refine ⟨?_, fun m hm => ?_⟩
    · have h1 := hJ d hp.1
      change (if 0 ≤ d then MvPolynomial.homogeneousComponent d.toNat else 0) p ∈ J at h1
      simpa only [hd, ↓reduceIte] using h1
    · rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.homogeneousComponent_isHomogeneous d.toNat p)]
      split_ifs with hmd
      · rw [← hmd]
        exact hp.2 m hm
      · rfl
  · simp only [hd, ↓reduceIte]
    exact (idealTrunc J k₀).zero_mem

/-- Every element of `J` multiplied by `(X i) ^ k₀` lies in `idealTrunc J k₀`, so `idealTrunc J k₀`
defines the exact same sheaf / saturation on `ℙ^N` as `J`. -/
lemma X_pow_mul_mem_idealTrunc {N : ℕ} (J : Ideal (PolyRing ℂ N)) (k₀ : ℕ)
    {p : PolyRing ℂ N} (hp : p ∈ J) (i : Fin (N + 1)) :
    (MvPolynomial.X i : PolyRing ℂ N) ^ k₀ * p ∈ idealTrunc J k₀ := by
  refine ⟨Ideal.mul_mem_left J _ hp, fun d hd => ?_⟩
  rw [← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hX : ((MvPolynomial.X i : PolyRing ℂ N) ^ k₀).IsHomogeneous k₀ := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow k₀
  have hhom := hX.mul (MvPolynomial.homogeneousComponent_isHomogeneous j p)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  have hne : d ≠ k₀ + j := by omega
  simp [hne]

/-- Helper: splitting a multi-index `e` of degree `≥ r` as `α + β` with `α.degree = r`. -/
private lemma exists_add_of_le_degree {N : ℕ} :
    ∀ (r : ℕ) (e : Fin (N + 1) →₀ ℕ), r ≤ e.degree →
      ∃ (α β : Fin (N + 1) →₀ ℕ), α.degree = r ∧ α + β = e := by
  intro r
  induction r with
  | zero =>
    intro e _
    exact ⟨0, e, by simp, zero_add e⟩
  | succ r ih =>
    intro e he
    have hpos : 0 < ∑ i : Fin (N + 1), e i := by
      rw [← Finsupp.degree_eq_sum]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    let e' : Fin (N + 1) →₀ ℕ := e - Finsupp.single i 1
    have hsplit : Finsupp.single i 1 + e' = e := by
      ext j
      simp only [e', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; omega
    have hsing_deg : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree = 1 := by
      rw [Finsupp.degree_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Finsupp.single_eq_of_ne hji
      · intro h; exact absurd (Finset.mem_univ i) h
    have he'_deg : r ≤ e'.degree := by
      have h1 : (Finsupp.single i 1 : Fin (N + 1) →₀ ℕ).degree + e'.degree = e.degree := by
        rw [← map_add, hsplit]
      omega
    rcases ih e' he'_deg with ⟨α', β, hα'_deg, hα'_add⟩
    refine ⟨Finsupp.single i 1 + α', β, ?_, ?_⟩
    · rw [map_add, hsing_deg, hα'_deg]; omega
    · rw [add_assoc, hα'_add, hsplit]

/-- **Theorem 2: Equal-Degree Homogeneous Generators (`exists_equal_deg_homog_gens`):**
Given any nonzero homogeneous ideal `J : Ideal (PolyRing ℂ N)`, there exist `k₀ ≥ 1`, `M_gen : ℕ`,
and `gens : Fin (M_gen + 1) → PolyRing ℂ N` such that every `gens j` is nonzero and homogeneous of
degree `k₀`, and `Ideal.span (Set.range gens) = idealTrunc J k₀` (with `idealTrunc J k₀ ≤ J`). -/
theorem exists_equal_deg_homog_gens {N : ℕ}
    (J : Ideal (PolyRing ℂ N))
    (hJ : IsGradedSubmodule (GradedSModule.polyModule ℂ N) J)
    (hJ_ne : J ≠ ⊥) :
    ∃ (k₀ M_gen : ℕ) (gens : Fin (M_gen + 1) → PolyRing ℂ N),
      1 ≤ k₀ ∧
      (∀ j : Fin (M_gen + 1), (gens j).IsHomogeneous k₀) ∧
      (∀ j : Fin (M_gen + 1), gens j ≠ 0) ∧
      Ideal.span (Set.range gens) = idealTrunc J k₀ := by
  rcases (IsNoetherian.noetherian J) with ⟨s, hs⟩
  let S_hom : Finset (PolyRing ℂ N) :=
    (s.biUnion fun f =>
      (Finset.range (f.totalDegree + 1)).image fun d => MvPolynomial.homogeneousComponent d f).filter
      (fun g => g ≠ 0)
  have hS_mem : ∀ g ∈ S_hom, g ∈ J := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg1, _⟩
    rcases Finset.mem_biUnion.mp hg1 with ⟨f, hf, hgf⟩
    rcases Finset.mem_image.mp hgf with ⟨d, _, rfl⟩
    have hfJ : f ∈ J := by rw [← hs]; exact Ideal.subset_span hf
    have h1 := hJ (d : ℤ) hfJ
    change (if (0 : ℤ) ≤ (d : ℤ) then MvPolynomial.homogeneousComponent (d : ℤ).toNat else 0) f ∈ J at h1
    simpa only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1
  have hS_ne : ∀ g ∈ S_hom, g ≠ 0 := fun _ hg => (Finset.mem_filter.mp hg).2
  have hS_hom : ∀ g ∈ S_hom, g.IsHomogeneous g.totalDegree := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg1, hne⟩
    rcases Finset.mem_biUnion.mp hg1 with ⟨f, _, hgf⟩
    rcases Finset.mem_image.mp hgf with ⟨d, _, rfl⟩
    have hh := MvPolynomial.homogeneousComponent_isHomogeneous d f
    rwa [hh.totalDegree hne]
  have hS_span : Ideal.span (S_hom : Set (PolyRing ℂ N)) = J := by
    apply le_antisymm
    · rw [Ideal.span_le]
      exact fun g hg => hS_mem g hg
    · rw [← hs, Ideal.span_le]
      intro f hf
      rw [← MvPolynomial.sum_homogeneousComponent f]
      apply Ideal.sum_mem
      intro d hd
      by_cases h0 : MvPolynomial.homogeneousComponent d f = 0
      · rw [h0]; exact Ideal.zero_mem _
      · apply Ideal.subset_span
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩, h0⟩
  have hS_nonempty : S_hom.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hJ_ne
    rw [← hS_span, hemp, Finset.coe_empty, Ideal.span_empty]
  let k₀ : ℕ := max 1 (S_hom.sup MvPolynomial.totalDegree)
  have hk₀_pos : 1 ≤ k₀ := le_max_left _ _
  have hdeg_le : ∀ g ∈ S_hom, g.totalDegree ≤ k₀ := fun g hg =>
    le_trans (Finset.le_sup hg) (le_max_right _ _)
  let T : Finset (PolyRing ℂ N) :=
    S_hom.biUnion fun g =>
      (Finset.univ : Finset (DegIndex N (k₀ - g.totalDegree))).image fun α =>
        MvPolynomial.monomial α.1 (1 : ℂ) * g
  have hT_hom : ∀ h ∈ T, h.IsHomogeneous k₀ := by
    intro h hh
    rcases Finset.mem_biUnion.mp hh with ⟨g, hg, hhg⟩
    rcases Finset.mem_image.mp hhg with ⟨α, _, rfl⟩
    have hmon : (MvPolynomial.monomial α.1 (1 : ℂ) : PolyRing ℂ N).IsHomogeneous (k₀ - g.totalDegree) := by
      apply MvPolynomial.isHomogeneous_monomial
      change (α.1.sum fun _ k => k) = k₀ - g.totalDegree
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum]
      exact α.2
    have hmul := hmon.mul (hS_hom g hg)
    rwa [Nat.sub_add_cancel (hdeg_le g hg)] at hmul
  have hT_ne : ∀ h ∈ T, h ≠ 0 := by
    intro h hh
    rcases Finset.mem_biUnion.mp hh with ⟨g, hg, hhg⟩
    rcases Finset.mem_image.mp hhg with ⟨α, _, rfl⟩
    exact mul_ne_zero (MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) (hS_ne g hg)
  have hT_nonempty : T.Nonempty := by
    rcases hS_nonempty with ⟨g, hg⟩
    rcases nonempty_degIndex N (k₀ - g.totalDegree) with ⟨α⟩
    exact ⟨MvPolynomial.monomial α.1 (1 : ℂ) * g,
      Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩⟩⟩
  have hT_span : Ideal.span (T : Set (PolyRing ℂ N)) = idealTrunc J k₀ := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro h hh
      rcases Finset.mem_biUnion.mp hh with ⟨g, hg, hhg⟩
      rcases Finset.mem_image.mp hhg with ⟨α, _, rfl⟩
      refine ⟨Ideal.mul_mem_left J _ (hS_mem g hg), fun d hd => ?_⟩
      have hhom := hT_hom _ (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩⟩)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      have hne : d ≠ k₀ := by omega
      simp [hne]
    · intro p hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      apply Ideal.sum_mem
      intro d _
      by_cases hd : d < k₀
      · rw [hp.2 d hd]
        exact Ideal.zero_mem _
      · have hd_ge : k₀ ≤ d := by omega
        let q := MvPolynomial.homogeneousComponent d p
        have hq_hom : q.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d p
        have hq_mem : q ∈ J := by
          have h1 := hJ (d : ℤ) hp.1
          change (if (0 : ℤ) ≤ (d : ℤ) then MvPolynomial.homogeneousComponent (d : ℤ).toNat else 0) p ∈ J at h1
          simpa only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using h1
        rw [← hS_span, Submodule.mem_span_finset] at hq_mem
        rcases hq_mem with ⟨r, _, hr_sum⟩
        have hq_eq : q = ∑ g ∈ S_hom,
            MvPolynomial.homogeneousComponent (d - g.totalDegree) (r g) * g := by
          have h1 : q = MvPolynomial.homogeneousComponent d q := by
            rw [MvPolynomial.homogeneousComponent_of_mem hq_hom]; simp
          rw [h1, ← hr_sum, map_sum]
          refine Finset.sum_congr rfl fun g hg => ?_
          change MvPolynomial.homogeneousComponent d (r g * g) = _
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (r g), Finset.sum_mul, map_sum]
          have hdg : g.totalDegree ≤ d := le_trans (hdeg_le g hg) hd_ge
          have hterm : ∀ i ∈ Finset.range ((r g).totalDegree + 1),
              MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i (r g) * g) =
                if i = d - g.totalDegree then MvPolynomial.homogeneousComponent i (r g) * g else 0 := by
            intro i _
            have hmul_hom := (MvPolynomial.homogeneousComponent_isHomogeneous i (r g)).mul (hS_hom g hg)
            rw [MvPolynomial.homogeneousComponent_of_mem hmul_hom]
            split_ifs with h1 h2
            · rfl
            · exfalso; omega
            · exfalso; omega
            · rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hmem : d - g.totalDegree ∈ Finset.range ((r g).totalDegree + 1)
          · split_ifs
            rfl
          · have hlt : (r g).totalDegree < d - g.totalDegree := by
              rw [Finset.mem_range] at hmem; omega
            rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hlt, zero_mul]
            split_ifs
            rfl
        change q ∈ Ideal.span (T : Set (PolyRing ℂ N))
        rw [hq_eq]
        apply Ideal.sum_mem
        intro g hg
        have hdg : g.totalDegree ≤ k₀ := hdeg_le g hg
        let u := MvPolynomial.homogeneousComponent (d - g.totalDegree) (r g)
        have hu_hom : u.IsHomogeneous (d - g.totalDegree) :=
          MvPolynomial.homogeneousComponent_isHomogeneous _ _
        change u * g ∈ Ideal.span (T : Set (PolyRing ℂ N))
        rw [u.as_sum, Finset.sum_mul]
        apply Ideal.sum_mem
        intro e he
        have he_deg : e.degree = d - g.totalDegree := by
          have h1 := hu_hom (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply] at h1
          have h2 : e.sum (fun _ k => k) = d - g.totalDegree := by simpa using h1
          rw [Finsupp.degree_eq_sum]
          exact (Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)).symm.trans h2
        rcases exists_add_of_le_degree (k₀ - g.totalDegree) e (by omega) with ⟨α, β, hα_deg, hαβ⟩
        have hmon_eq : MvPolynomial.monomial e (u.coeff e) * g =
            MvPolynomial.monomial β (u.coeff e) * (MvPolynomial.monomial α (1 : ℂ) * g) := by
          rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one, add_comm β α, hαβ]
        rw [hmon_eq]
        apply Ideal.mul_mem_left
        apply Ideal.subset_span
        rw [Finset.mem_coe]
        exact Finset.mem_biUnion.mpr ⟨g, hg,
          Finset.mem_image.mpr ⟨⟨α, hα_deg⟩, Finset.mem_univ _, rfl⟩⟩
  have hT_pos : 0 < T.card := Finset.card_pos.mpr hT_nonempty
  let M_gen : ℕ := T.card - 1
  have hcard : Fintype.card { h // h ∈ T } = M_gen + 1 := by
    rw [Fintype.card_coe]; omega
  let eT : Fin (M_gen + 1) ≃ { h // h ∈ T } := (Fintype.equivFinOfCardEq hcard).symm
  let gens : Fin (M_gen + 1) → PolyRing ℂ N := fun j => (eT j).1
  refine ⟨k₀, M_gen, gens, hk₀_pos, fun j => hT_hom _ (eT j).2, fun j => hT_ne _ (eT j).2, ?_⟩
  have hrange : Set.range gens = (T : Set (PolyRing ℂ N)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (eT j).2
    · intro hx; exact ⟨eT.symm ⟨x, hx⟩, by simp [gens]⟩
  rw [hrange, hT_span]

end EqualDegreeGenerators

/-! ### Section 3: Blow-up Ideal Properness & No Irrelevant Associated Prime (`blowupProjIdeal_proper_no_irrel`) -/

section BlowupIdealPrimality

/-- `blowupProjIdeal gens k_seg` is a prime ideal of `PolyRing ℂ (weightedSegreDim N M_gen k_seg)`,
being the kernel of `blowupProjEvalHom gens k_seg` into the integral domain
`Polynomial (PolyRing ℂ N)`. -/
theorem blowupProjIdeal_isPrime {N M_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (k_seg : ℕ) :
    (blowupProjIdeal gens k_seg).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : PolyRing ℂ (weightedSegreDim N M_gen k_seg)) ∈ blowupProjIdeal gens k_seg := by
      rw [htop]; trivial
    rw [mem_blowupProjIdeal_iff, map_one] at h1
    exact one_ne_zero h1
  · intro P Q hPQ
    rw [mem_blowupProjIdeal_iff, map_mul, mul_eq_zero] at hPQ
    exact hPQ

/-- **Theorem 3: Blow-up Ideal Properness & No Irrelevant Associated Prime
(`blowupProjIdeal_proper_no_irrel`):**
For `gens : Fin (M_gen + 1) → PolyRing ℂ N` with at least one nonzero generator and any `k_seg : ℕ`,
`BlowupIntersectionSystem.blowupProjIdeal gens k_seg` is:
1. a prime ideal (`IsPrime`),
2. proper (`≠ ⊤`),
3. omits at least one coordinate `MvPolynomial.X v`, and
4. has no irrelevant associated prime:
   `irrelQuotIdeal (blowupProjIdeal gens k_seg) ∉ associatedPrimes (PolyRing ℂ N' ⧸ I) (PolyRing ℂ N' ⧸ I)`. -/
theorem blowupProjIdeal_proper_no_irrel {N M_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ N) (k_seg : ℕ)
    (hgen_ne : ∃ j₀ : Fin (M_gen + 1), gens j₀ ≠ 0) :
    (blowupProjIdeal gens k_seg).IsPrime ∧
    blowupProjIdeal gens k_seg ≠ ⊤ ∧
    (∃ v : Fin (weightedSegreDim N M_gen k_seg + 1),
      MvPolynomial.X v ∉ blowupProjIdeal gens k_seg) ∧
    irrelQuotIdeal (blowupProjIdeal gens k_seg) ∉
      associatedPrimes
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ blowupProjIdeal gens k_seg)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ blowupProjIdeal gens k_seg) := by
  have hprime : (blowupProjIdeal gens k_seg).IsPrime := blowupProjIdeal_isPrime gens k_seg
  have hproper : blowupProjIdeal gens k_seg ≠ ⊤ := hprime.ne_top
  rcases hgen_ne with ⟨j₀, hj₀⟩
  let v : Fin (weightedSegreDim N M_gen k_seg + 1) := pureVertex k_seg (0 : Fin (N + 1)) j₀
  have hv_notMem : MvPolynomial.X v ∉ blowupProjIdeal gens k_seg := by
    rw [mem_blowupProjIdeal_iff, blowupProjEvalHom_X, zPoly_pureVertex]
    have hX0 : (MvPolynomial.X (0 : Fin (N + 1)) : PolyRing ℂ N) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hcoef : (MvPolynomial.X (0 : Fin (N + 1)) : PolyRing ℂ N) ^ k_seg * gens j₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero k_seg hX0) hj₀
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcoef) Polynomial.X_ne_zero
  have hno_irrel : irrelQuotIdeal (blowupProjIdeal gens k_seg) ∉
      associatedPrimes
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ blowupProjIdeal gens k_seg)
        (PolyRing ℂ (weightedSegreDim N M_gen k_seg) ⧸ blowupProjIdeal gens k_seg) := by
    intro hass
    rcases hass.2 with ⟨x, hx⟩
    have hx_ne : x ≠ 0 := by
      intro h0
      apply hass.1.ne_top
      rw [hx, h0]
      ext y
      simp only [Submodule.mem_top, iff_true]
      refine ⟨1, ?_⟩
      rw [pow_one, Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
    have hXv_mem : Ideal.Quotient.mk (blowupProjIdeal gens k_seg) (MvPolynomial.X v) ∈
        irrelQuotIdeal (blowupProjIdeal gens k_seg) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v, rfl⟩)
    rw [hx] at hXv_mem
    rcases hXv_mem with ⟨k, hk⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot] at hk
    have hpow : (Ideal.Quotient.mk (blowupProjIdeal gens k_seg) (MvPolynomial.X v)) ^ k = 0 :=
      (mul_eq_zero.mp hk).resolve_right hx_ne
    have hXv_zero : Ideal.Quotient.mk (blowupProjIdeal gens k_seg) (MvPolynomial.X v) = 0 :=
      eq_zero_of_pow_eq_zero hpow
    exact hv_notMem (Ideal.Quotient.eq_zero_iff_mem.mp hXv_zero)
  exact ⟨hprime, hproper, ⟨v, hv_notMem⟩, hno_irrel⟩

end BlowupIdealPrimality

end EllipticLog.RatliffRushAndBlowupIdeal
