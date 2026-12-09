import EllipticLog.InvariantFrame
import EllipticLog.WeightedBlowupCore
import EllipticLog.CechSurjectivityBridge
import Mathlib.Basic.Complex.Basic

/-!
# Projective Embedding of `E° × 𝔸^m` and Pairwise Coprimality of Centre Ideals (Theorem 4.6 Steps 1–2)

This module formalizes Steps 1–2 of Theorem 4.6 in *Irrationality Exponents of Real Elliptic
Logarithms*:

1. **Product closure of the polar section space `S_W(H)` (`mul_mem_polarSectionSpace`,
   `prod_mem_polarSectionSpace_mul`):**
   Using `InvariantFrame.InPolarSectionSpace`:
   - `polarWeight_mul_le`: `polarWeight (u * v) ≤ polarWeight u + polarWeight v` in
     `WeierstrassCoordRing R A B`.
   - `mul_mem_polarSectionSpace`: if `f ∈ S_W(H₁)` and `g ∈ S_W(H₂)`, then `f * g ∈ S_W(H₁ + H₂)`.
   - `prod_mem_polarSectionSpace_mul`: any product of `n` elements of `S_W(R)` lies in
     `S_W(n * R)`, yielding `Sym^n S_W(R) ⊆ S_W(n * R)`.

2. **Coordinate-ring maximal ideals at distinct points of `E° × 𝔸^m`
   (`centreMaximalIdeal_coprime`, `pairwise_coprime_pow_of_radical_maxIdeal`):**
   In the coordinate ring `EllipticAffineRing K A B m := MvPolynomial (Fin m) (WeierstrassCoordRing K A B)`
   (specialized to `R_EA A B m := EllipticAffineRing ℂ A B m`), for any point
   `P = (x₀, y₀, c₁, ..., c_m)` with `y₀² = x₀³ + A x₀ + B`, we define the evaluation ring
   homomorphism `evalPoint P` and its kernel `maxIdeal P := RingHom.ker (evalPoint P)`. We prove:
   - `maxIdeal_isMaximal`: `(maxIdeal P).IsMaximal`.
   - `centreMaximalIdeal_coprime`: whenever `P₁ ≠ P₂`, `IsCoprime (maxIdeal P₁) (maxIdeal P₂)`.
   - `pairwise_coprime_pow_of_radical_maxIdeal`: for any pairwise distinct centres `P_λ` and
     ideals `I_λ` with `(maxIdeal P_λ) ^ M_λ ≤ I_λ ≤ maxIdeal P_λ`, the powers `I_λ ^ n` are
     pairwise coprime for all `n : ℕ`.

3. **Algebraic local coordinate ideal at `P_λ` (`centreWeightedIdeal`):**
   We define the global algebraic centre ideal
   `centreWeightedIdeal P d₀ d g := Ideal.span ({(x - x_λ)^{d₀}, (y - y_λ)^{d₀}} ∪ {(X_i - c_{λ,i} - g_i(x - x_λ))^{d_i}})`,
   prove the local-ring redundancy identity `(y - y_λ)^{d₀} * (y + y_λ)^{d₀} ∈ Ideal.span {(x - x_λ)^{d₀}}`
   (with `evalPoint P ((y + y_λ)^{d₀}) = (2 * y_λ)^{d₀} ≠ 0` whenever `y_λ ≠ 0`, showing `(y - y_λ)^{d₀}`
   is redundant in the local ring `𝒪_{P_λ}` and separates `P_λ` from `(x_λ, -y_λ, c_λ)` globally),
   prove `(maxIdeal P_λ) ^ M ≤ centreWeightedIdeal P_λ d₀ d g ≤ maxIdeal P_λ` for explicit
   `M = 2 * d₀ + ∑ i, d i + 1`, and deduce by `WeightedBlowupCore.piQuotient_pow_surjective` that
   `R_EA` surjects onto `Π λ, R_EA ⧸ (centreWeightedIdeal (P λ) ... ^ n)` for all `n : ℕ`.
-/

noncomputable section

open scoped BigOperators
open Polynomial
open EllipticLog.InvariantFrame
open EllipticLog.WeightedBlowupCore

namespace EllipticLog.ProjectiveEmbedding

/-! ### Section 1: Product Closure of `S_W(H)` (`Sym^n S_W(R) ⊆ S_W(n * R)`) -/

section PolarProductClosure

variable {R : Type*} [CommRing R] {A B : R} {m : ℕ}

lemma polarWeight_one :
    WeierstrassCoordRing.polarWeight (1 : WeierstrassCoordRing R A B) = 0 := by
  classical
  unfold WeierstrassCoordRing.polarWeight
  simp

/-- Subadditivity of `polarWeight` under multiplication in `WeierstrassCoordRing R A B`. -/
theorem polarWeight_mul_le (u v : WeierstrassCoordRing R A B) :
    WeierstrassCoordRing.polarWeight (u * v) ≤
      WeierstrassCoordRing.polarWeight u + WeierstrassCoordRing.polarWeight v := by
  classical
  unfold WeierstrassCoordRing.polarWeight
  refine max_le ?_ ?_
  · -- p-component: `u.p * v.p + weierstrassCubic A B * u.q * v.q`
    simp only [WeierstrassCoordRing.mul_p]
    have h1 : 2 * (u.p * v.p).natDegree ≤
        max (2 * u.p.natDegree) (if u.q = 0 then 0 else 2 * u.q.natDegree + 3) +
        max (2 * v.p.natDegree) (if v.q = 0 then 0 else 2 * v.q.natDegree + 3) := by
      have hd : (u.p * v.p).natDegree ≤ u.p.natDegree + v.p.natDegree := natDegree_mul_le
      omega
    have h2 : 2 * (weierstrassCubic A B * u.q * v.q).natDegree ≤
        max (2 * u.p.natDegree) (if u.q = 0 then 0 else 2 * u.q.natDegree + 3) +
        max (2 * v.p.natDegree) (if v.q = 0 then 0 else 2 * v.q.natDegree + 3) := by
      by_cases huq : u.q = 0
      · simp [huq]
      · by_cases hvq : v.q = 0
        · simp [hvq]
        · simp only [huq, hvq, ↓reduceIte]
          have hd1 : (weierstrassCubic A B * u.q * v.q).natDegree ≤
              (weierstrassCubic A B * u.q).natDegree + v.q.natDegree := natDegree_mul_le
          have hd2 : (weierstrassCubic A B * u.q).natDegree ≤
              (weierstrassCubic A B).natDegree + u.q.natDegree := natDegree_mul_le
          have hd3 : (weierstrassCubic A B).natDegree ≤ 3 := natDegree_weierstrassCubic_le A B
          omega
    have hsum : (u.p * v.p + weierstrassCubic A B * u.q * v.q).natDegree ≤
        max (u.p * v.p).natDegree (weierstrassCubic A B * u.q * v.q).natDegree :=
      natDegree_add_le _ _
    omega
  · -- q-component: `u.p * v.q + u.q * v.p`
    simp only [WeierstrassCoordRing.mul_q]
    by_cases hq : u.p * v.q + u.q * v.p = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      by_cases h1 : u.p * v.q = 0
      · have h2 : u.q * v.p ≠ 0 := by intro h; apply hq; simp [h1, h]
        have huq : u.q ≠ 0 := by intro h; apply h2; simp [h]
        simp only [h1, zero_add, huq, ↓reduceIte]
        have hd : (u.q * v.p).natDegree ≤ u.q.natDegree + v.p.natDegree := natDegree_mul_le
        omega
      · by_cases h2 : u.q * v.p = 0
        · have hvq : v.q ≠ 0 := by intro h; apply h1; simp [h]
          simp only [h2, add_zero, hvq, ↓reduceIte]
          have hd : (u.p * v.q).natDegree ≤ u.p.natDegree + v.q.natDegree := natDegree_mul_le
          omega
        · have hvq : v.q ≠ 0 := by intro h; apply h1; simp [h]
          have huq : u.q ≠ 0 := by intro h; apply h2; simp [h]
          simp only [huq, hvq, ↓reduceIte]
          have hd : (u.p * v.q + u.q * v.p).natDegree ≤
              max (u.p * v.q).natDegree (u.q * v.p).natDegree := natDegree_add_le _ _
          have hd1 : (u.p * v.q).natDegree ≤ u.p.natDegree + v.q.natDegree := natDegree_mul_le
          have hd2 : (u.q * v.p).natDegree ≤ u.q.natDegree + v.p.natDegree := natDegree_mul_le
          omega

lemma exists_polarWeight_sum_le {ι : Type*} (s : Finset ι)
    (c : ι → WeierstrassCoordRing R A B) (h : ∑ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 ∧
      WeierstrassCoordRing.polarWeight (∑ j ∈ s, c j) ≤ WeierstrassCoordRing.polarWeight (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    by_cases hca : c a = 0
    · rw [hca, zero_add] at h ⊢
      obtain ⟨i, hi, hci, hle⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hci, hle⟩
    · by_cases hs : ∑ j ∈ s, c j = 0
      · rw [hs, add_zero]
        exact ⟨a, Finset.mem_insert_self a s, hca, le_rfl⟩
      · obtain ⟨i, hi, hci, hle⟩ := ih hs
        have hadd := WeierstrassCoordRing.polarWeight_add_le (c a) (∑ j ∈ s, c j)
        rcases le_total (WeierstrassCoordRing.polarWeight (c a))
            (WeierstrassCoordRing.polarWeight (c i)) with hcmp | hcmp
        · refine ⟨i, Finset.mem_insert_of_mem hi, hci, ?_⟩
          exact le_trans hadd (max_le hcmp hle)
        · refine ⟨a, Finset.mem_insert_self a s, hca, ?_⟩
          exact le_trans hadd (max_le le_rfl (le_trans hle hcmp))

lemma inPolarSectionSpace_one {w₀ : ℝ} {w : Fin m → ℝ} {H : ℝ} (hH : 0 ≤ H) :
    InPolarSectionSpace w₀ w H (1 : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) := by
  intro d hd
  have hd0 : d = 0 := by
    by_contra hne
    apply hd
    rw [MvPolynomial.coeff_one]
    simp [Ne.symm hne]
  subst hd0
  simp [polarWeight_one, hH]

lemma polarWeight_ofBase_mul_le (r : R) (u : WeierstrassCoordRing R A B) :
    WeierstrassCoordRing.polarWeight (WeierstrassCoordRing.ofBase A B r * u) ≤
      WeierstrassCoordRing.polarWeight u := by
  have h1 := polarWeight_mul_le (WeierstrassCoordRing.ofBase A B r) u
  have h0 : WeierstrassCoordRing.polarWeight (WeierstrassCoordRing.ofBase A B r) = 0 := by
    classical
    unfold WeierstrassCoordRing.polarWeight WeierstrassCoordRing.ofBase
    simp
  omega

lemma inPolarSectionSpace_C_ofBase_mul {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {H : ℝ}
    (r : R) {f : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hf : InPolarSectionSpace w₀ w H f) :
    InPolarSectionSpace w₀ w H (MvPolynomial.C (WeierstrassCoordRing.ofBase A B r) * f) := by
  intro d hd
  rw [MvPolynomial.coeff_C_mul] at hd ⊢
  have hfd : f.coeff d ≠ 0 := by intro h; apply hd; simp [h]
  have h1 := hf d hfd
  have hw_le : (WeierstrassCoordRing.polarWeight
      (WeierstrassCoordRing.ofBase A B r * f.coeff d) : ℝ) ≤
      (WeierstrassCoordRing.polarWeight (f.coeff d) : ℝ) := by
    exact_mod_cast polarWeight_ofBase_mul_le r (f.coeff d)
  nlinarith

/-- **Required Theorem 1a (Product closure of `S_W(H)`):**
If `f ∈ S_W(H₁)` and `g ∈ S_W(H₂)` (with `0 ≤ w₀`), then `f * g ∈ S_W(H₁ + H₂)`. -/
theorem mul_mem_polarSectionSpace {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {H₁ H₂ : ℝ}
    {f g : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hf : InPolarSectionSpace w₀ w H₁ f) (hg : InPolarSectionSpace w₀ w H₂ g) :
    InPolarSectionSpace w₀ w (H₁ + H₂) (f * g) := by
  intro d hd
  rw [MvPolynomial.coeff_mul] at hd ⊢
  obtain ⟨x, hx, hxne, hpw⟩ := exists_polarWeight_sum_le (Finset.antidiagonal d)
    (fun y => f.coeff y.1 * g.coeff y.2) hd
  have hfx : f.coeff x.1 ≠ 0 := by intro h; apply hxne; simp [h]
  have hgx : g.coeff x.2 ≠ 0 := by intro h; apply hxne; simp [h]
  have h1 := hf x.1 hfx
  have h2 := hg x.2 hgx
  have hpw_mul : (WeierstrassCoordRing.polarWeight
      (∑ y ∈ Finset.antidiagonal d, f.coeff y.1 * g.coeff y.2) : ℝ) ≤
      (WeierstrassCoordRing.polarWeight (f.coeff x.1) : ℝ) +
      (WeierstrassCoordRing.polarWeight (g.coeff x.2) : ℝ) := by
    have hnat : WeierstrassCoordRing.polarWeight
        (∑ y ∈ Finset.antidiagonal d, f.coeff y.1 * g.coeff y.2) ≤
        WeierstrassCoordRing.polarWeight (f.coeff x.1) +
        WeierstrassCoordRing.polarWeight (g.coeff x.2) :=
      le_trans hpw (polarWeight_mul_le (f.coeff x.1) (g.coeff x.2))
    exact_mod_cast hnat
  have hadd : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have hsum_w : ∑ i : Fin m, w i * (d i : ℝ) =
      (∑ i : Fin m, w i * (x.1 i : ℝ)) + (∑ i : Fin m, w i * (x.2 i : ℝ)) := by
    rw [← hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
    ring
  rw [hsum_w]
  nlinarith

/-- **Required Theorem 1b (`Sym^n S_W(R) ⊆ S_W(n * R)`):**
Any product of `n` elements of `S_W(H)` lies in `S_W(n * H)`. -/
theorem prod_mem_polarSectionSpace_mul {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {H : ℝ}
    (n : ℕ) (f : Fin n → MvPolynomial (Fin m) (WeierstrassCoordRing R A B))
    (hf : ∀ k : Fin n, InPolarSectionSpace w₀ w H (f k)) :
    InPolarSectionSpace w₀ w ((n : ℝ) * H) (∏ k : Fin n, f k) := by
  induction n with
  | zero =>
    simpa using inPolarSectionSpace_one (R := R) (A := A) (B := B) (w₀ := w₀) (w := w) le_rfl
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have h1 := ih (fun k => f k.castSucc) (fun k => hf k.castSucc)
    have h2 := hf (Fin.last n)
    have hmul := mul_mem_polarSectionSpace hw₀ h1 h2
    refine inPolarSectionSpace_mono ?_ hmul
    push_cast
    linarith

/-- Any `R`-linear combination of `n`-fold products of elements of `S_W(H)` lies in `S_W(n * H)`. -/
theorem symPow_mem_polarSectionSpace {ι : Type*} (s : Finset ι) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    {w : Fin m → ℝ} {H : ℝ} (n : ℕ)
    (coeff : ι → R)
    (f : ι → Fin n → MvPolynomial (Fin m) (WeierstrassCoordRing R A B))
    (hf : ∀ j ∈ s, ∀ k : Fin n, InPolarSectionSpace w₀ w H (f j k)) :
    InPolarSectionSpace w₀ w ((n : ℝ) * H)
      (∑ j ∈ s, MvPolynomial.C (WeierstrassCoordRing.ofBase A B (coeff j)) *
        ∏ k : Fin n, f j k) := by
  refine inPolarSectionSpace_sum hw₀ fun j hj => ?_
  exact inPolarSectionSpace_C_ofBase_mul hw₀ (coeff j)
    (prod_mem_polarSectionSpace_mul hw₀ n (f j) (hf j hj))

end PolarProductClosure

/-! ### Section 2: Coordinate-Ring Maximal Ideals at Distinct Points of `E° × 𝔸^m` -/

section MaximalIdeals

/-- The affine coordinate ring of `E° × 𝔸^m` over a commutative ring `K`. -/
abbrev EllipticAffineRing (K : Type*) [CommRing K] (A B : K) (m : ℕ) :=
  MvPolynomial (Fin m) (WeierstrassCoordRing K A B)

/-- The complex affine coordinate ring `R_EA` of `E° × 𝔸^m`. -/
abbrev R_EA (A B : ℂ) (m : ℕ) := EllipticAffineRing ℂ A B m

/-- A `K`-rational point `P = (x₀, y₀, c₁, ..., c_m) ∈ E°(K) × 𝔸^m(K)` satisfying the
Weierstrass equation `y₀² = x₀³ + A x₀ + B`. -/
@[ext]
structure AffinePoint (K : Type*) [CommRing K] (A B : K) (m : ℕ) where
  x₀ : K
  y₀ : K
  c : Fin m → K
  onCurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B

variable {K : Type*} [CommRing K] {A B : K} {m : ℕ}

@[simp] lemma ofBase_p (r : K) : (WeierstrassCoordRing.ofBase A B r).p = Polynomial.C r := rfl
@[simp] lemma ofBase_q (r : K) : (WeierstrassCoordRing.ofBase A B r).q = 0 := rfl

/-- Evaluation ring homomorphism `WeierstrassCoordRing K A B →+* K` at `(x₀, y₀)` on the curve. -/
def evalWeierstrass (x₀ y₀ : K) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) :
    WeierstrassCoordRing K A B →+* K where
  toFun u := u.p.eval x₀ + y₀ * u.q.eval x₀
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [WeierstrassCoordRing.mul_p, WeierstrassCoordRing.mul_q,
      Polynomial.eval_add, Polynomial.eval_mul]
    have hcub : (weierstrassCubic A B).eval x₀ = y₀ ^ 2 := by
      simp [weierstrassCubic, hcurve]
    rw [hcub]
    ring

lemma evalWeierstrass_apply (x₀ y₀ : K) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B)
    (u : WeierstrassCoordRing K A B) :
    evalWeierstrass x₀ y₀ hcurve u = u.p.eval x₀ + y₀ * u.q.eval x₀ := rfl

@[simp] lemma evalWeierstrass_ofBase (x₀ y₀ : K) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) (r : K) :
    evalWeierstrass x₀ y₀ hcurve (WeierstrassCoordRing.ofBase A B r) = r := by
  simp [evalWeierstrass, WeierstrassCoordRing.ofBase]

@[simp] lemma evalWeierstrass_xGen (x₀ y₀ : K) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) :
    evalWeierstrass x₀ y₀ hcurve (WeierstrassCoordRing.xGen A B) = x₀ := by
  simp [evalWeierstrass, WeierstrassCoordRing.xGen]

@[simp] lemma evalWeierstrass_yGen (x₀ y₀ : K) (hcurve : y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B) :
    evalWeierstrass x₀ y₀ hcurve (WeierstrassCoordRing.yGen A B) = y₀ := by
  simp [evalWeierstrass, WeierstrassCoordRing.yGen]

/-- Evaluation ring homomorphism `evalPoint P : EllipticAffineRing K A B m →+* K` at a point
`P = (x₀, y₀, c) ∈ E° × 𝔸^m`. -/
def evalPoint (P : AffinePoint K A B m) : EllipticAffineRing K A B m →+* K :=
  MvPolynomial.eval₂Hom (evalWeierstrass P.x₀ P.y₀ P.onCurve) P.c

@[simp] lemma evalPoint_C (P : AffinePoint K A B m) (u : WeierstrassCoordRing K A B) :
    evalPoint P (MvPolynomial.C u) = evalWeierstrass P.x₀ P.y₀ P.onCurve u := by
  simp [evalPoint]

@[simp] lemma evalPoint_C_ofBase (P : AffinePoint K A B m) (r : K) :
    evalPoint P (MvPolynomial.C (WeierstrassCoordRing.ofBase A B r)) = r := by
  simp

@[simp] lemma evalPoint_X (P : AffinePoint K A B m) (i : Fin m) :
    evalPoint P (MvPolynomial.X i) = P.c i := by
  simp [evalPoint]

/-- The maximal ideal `maxIdeal P := ker (evalPoint P)` of regular functions on `E° × 𝔸^m`
vanishing at `P`. -/
def maxIdeal (P : AffinePoint K A B m) : Ideal (EllipticAffineRing K A B m) :=
  RingHom.ker (evalPoint P)

lemma mem_maxIdeal_iff (P : AffinePoint K A B m) (f : EllipticAffineRing K A B m) :
    f ∈ maxIdeal P ↔ evalPoint P f = 0 :=
  Iff.rfl

lemma evalPoint_surjective (P : AffinePoint K A B m) :
    Function.Surjective (evalPoint P) := fun r =>
  ⟨MvPolynomial.C (WeierstrassCoordRing.ofBase A B r), evalPoint_C_ofBase P r⟩

/-- **Required Theorem 2a:** For every point `P ∈ E°(K) × 𝔸^m(K)` over a field `K`,
`maxIdeal P` is a maximal ideal of the coordinate ring `EllipticAffineRing K A B m`. -/
theorem maxIdeal_isMaximal {K : Type*} [Field K] {A B : K} {m : ℕ}
    (P : AffinePoint K A B m) : (maxIdeal P).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let e : (EllipticAffineRing K A B m ⧸ maxIdeal P) ≃+* K :=
    RingHom.quotientKerEquivOfSurjective (evalPoint_surjective P)
  exact e.toMulEquiv.isField (Field.toIsField K)

/-- **Required Theorem 2b (`centreMaximalIdeal_coprime`):**
Whenever `P₁ ≠ P₂` in `E°(K) × 𝔸^m(K)` (either `x₁ ≠ x₂`, `y₁ ≠ y₂`, or `∃ i, c₁ i ≠ c₂ i`),
their maximal ideals are coprime: `IsCoprime (maxIdeal P₁) (maxIdeal P₂)`. -/
theorem centreMaximalIdeal_coprime {K : Type*} [Field K] {A B : K} {m : ℕ}
    {P₁ P₂ : AffinePoint K A B m} (hne : P₁ ≠ P₂) :
    IsCoprime (maxIdeal P₁) (maxIdeal P₂) := by
  have hex : ∃ g ∈ maxIdeal P₁, evalPoint P₂ g ≠ 0 := by
    by_cases hx : P₁.x₀ ≠ P₂.x₀
    · refine ⟨MvPolynomial.C (WeierstrassCoordRing.xGen A B -
          WeierstrassCoordRing.ofBase A B P₁.x₀), ?_, ?_⟩
      · simp [mem_maxIdeal_iff]
      · simp [sub_ne_zero.mpr (Ne.symm hx)]
    · push Not at hx
      by_cases hy : P₁.y₀ ≠ P₂.y₀
      · refine ⟨MvPolynomial.C (WeierstrassCoordRing.yGen A B -
            WeierstrassCoordRing.ofBase A B P₁.y₀), ?_, ?_⟩
        · simp [mem_maxIdeal_iff]
        · simp [sub_ne_zero.mpr (Ne.symm hy)]
      · push Not at hy
        have hc : P₁.c ≠ P₂.c := by
          intro hceq
          exact hne (AffinePoint.ext hx hy hceq)
        have hci : ∃ i : Fin m, P₁.c i ≠ P₂.c i := by
          by_contra hall
          push Not at hall
          exact hc (funext hall)
        rcases hci with ⟨i, hi⟩
        refine ⟨MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P₁.c i)),
          ?_, ?_⟩
        · simp [mem_maxIdeal_iff]
        · simp [sub_ne_zero.mpr (Ne.symm hi)]
  rcases hex with ⟨g, hg1, hg2⟩
  let a : EllipticAffineRing K A B m :=
    MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P₂ g)⁻¹) * g
  let b : EllipticAffineRing K A B m := 1 - a
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨a, Ideal.mul_mem_left _ _ hg1, b, ?_, add_sub_cancel a 1⟩
  rw [mem_maxIdeal_iff]
  simp only [b, a, map_sub, map_one, map_mul, evalPoint_C_ofBase]
  rw [inv_mul_cancel₀ hg2, sub_self]

/-- If `J₁, J₂` are coprime and `J₁ ^ M₁ ≤ I₁`, `J₂ ^ M₂ ≤ I₂`, then `I₁, I₂` are coprime. -/
theorem isCoprime_of_pow_le {R : Type*} [CommRing R] {J₁ J₂ I₁ I₂ : Ideal R}
    (hcop : IsCoprime J₁ J₂) {M₁ M₂ : ℕ} (h₁ : J₁ ^ M₁ ≤ I₁) (h₂ : J₂ ^ M₂ ≤ I₂) :
    IsCoprime I₁ I₂ := by
  have hpow : IsCoprime (J₁ ^ M₁) (J₂ ^ M₂) := (hcop.pow_left).pow_right
  rw [Ideal.isCoprime_iff_exists] at hpow ⊢
  rcases hpow with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, h₁ ha, b, h₂ hb, hab⟩

/-- **Required Theorem 2c:**
For any family of pairwise distinct centres `P : ι → AffinePoint K A B m` and ideals `I λ`
with `(maxIdeal (P λ)) ^ (M λ) ≤ I λ`, the powers `I λ ^ n` are pairwise coprime for all `n`. -/
theorem pairwise_coprime_pow_of_radical_maxIdeal {K : Type*} [Field K] {A B : K} {m : ℕ}
    {ι : Type*} (P : ι → AffinePoint K A B m) (hP : Function.Injective P)
    (I : ι → Ideal (EllipticAffineRing K A B m)) (M : ι → ℕ)
    (hM : ∀ i : ι, (maxIdeal (P i)) ^ (M i) ≤ I i) (n : ℕ) :
    Pairwise fun i j => IsCoprime (I i ^ n) (I j ^ n) := by
  have hcop : Pairwise fun i j => IsCoprime (I i) (I j) := fun i j hij =>
    isCoprime_of_pow_le (centreMaximalIdeal_coprime (hP.ne hij)) (hM i) (hM j)
  exact pairwise_coprime_pow I hcop n

end MaximalIdeals

/-! ### Section 3: Algebraic Local Coordinate Ideal at `P_λ` (`centreWeightedIdeal`) -/

section CentreWeightedIdeal

variable {K : Type*} [CommRing K] {A B : K} {m : ℕ}

/-- The shifted `x`-coordinate `x - x₀` in `EllipticAffineRing K A B m`. -/
def xShift (P : AffinePoint K A B m) : EllipticAffineRing K A B m :=
  MvPolynomial.C (WeierstrassCoordRing.xGen A B - WeierstrassCoordRing.ofBase A B P.x₀)

/-- The shifted `y`-coordinate `y - y₀` in `EllipticAffineRing K A B m`. -/
def yShift (P : AffinePoint K A B m) : EllipticAffineRing K A B m :=
  MvPolynomial.C (WeierstrassCoordRing.yGen A B - WeierstrassCoordRing.ofBase A B P.y₀)

/-- The conjugate factor `y + y₀` in `EllipticAffineRing K A B m`. -/
def yAdd (P : AffinePoint K A B m) : EllipticAffineRing K A B m :=
  MvPolynomial.C (WeierstrassCoordRing.yGen A B + WeierstrassCoordRing.ofBase A B P.y₀)

/-- Evaluation of a univariate polynomial `q ∈ K[T]` at `x - x₀` inside `EllipticAffineRing K A B m`. -/
def polyOfXShift (P : AffinePoint K A B m) (q : Polynomial K) : EllipticAffineRing K A B m :=
  q.eval₂ (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A B)) (xShift P)

/-- The algebraic local affine coordinate `X_i - c_i - g_i(x - x₀)` at `P`. -/
def coordShift (P : AffinePoint K A B m) (g : Fin m → Polynomial K) (i : Fin m) :
    EllipticAffineRing K A B m :=
  MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i)) -
    polyOfXShift P (g i)

@[simp] lemma evalPoint_xShift (P : AffinePoint K A B m) :
    evalPoint P (xShift P) = 0 := by
  simp [xShift]

@[simp] lemma evalPoint_yShift (P : AffinePoint K A B m) :
    evalPoint P (yShift P) = 0 := by
  simp [yShift]

@[simp] lemma evalPoint_yAdd (P : AffinePoint K A B m) :
    evalPoint P (yAdd P) = 2 * P.y₀ := by
  simp [yAdd, two_mul]

lemma evalPoint_polyOfXShift (P : AffinePoint K A B m) (q : Polynomial K) :
    evalPoint P (polyOfXShift P q) = q.eval 0 := by
  unfold polyOfXShift
  rw [Polynomial.hom_eval₂]
  have hcomp : (evalPoint P).comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A B)) =
      RingHom.id K := by
    ext r
    simp
  rw [hcomp, evalPoint_xShift]
  rfl

lemma evalPoint_coordShift (P : AffinePoint K A B m) (g : Fin m → Polynomial K)
    (i : Fin m) (hg : (g i).eval 0 = 0) :
    evalPoint P (coordShift P g i) = 0 := by
  simp [coordShift, evalPoint_polyOfXShift, hg]

lemma polyOfXShift_mem_span_xShift (P : AffinePoint K A B m) (q : Polynomial K)
    (hq : q.eval 0 = 0) :
    polyOfXShift P q ∈ Ideal.span ({xShift P} : Set (EllipticAffineRing K A B m)) := by
  have hdvd : (Polynomial.X - Polynomial.C (0 : K)) ∣ q :=
    Polynomial.dvd_iff_isRoot.mpr hq
  rcases hdvd with ⟨q₁, hq₁⟩
  rw [map_zero, sub_zero] at hq₁
  unfold polyOfXShift
  rw [hq₁, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- **Local-ring redundancy of `(y - y₀)^{d₀}` at non-2-torsion points (`y₀ ≠ 0`):**
In `EllipticAffineRing K A B m`, `(y - y₀) * (y + y₀) = (x - x₀) * (x² + x x₀ + x₀² + A)`, so
`(y - y₀)^{d₀} * (y + y₀)^{d₀} ∈ Ideal.span {(x - x₀)^{d₀}}`. Since `evalPoint P ((y + y₀)^{d₀}) = (2 y₀)^{d₀}`,
the factor `(y + y₀)^{d₀}` is a unit in the local ring `𝒪_P` whenever `2 * y₀ ≠ 0` (in particular
for `K = ℂ` and `y₀ ≠ 0`), so `(y - y₀)^{d₀}` is redundant locally at `P` while globally separating
`P = (x₀, y₀, c)` from the conjugate point `(x₀, -y₀, c)`. -/
theorem yShift_mul_yAdd_eq_xShift_mul (P : AffinePoint K A B m) :
    yShift P * yAdd P =
      xShift P * MvPolynomial.C
        (WeierstrassCoordRing.xGen A B ^ 2 +
          WeierstrassCoordRing.ofBase A B P.x₀ * WeierstrassCoordRing.xGen A B +
          WeierstrassCoordRing.ofBase A B (P.x₀ ^ 2 + A)) := by
  unfold yShift yAdd xShift
  rw [← map_mul, ← map_mul]
  congr 1
  have hy2 := WeierstrassCoordRing.yGen_sq A B
  have hc : WeierstrassCoordRing.ofBase A B (P.y₀ ^ 2) =
      WeierstrassCoordRing.ofBase A B (P.x₀ ^ 3 + A * P.x₀ + B) :=
    congrArg (WeierstrassCoordRing.ofBase A B) P.onCurve
  simp only [map_pow, map_add, map_mul] at hc ⊢
  linear_combination hy2 - hc

theorem yShift_pow_mul_yAdd_pow_mem_span_xShift_pow (P : AffinePoint K A B m) (d₀ : ℕ) :
    yShift P ^ d₀ * yAdd P ^ d₀ ∈
      Ideal.span ({xShift P ^ d₀} : Set (EllipticAffineRing K A B m)) := by
  rw [← mul_pow, yShift_mul_yAdd_eq_xShift_mul, mul_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma evalPoint_yAdd_pow_ne_zero {K : Type*} [Field K] {A B : K} {m : ℕ}
    (P : AffinePoint K A B m) (h2y : (2 : K) * P.y₀ ≠ 0) (d₀ : ℕ) :
    evalPoint P (yAdd P ^ d₀) ≠ 0 := by
  rw [map_pow, evalPoint_yAdd]
  exact pow_ne_zero d₀ h2y

/-- Exact generating set of `maxIdeal P` in `EllipticAffineRing K A B m`:
`maxIdeal P = Ideal.span ({x - x₀, y - y₀} ∪ {X_i - c_i | i : Fin m})`. -/
theorem maxIdeal_eq_span_shifts (P : AffinePoint K A B m) :
    maxIdeal P =
      Ideal.span ({xShift P, yShift P} ∪
        Set.range (fun i : Fin m =>
          MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i)))) := by
  let J : Ideal (EllipticAffineRing K A B m) :=
    Ideal.span ({xShift P, yShift P} ∪
      Set.range (fun i : Fin m =>
        MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i))))
  apply le_antisymm
  · have hmem : ∀ f : EllipticAffineRing K A B m,
        f - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P f)) ∈ J := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C u =>
        rw [evalPoint_C]
        have hp_root : (u.p - Polynomial.C (u.p.eval P.x₀)).eval P.x₀ = 0 := by simp
        have hq_root : (u.q - Polynomial.C (u.q.eval P.x₀)).eval P.x₀ = 0 := by simp
        obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
        obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
        have hu_eq : u - WeierstrassCoordRing.ofBase A B (evalWeierstrass P.x₀ P.y₀ P.onCurve u) =
            (WeierstrassCoordRing.xGen A B - WeierstrassCoordRing.ofBase A B P.x₀) * ⟨p₁, q₁⟩ +
            (WeierstrassCoordRing.yGen A B - WeierstrassCoordRing.ofBase A B P.y₀) *
              WeierstrassCoordRing.ofBase A B (u.q.eval P.x₀) := by
          apply WeierstrassCoordRing.ext
          · simp only [WeierstrassCoordRing.sub_p, WeierstrassCoordRing.add_p,
              WeierstrassCoordRing.mul_p, WeierstrassCoordRing.sub_q,
              WeierstrassCoordRing.xGen, WeierstrassCoordRing.yGen,
              ofBase_p, ofBase_q, evalWeierstrass_apply, map_add, map_mul,
              sub_zero, mul_zero, zero_mul, add_zero, zero_sub, neg_mul]
            linear_combination hp₁
          · simp only [WeierstrassCoordRing.sub_q, WeierstrassCoordRing.add_q,
              WeierstrassCoordRing.mul_q, WeierstrassCoordRing.sub_p,
              WeierstrassCoordRing.xGen, WeierstrassCoordRing.yGen,
              ofBase_p, ofBase_q, sub_zero, mul_zero, zero_mul, add_zero, one_mul]
            linear_combination hq₁
        rw [← map_sub, hu_eq, map_add, map_mul, map_mul]
        have hxJ : xShift P ∈ J := Ideal.subset_span (Or.inl (Set.mem_insert _ _))
        have hyJ : yShift P ∈ J :=
          Ideal.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact J.add_mem (Ideal.mul_mem_right _ _ hxJ) (Ideal.mul_mem_right _ _ hyJ)
      | add f₁ f₂ ih₁ ih₂ =>
        have heq : f₁ + f₂ - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P (f₁ + f₂))) =
            (f₁ - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P f₁))) +
            (f₂ - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P f₂))) := by
          simp only [map_add]
          ring
        rw [heq]
        exact J.add_mem ih₁ ih₂
      | mul_X f i ih =>
        have heq : f * MvPolynomial.X i -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P (f * MvPolynomial.X i))) =
            f * (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i))) +
            (f - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (evalPoint P f))) *
              MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i)) := by
          simp only [map_mul, evalPoint_X]
          ring
        rw [heq]
        have hXi : MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i)) ∈ J :=
          Ideal.subset_span (Or.inr ⟨i, rfl⟩)
        exact J.add_mem (Ideal.mul_mem_left _ _ hXi) (Ideal.mul_mem_right _ _ ih)
    intro f hf
    have h := hmem f
    rw [(mem_maxIdeal_iff P f).mp hf, map_zero, map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
    · simp [mem_maxIdeal_iff]
    · simp [mem_maxIdeal_iff]
    · simp [mem_maxIdeal_iff]

/-- Rewriting `maxIdeal P` in terms of the shifted local coordinates `x - x₀`, `y - y₀`, and
`X_i - c_i - g_i(x - x₀)` whenever `g_i(0) = 0`. -/
theorem maxIdeal_eq_span_coordShifts (P : AffinePoint K A B m) (g : Fin m → Polynomial K)
    (hg : ∀ i, (g i).eval 0 = 0) :
    maxIdeal P = Ideal.span ({xShift P, yShift P} ∪ Set.range (coordShift P g)) := by
  let J := Ideal.span ({xShift P, yShift P} ∪ Set.range (coordShift P g))
  apply le_antisymm
  · rw [maxIdeal_eq_span_shifts P, Ideal.span_le]
    rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inl (Set.mem_insert _ _))
    · exact Ideal.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · dsimp only
      have hdecomp : MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A B (P.c i)) =
          coordShift P g i + polyOfXShift P (g i) := by
        unfold coordShift
        ring
      rw [hdecomp]
      have h1 : coordShift P g i ∈ J := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      have h2 : polyOfXShift P (g i) ∈ J := by
        have hle : Ideal.span ({xShift P} : Set (EllipticAffineRing K A B m)) ≤ J := by
          rw [Ideal.span_le]
          rintro _ rfl
          exact Ideal.subset_span (Or.inl (Set.mem_insert _ _))
        exact hle (polyOfXShift_mem_span_xShift P (g i) (hg i))
      exact J.add_mem h1 h2
  · rw [Ideal.span_le]
    rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
    · simp [mem_maxIdeal_iff]
    · simp [mem_maxIdeal_iff]
    · exact evalPoint_coordShift P g i (hg i)

/-- Pigeonhole bound for powers of a sum of two ideals: if `p + q = n + 1`, then
`(A ⊔ B) ^ n ≤ A ^ p ⊔ B ^ q`. -/
lemma ideal_sup_pow_le_sup_pow {R : Type*} [CommRing R] (A B : Ideal R) :
    ∀ (n p q : ℕ), p + q = n + 1 → (A ⊔ B) ^ n ≤ A ^ p ⊔ B ^ q := by
  intro n
  induction n with
  | zero =>
    intro p q hpq
    cases p with
    | zero => simp
    | succ p' =>
      cases q with
      | zero => simp
      | succ q' => omega
  | succ n ih =>
    intro p q hpq
    cases p with
    | zero => simp
    | succ p' =>
      cases q with
      | zero => simp
      | succ q' =>
        rw [pow_succ', Ideal.sup_mul]
        refine sup_le ?_ ?_
        · calc A * (A ⊔ B) ^ n
              ≤ A * (A ^ p' ⊔ B ^ (q' + 1)) := Ideal.mul_mono_right (ih p' (q' + 1) (by omega))
            _ = A * A ^ p' ⊔ A * B ^ (q' + 1) := Ideal.mul_sup _ _ _
            _ ≤ A ^ (p' + 1) ⊔ B ^ (q' + 1) := by
                rw [pow_succ' A p']
                exact sup_le_sup le_rfl Ideal.mul_le_right
        · calc B * (A ⊔ B) ^ n
              ≤ B * (A ^ (p' + 1) ⊔ B ^ q') := Ideal.mul_mono_right (ih (p' + 1) q' (by omega))
            _ = B * A ^ (p' + 1) ⊔ B * B ^ q' := Ideal.mul_sup _ _ _
            _ ≤ A ^ (p' + 1) ⊔ B ^ (q' + 1) := by
                rw [pow_succ' B q']
                exact sup_le_sup Ideal.mul_le_right le_rfl

/-- Pigeonhole bound for powers of a finitely generated ideal: if `u j ^ d j ∈ I` for all `j ∈ s`,
then `(Ideal.span (u '' s)) ^ ((∑ j ∈ s, d j) + 1) ≤ I`. -/
lemma ideal_span_image_pow_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (u : ι → R) (d : ι → ℕ) (I : Ideal R) (h : ∀ j ∈ s, u j ^ d j ∈ I) :
    (Ideal.span (u '' (s : Set ι))) ^ ((∑ j ∈ s, d j) + 1) ≤ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Ideal.span_union,
      Finset.sum_insert ha]
    have hA : (Ideal.span ({u a} : Set R)) ^ d a ≤ I := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact h a (Finset.mem_insert_self a s)
    have hB : (Ideal.span (u '' (s : Set ι))) ^ ((∑ j ∈ s, d j) + 1) ≤ I :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hstep := ideal_sup_pow_le_sup_pow (Ideal.span ({u a} : Set R))
      (Ideal.span (u '' (s : Set ι))) (d a + ∑ j ∈ s, d j) (d a) ((∑ j ∈ s, d j) + 1) (by omega)
    have hpow : (Ideal.span ({u a} : Set R) ⊔ Ideal.span (u '' (s : Set ι))) ^
        (d a + ∑ j ∈ s, d j + 1) ≤
        (Ideal.span ({u a} : Set R) ⊔ Ideal.span (u '' (s : Set ι))) ^
        (d a + ∑ j ∈ s, d j) :=
      Ideal.pow_le_pow_right (by omega)
    exact (hpow.trans hstep).trans (sup_le hA hB)

/-- **Algebraic local coordinate centre ideal `centreWeightedIdeal`:**
`I_{P} = Ideal.span ({(x - x₀)^{d₀}, (y - y₀)^{d₀}} ∪ {(X_i - c_i - g_i(x - x₀))^{d_i} | i : Fin m})`
in `EllipticAffineRing K A B m`.

As proved in `yShift_pow_mul_yAdd_pow_mem_span_xShift_pow`, the generator `(y - y₀)^{d₀}` is
redundant in the local ring `𝒪_P` whenever `2 * y₀ ≠ 0`, and its inclusion ensures `I_P` cuts
out `P = (x₀, y₀, c)` uniquely on `E° × 𝔸^m` (without vanishing at the conjugate point
`(x₀, -y₀, c)`). -/
def centreWeightedIdeal (P : AffinePoint K A B m) (d₀ : ℕ) (d : Fin m → ℕ)
    (g : Fin m → Polynomial K) : Ideal (EllipticAffineRing K A B m) :=
  Ideal.span ({xShift P ^ d₀, yShift P ^ d₀} ∪
    Set.range (fun i : Fin m => coordShift P g i ^ d i))

/-- Upper containment: `centreWeightedIdeal P d₀ d g ≤ maxIdeal P` whenever all exponents are
positive and `g_i(0) = 0`. -/
theorem centreWeightedIdeal_le_maxIdeal (P : AffinePoint K A B m) (d₀ : ℕ) (hd₀ : 1 ≤ d₀)
    (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i) (g : Fin m → Polynomial K) (hg : ∀ i, (g i).eval 0 = 0) :
    centreWeightedIdeal P d₀ d g ≤ maxIdeal P := by
  unfold centreWeightedIdeal
  rw [Ideal.span_le]
  rintro _ ((rfl | rfl) | ⟨i, rfl⟩)
  · change evalPoint P (xShift P ^ d₀) = 0
    rw [map_pow, evalPoint_xShift, zero_pow (by omega)]
  · change evalPoint P (yShift P ^ d₀) = 0
    rw [map_pow, evalPoint_yShift, zero_pow (by omega)]
  · change evalPoint P (coordShift P g i ^ d i) = 0
    rw [map_pow, evalPoint_coordShift P g i (hg i), zero_pow (by have := hd i; omega)]

/-- Lower containment (explicit radical exponent):
`(maxIdeal P) ^ (2 * d₀ + ∑ i, d i + 1) ≤ centreWeightedIdeal P d₀ d g`. -/
theorem maxIdeal_pow_le_centreWeightedIdeal (P : AffinePoint K A B m) (d₀ : ℕ)
    (d : Fin m → ℕ) (g : Fin m → Polynomial K) (hg : ∀ i, (g i).eval 0 = 0) :
    (maxIdeal P) ^ (2 * d₀ + (∑ i : Fin m, d i) + 1) ≤ centreWeightedIdeal P d₀ d g := by
  rw [maxIdeal_eq_span_coordShifts P g hg]
  let u : Option (Option (Fin m)) → EllipticAffineRing K A B m := fun o =>
    match o with
    | none => xShift P
    | some none => yShift P
    | some (some i) => coordShift P g i
  let e : Option (Option (Fin m)) → ℕ := fun o =>
    match o with
    | none => d₀
    | some none => d₀
    | some (some i) => d i
  have hset : ({xShift P, yShift P} ∪ Set.range (coordShift P g)) =
      u '' (Finset.univ : Finset (Option (Option (Fin m)))) := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Finset.coe_univ, Set.image_univ]
    constructor
    · rintro ((rfl | rfl) | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some none, rfl⟩
      · exact ⟨some (some i), rfl⟩
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl (Or.inl rfl)
      | some o' =>
        cases o' with
        | none => exact Or.inl (Or.inr rfl)
        | some i => exact Or.inr ⟨i, rfl⟩
  have hsum : ∑ o : Option (Option (Fin m)), e o = 2 * d₀ + ∑ i : Fin m, d i := by
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [e]
    omega
  rw [hset, ← hsum]
  refine ideal_span_image_pow_le Finset.univ u e (centreWeightedIdeal P d₀ d g) ?_
  intro o _
  cases o with
  | none =>
    exact Ideal.subset_span (Or.inl (Set.mem_insert _ _))
  | some o' =>
    cases o' with
    | none =>
      exact Ideal.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    | some i =>
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

/-- Pairwise coprimality of `centreWeightedIdeal (P λ) ... ^ n` for pairwise distinct centres
`P_λ ∈ E°(K) × 𝔸^m(K)`. -/
theorem centreWeightedIdeal_pairwise_coprime {K : Type*} [Field K] {A B : K} {m : ℕ}
    {ι : Type*} (P : ι → AffinePoint K A B m) (hP : Function.Injective P)
    (d₀ : ι → ℕ) (d : ι → Fin m → ℕ) (g : ι → Fin m → Polynomial K)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Pairwise fun lam mu =>
      IsCoprime
        (centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam) ^ n)
        (centreWeightedIdeal (P mu) (d₀ mu) (d mu) (g mu) ^ n) :=
  pairwise_coprime_pow_of_radical_maxIdeal P hP
    (fun lam => centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam))
    (fun lam => 2 * d₀ lam + (∑ i : Fin m, d lam i) + 1)
    (fun lam => maxIdeal_pow_le_centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam) (hg lam))
    n

/-- **Required Theorem 3 (Chinese Remainder Surjectivity on `E° × 𝔸^m`):**
For any finite family of pairwise distinct centres `P : ι → AffinePoint K A B m`, the coordinate
ring `EllipticAffineRing K A B m` (and in particular `R_EA A B m` over `ℂ`) surjects onto
`Π λ, EllipticAffineRing K A B m ⧸ (centreWeightedIdeal (P λ) ... ^ n)` for all `n : ℕ`. -/
theorem centreWeightedIdeal_piQuotient_pow_surjective {K : Type*} [Field K] {A B : K} {m : ℕ}
    {ι : Type*} [Fintype ι] (P : ι → AffinePoint K A B m) (hP : Function.Injective P)
    (d₀ : ι → ℕ) (d : ι → Fin m → ℕ) (g : ι → Fin m → Polynomial K)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Function.Surjective (fun r : EllipticAffineRing K A B m =>
      fun lam : ι =>
        Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam) ^ n) r) := by
  have hcop : Pairwise fun lam mu =>
      IsCoprime
        (centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam))
        (centreWeightedIdeal (P mu) (d₀ mu) (d mu) (g mu)) := by
    have h1 := centreWeightedIdeal_pairwise_coprime P hP d₀ d g hg 1
    simpa only [pow_one] using h1
  exact piQuotient_pow_surjective
    (fun lam => centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam)) hcop n

/-- Complex specialization of `centreWeightedIdeal_piQuotient_pow_surjective` for `R_EA A B m`. -/
theorem R_EA_surjects_piQuotient_centreWeightedIdeal_pow {A B : ℂ} {m : ℕ}
    {ι : Type*} [Fintype ι] (P : ι → AffinePoint ℂ A B m) (hP : Function.Injective P)
    (d₀ : ι → ℕ) (d : ι → Fin m → ℕ) (g : ι → Fin m → Polynomial ℂ)
    (hg : ∀ lam i, (g lam i).eval 0 = 0) (n : ℕ) :
    Function.Surjective (fun r : R_EA A B m =>
      fun lam : ι =>
        Ideal.Quotient.mk (centreWeightedIdeal (P lam) (d₀ lam) (d lam) (g lam) ^ n) r) :=
  centreWeightedIdeal_piQuotient_pow_surjective P hP d₀ d g hg n

end CentreWeightedIdeal

end EllipticLog.ProjectiveEmbedding
