import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Invariant Holomorphic Frame and Signed Polar Weight Bound (Sections 4.1–4.2)

This module formalizes Sections 4.1–4.2 of *Irrationality Exponents of Real Elliptic Logarithms*:
- **Lemma 4.1 (core polar basis count)**: For every `D : ℕ`, the number of pairs
  `(a₀, b) ∈ ℕ × Fin 2` satisfying `2 * a₀ + 3 * b.val ≤ D` equals `1` if `D = 0` and `D` if
  `D ≥ 1`.
- **Coordinate ring `R[x, y] / (y² - x³ - A x - B)`**: Represented uniquely by pairs
  `(p, q) ∈ Polynomial R × Polynomial R` encoding `p(x) + y * q(x)`, with commutative ring
  structure and the Weierstrass relation `y² = x³ + A x + B`.
- **Invariant derivation `δ`**: Defined by
  `δ(p, q) = ((3 x² + A) q + 2 (x³ + A x + B) q', 2 p')`, satisfying `δ(x) = 2 y`,
  `δ(y) = 3 x² + A`, the Leibniz rule `δ(u * v) = δ(u) * v + u * δ(v)`, and the polar weight
  bound `polarWeight (δ u) ≤ polarWeight u + 1`.
- **Proposition 4.2(b) (commuting frame and signed polar weight bound)**: On
  `MvPolynomial (Fin m) (WeierstrassCoordRing R A B)`, the global frame
  `D_0 = δ + ∑ᵢ ∂_{Xᵢ}`, `D_i = ∂_{Xᵢ}` commutes pairwise (`[D_a, D_b] = 0`) and satisfies
  the signed polar weight bound
  `D^γ P ∈ S_W(N + w₀ γ₀ - ∑ᵢ wᵢ γᵢ) ⊆ S_W(N + (w₀ / v₀) cost_V(γ))`.
-/

namespace EllipticLog.InvariantFrame

open Polynomial

/-! ### Section 4.1: Polar Basis Count (Lemma 4.1 core) -/

/-- The finite set of elliptic polar monomial exponents `(a₀, b) ∈ ℕ × Fin 2` with
`2 * a₀ + 3 * b.val ≤ D`. -/
def polarBasisFinset (D : ℕ) : Finset (ℕ × Fin 2) :=
  (Finset.range (D + 1) ×ˢ Finset.univ).filter (fun p => 2 * p.1 + 3 * p.2.val ≤ D)

lemma mem_polarBasisFinset {D : ℕ} {p : ℕ × Fin 2} :
    p ∈ polarBasisFinset D ↔ 2 * p.1 + 3 * p.2.val ≤ D := by
  simp only [polarBasisFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro h
  omega

/-- **Lemma 4.1 (core count):** For every `D : ℕ`, the cardinality of
`{(a₀, b) ∈ ℕ × Fin 2 | 2 * a₀ + 3 * b.val ≤ D}` equals `1` if `D = 0` and `D` if `D ≥ 1`. -/
theorem card_polarBasisFinset (D : ℕ) :
    (polarBasisFinset D).card = if D = 0 then 1 else D := by
  let S0 : Finset (ℕ × Fin 2) := (polarBasisFinset D).filter (fun p => p.2 = 0)
  let S1 : Finset (ℕ × Fin 2) := (polarBasisFinset D).filter (fun p => p.2 = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    have h0 : p.2 = 0 := (Finset.mem_filter.mp hp0).2
    have h1 : p.2 = 1 := (Finset.mem_filter.mp hp1).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : S0 ∪ S1 = polarBasisFinset D := by
    ext ⟨a, b⟩
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      fin_cases b
      · left; exact ⟨h, rfl⟩
      · right; exact ⟨h, rfl⟩
  have hcard : (polarBasisFinset D).card = S0.card + S1.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS0 : S0 = (Finset.range (D / 2 + 1)).map
      ⟨fun a => (a, (0 : Fin 2)), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨a, b⟩
    simp only [S0, Finset.mem_filter, mem_polarBasisFinset, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨a, by simp at h; omega, rfl⟩
    · rintro ⟨a', ha', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨by simp; omega, rfl⟩
  have hS0_card : S0.card = D / 2 + 1 := by
    rw [hS0, Finset.card_map, Finset.card_range]
  have hS1_card : S1.card = if D < 3 then 0 else (D - 3) / 2 + 1 := by
    split_ifs with hD
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨a, b⟩ h
      simp only [S1, Finset.mem_filter, mem_polarBasisFinset] at h
      rcases h with ⟨hle, rfl⟩
      simp at hle
      omega
    · have hS1 : S1 = (Finset.range ((D - 3) / 2 + 1)).map
          ⟨fun a => (a, (1 : Fin 2)), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨a, b⟩
        simp only [S1, Finset.mem_filter, mem_polarBasisFinset, Finset.mem_map, Finset.mem_range]
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨a, by simp at h; omega, rfl⟩
        · rintro ⟨a', ha', heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨by simp; omega, rfl⟩
      rw [hS1, Finset.card_map, Finset.card_range]
  rw [hcard, hS0_card, hS1_card]
  split_ifs <;> omega

/-! ### Section 4.2: Coordinate Ring `R[x, y] / (y² - x³ - A x - B)` and Invariant Derivation `δ` -/

noncomputable section CoordRing

variable {R : Type*} [CommRing R]

/-- The cubic Weierstrass polynomial `f(x) = x³ + A x + B ∈ R[x]`. -/
def weierstrassCubic (A B : R) : Polynomial R :=
  X ^ 3 + C A * X + C B

/-- The derivative `f'(x) = 3 x² + A ∈ R[x]` of the Weierstrass cubic. -/
def weierstrassCubicDeriv (A : R) : Polynomial R :=
  C (3 : R) * X ^ 2 + C A

lemma derivative_weierstrassCubic (A B : R) :
    Polynomial.derivative (weierstrassCubic A B) = weierstrassCubicDeriv A := by
  simp only [weierstrassCubic, weierstrassCubicDeriv, derivative_add, derivative_pow, derivative_X,
    derivative_mul, derivative_C, Nat.cast_ofNat, mul_one, zero_mul, zero_add, add_zero]

lemma natDegree_weierstrassCubic_le (A B : R) :
    (weierstrassCubic A B).natDegree ≤ 3 := by
  unfold weierstrassCubic
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans natDegree_pow_le (by have := natDegree_X_le (R := R); omega)
  · exact le_trans natDegree_mul_le (by have := natDegree_X_le (R := R); simp; omega)

lemma natDegree_weierstrassCubicDeriv_le (A : R) :
    (weierstrassCubicDeriv A).natDegree ≤ 2 := by
  unfold weierstrassCubicDeriv
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans natDegree_mul_le ?_
  have h1 : (C (3 : R)).natDegree = 0 := natDegree_C _
  have h2 : (X ^ 2 : Polynomial R).natDegree ≤ 2 :=
    le_trans natDegree_pow_le (by have := natDegree_X_le (R := R); omega)
  omega

/-- Elements of the affine coordinate ring `R[x, y] / (y² - x³ - A x - B)` represented uniquely
as pairs `(p, q) ∈ R[x] × R[x]` corresponding to `p(x) + y * q(x)`. -/
@[ext]
structure WeierstrassCoordRing (R : Type*) [CommRing R] (A B : R) where
  p : Polynomial R
  q : Polynomial R

namespace WeierstrassCoordRing

variable {A B : R}

instance : Zero (WeierstrassCoordRing R A B) := ⟨⟨0, 0⟩⟩
instance : One (WeierstrassCoordRing R A B) := ⟨⟨1, 0⟩⟩
instance : Add (WeierstrassCoordRing R A B) := ⟨fun u v => ⟨u.p + v.p, u.q + v.q⟩⟩
instance : Neg (WeierstrassCoordRing R A B) := ⟨fun u => ⟨-u.p, -u.q⟩⟩
instance : Sub (WeierstrassCoordRing R A B) := ⟨fun u v => ⟨u.p - v.p, u.q - v.q⟩⟩

instance : Mul (WeierstrassCoordRing R A B) :=
  ⟨fun u v => ⟨u.p * v.p + weierstrassCubic A B * u.q * v.q, u.p * v.q + u.q * v.p⟩⟩

@[simp] lemma zero_p : (0 : WeierstrassCoordRing R A B).p = 0 := rfl
@[simp] lemma zero_q : (0 : WeierstrassCoordRing R A B).q = 0 := rfl
@[simp] lemma one_p : (1 : WeierstrassCoordRing R A B).p = 1 := rfl
@[simp] lemma one_q : (1 : WeierstrassCoordRing R A B).q = 0 := rfl
@[simp] lemma add_p (u v : WeierstrassCoordRing R A B) : (u + v).p = u.p + v.p := rfl
@[simp] lemma add_q (u v : WeierstrassCoordRing R A B) : (u + v).q = u.q + v.q := rfl
@[simp] lemma neg_p (u : WeierstrassCoordRing R A B) : (-u).p = -u.p := rfl
@[simp] lemma neg_q (u : WeierstrassCoordRing R A B) : (-u).q = -u.q := rfl
@[simp] lemma sub_p (u v : WeierstrassCoordRing R A B) : (u - v).p = u.p - v.p := rfl
@[simp] lemma sub_q (u v : WeierstrassCoordRing R A B) : (u - v).q = u.q - v.q := rfl
@[simp] lemma mul_p (u v : WeierstrassCoordRing R A B) :
    (u * v).p = u.p * v.p + weierstrassCubic A B * u.q * v.q := rfl
@[simp] lemma mul_q (u v : WeierstrassCoordRing R A B) :
    (u * v).q = u.p * v.q + u.q * v.p := rfl

instance : CommRing (WeierstrassCoordRing R A B) where
  add_assoc u v w := by apply WeierstrassCoordRing.ext <;> simp [add_assoc]
  zero_add u := by apply WeierstrassCoordRing.ext <;> simp
  add_zero u := by apply WeierstrassCoordRing.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply WeierstrassCoordRing.ext <;> simp
  add_comm u v := by apply WeierstrassCoordRing.ext <;> simp [add_comm]
  left_distrib u v w := by apply WeierstrassCoordRing.ext <;> simp <;> ring
  right_distrib u v w := by apply WeierstrassCoordRing.ext <;> simp <;> ring
  zero_mul u := by apply WeierstrassCoordRing.ext <;> simp
  mul_zero u := by apply WeierstrassCoordRing.ext <;> simp
  mul_assoc u v w := by apply WeierstrassCoordRing.ext <;> simp <;> ring
  one_mul u := by apply WeierstrassCoordRing.ext <;> simp
  mul_one u := by apply WeierstrassCoordRing.ext <;> simp
  mul_comm u v := by apply WeierstrassCoordRing.ext <;> simp <;> ring

@[simp] lemma natCast_p (n : ℕ) : ((n : WeierstrassCoordRing R A B)).p = (n : Polynomial R) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp] lemma natCast_q (n : ℕ) : ((n : WeierstrassCoordRing R A B)).q = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Canonical ring homomorphism `R →+* R[x, y] / (y² - x³ - A x - B)`. -/
def ofBase (A B : R) : R →+* WeierstrassCoordRing R A B where
  toFun r := ⟨C r, 0⟩
  map_one' := by apply WeierstrassCoordRing.ext <;> simp
  map_mul' r s := by apply WeierstrassCoordRing.ext <;> simp
  map_zero' := by apply WeierstrassCoordRing.ext <;> simp
  map_add' r s := by apply WeierstrassCoordRing.ext <;> simp

/-- The coordinate generator `x = (X, 0)`. -/
def xGen (A B : R) : WeierstrassCoordRing R A B := ⟨X, 0⟩

/-- The coordinate generator `y = (0, 1)`. -/
def yGen (A B : R) : WeierstrassCoordRing R A B := ⟨0, 1⟩

/-- The Weierstrass relation `y² = x³ + A x + B` holds in `WeierstrassCoordRing R A B`. -/
theorem yGen_sq (A B : R) :
    yGen A B ^ 2 = xGen A B ^ 3 + ofBase A B A * xGen A B + ofBase A B B := by
  apply WeierstrassCoordRing.ext
  · simp [pow_succ, xGen, yGen, ofBase, weierstrassCubic]
  · simp [pow_succ, xGen, yGen, ofBase]

/-- The invariant derivation `δ` on `R[x, y] / (y² - x³ - A x - B)` dual to `dx / (2y)`:
`δ(p(x) + y q(x)) = ((3x² + A) q(x) + 2(x³ + Ax + B) q'(x)) + y (2 p'(x))`. -/
def delta (u : WeierstrassCoordRing R A B) : WeierstrassCoordRing R A B :=
  ⟨weierstrassCubicDeriv A * u.q + 2 * weierstrassCubic A B * Polynomial.derivative u.q,
   2 * Polynomial.derivative u.p⟩

@[simp] lemma delta_p (u : WeierstrassCoordRing R A B) :
    (delta u).p =
      weierstrassCubicDeriv A * u.q + 2 * weierstrassCubic A B * Polynomial.derivative u.q := rfl

@[simp] lemma delta_q (u : WeierstrassCoordRing R A B) :
    (delta u).q = 2 * Polynomial.derivative u.p := rfl

@[simp] lemma delta_zero : delta (0 : WeierstrassCoordRing R A B) = 0 := by
  apply WeierstrassCoordRing.ext <;> simp

@[simp] lemma delta_one : delta (1 : WeierstrassCoordRing R A B) = 0 := by
  apply WeierstrassCoordRing.ext <;> simp

lemma delta_add (u v : WeierstrassCoordRing R A B) : delta (u + v) = delta u + delta v := by
  apply WeierstrassCoordRing.ext <;> simp [derivative_add] <;> ring

lemma delta_neg (u : WeierstrassCoordRing R A B) : delta (-u) = -delta u := by
  apply WeierstrassCoordRing.ext
  · simp [derivative_neg]; ring
  · simp [derivative_neg]

lemma delta_sub (u v : WeierstrassCoordRing R A B) : delta (u - v) = delta u - delta v := by
  apply WeierstrassCoordRing.ext <;> simp [derivative_sub] <;> ring

/-- Action of `δ` on the generator `x`: `δ(x) = 2 y`. -/
theorem delta_xGen (A B : R) : delta (xGen A B) = 2 * yGen A B := by
  have h2p : ((2 : WeierstrassCoordRing R A B)).p = (2 : Polynomial R) := by
    simpa using natCast_p (R := R) (A := A) (B := B) 2
  have h2q : ((2 : WeierstrassCoordRing R A B)).q = 0 := by
    simpa using natCast_q (R := R) (A := A) (B := B) 2
  apply WeierstrassCoordRing.ext
  · simp [xGen, yGen, h2q]
  · simp [xGen, yGen, h2p]

/-- Action of `δ` on the generator `y`: `δ(y) = 3 x² + A`. -/
theorem delta_yGen (A B : R) :
    delta (yGen A B) = 3 * xGen A B ^ 2 + ofBase A B A := by
  have h3p : ((3 : WeierstrassCoordRing R A B)).p = (3 : Polynomial R) := by
    simpa using natCast_p (R := R) (A := A) (B := B) 3
  have h3q : ((3 : WeierstrassCoordRing R A B)).q = 0 := by
    simpa using natCast_q (R := R) (A := A) (B := B) 3
  apply WeierstrassCoordRing.ext
  · simp [xGen, yGen, ofBase, weierstrassCubicDeriv, pow_two, h3p, map_ofNat]
  · simp [xGen, yGen, ofBase, pow_two, h3q]

/-- **Leibniz rule for `δ`:** `δ` is a ring derivation on `WeierstrassCoordRing R A B`. -/
theorem delta_mul (u v : WeierstrassCoordRing R A B) :
    delta (u * v) = delta u * v + u * delta v := by
  apply WeierstrassCoordRing.ext
  · simp only [delta_p, mul_p, mul_q, delta_q, add_p, derivative_add, derivative_mul]
    ring
  · simp only [delta_q, mul_p, mul_q, delta_p, add_q, derivative_add, derivative_mul,
      derivative_weierstrassCubic]
    ring

lemma delta_ofBase (r : R) : delta (ofBase A B r) = 0 := by
  apply WeierstrassCoordRing.ext <;> simp [ofBase]

lemma delta_ofBase_mul (r : R) (u : WeierstrassCoordRing R A B) :
    delta (ofBase A B r * u) = ofBase A B r * delta u := by
  rw [delta_mul, delta_ofBase, zero_mul, zero_add]

lemma delta_natCast_mul (n : ℕ) (u : WeierstrassCoordRing R A B) :
    delta ((n : WeierstrassCoordRing R A B) * u) = (n : WeierstrassCoordRing R A B) * delta u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, delta_add, ih, add_mul, one_mul]

/-- The polar weight (pole order bound at `O`) of `p(x) + y q(x)`:
`max (2 * deg p) (if q = 0 then 0 else 2 * deg q + 3)`. -/
def polarWeight (u : WeierstrassCoordRing R A B) : ℕ :=
  open Classical in
  max (2 * u.p.natDegree) (if u.q = 0 then 0 else 2 * u.q.natDegree + 3)

@[simp] lemma polarWeight_zero : polarWeight (0 : WeierstrassCoordRing R A B) = 0 := by
  simp [polarWeight]

lemma polarWeight_add_le (u v : WeierstrassCoordRing R A B) :
    polarWeight (u + v) ≤ max (polarWeight u) (polarWeight v) := by
  classical
  unfold polarWeight
  refine max_le ?_ ?_
  · simp only [add_p]
    have hdeg : (u.p + v.p).natDegree ≤ max u.p.natDegree v.p.natDegree := natDegree_add_le _ _
    omega
  · by_cases huv : u.q + v.q = 0
    · simp [huv]
    · simp only [add_q, huv, ↓reduceIte]
      by_cases hu : u.q = 0
      · have hv : v.q ≠ 0 := by intro hv; apply huv; simp [hu, hv]
        simp only [hu, ↓reduceIte, hv, zero_add]
        omega
      · by_cases hv : v.q = 0
        · simp only [hu, ↓reduceIte, hv, add_zero]
          omega
        · simp only [hu, hv, ↓reduceIte]
          have hdeg : (u.q + v.q).natDegree ≤ max u.q.natDegree v.q.natDegree :=
            natDegree_add_le _ _
          omega

lemma polarWeight_natCast_mul_le (n : ℕ) (u : WeierstrassCoordRing R A B) :
    polarWeight ((n : WeierstrassCoordRing R A B) * u) ≤ polarWeight u := by
  classical
  unfold polarWeight
  refine max_le ?_ ?_
  · have hp : ((n : WeierstrassCoordRing R A B) * u).p = (n : Polynomial R) * u.p := by
      simp
    rw [hp]
    have hdeg : ((n : Polynomial R) * u.p).natDegree ≤ u.p.natDegree := by
      refine le_trans natDegree_mul_le ?_
      have hn : (n : Polynomial R).natDegree = 0 := by
        rw [← Polynomial.C_eq_natCast]
        exact natDegree_C _
      omega
    omega
  · have hq : ((n : WeierstrassCoordRing R A B) * u).q = (n : Polynomial R) * u.q := by
      simp
    rw [hq]
    by_cases hnq : (n : Polynomial R) * u.q = 0
    · simp [hnq]
    · have huq : u.q ≠ 0 := by intro h; apply hnq; simp [h]
      simp only [hnq, huq, ↓reduceIte]
      have hdeg : ((n : Polynomial R) * u.q).natDegree ≤ u.q.natDegree := by
        refine le_trans natDegree_mul_le ?_
        have hn : (n : Polynomial R).natDegree = 0 := by
          rw [← Polynomial.C_eq_natCast]
          exact natDegree_C _
        omega
      omega

/-- **Polar weight bound for `δ`:** Applying `δ` increases the polar weight by at most `1`. -/
theorem polarWeight_delta_le (u : WeierstrassCoordRing R A B) :
    polarWeight (delta u) ≤ polarWeight u + 1 := by
  classical
  unfold polarWeight
  refine max_le ?_ ?_
  · -- p-component of `δ u`: `(3x² + A) q + 2 (x³ + Ax + B) q'`
    simp only [delta_p]
    by_cases hq : u.q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      have h1 : (weierstrassCubicDeriv A * u.q).natDegree ≤ u.q.natDegree + 2 := by
        refine le_trans natDegree_mul_le ?_
        have := natDegree_weierstrassCubicDeriv_le A
        omega
      have h2 : (2 * weierstrassCubic A B * Polynomial.derivative u.q).natDegree ≤
          u.q.natDegree + 2 := by
        by_cases hqd : Polynomial.derivative u.q = 0
        · simp [hqd]
        · have hpos : 1 ≤ u.q.natDegree := by
            by_contra hlt
            have h0 : u.q.natDegree = 0 := by omega
            have : Polynomial.derivative u.q = 0 := by
              rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
            exact hqd this
          have hd : (Polynomial.derivative u.q).natDegree ≤ u.q.natDegree - 1 :=
            natDegree_derivative_le u.q
          have h2f : (2 * weierstrassCubic A B).natDegree ≤ 3 := by
            refine le_trans natDegree_mul_le ?_
            have htwo : (2 : Polynomial R).natDegree = 0 := by
              rw [show (2 : Polynomial R) = C 2 by rw [map_ofNat]]
              exact natDegree_C _
            have := natDegree_weierstrassCubic_le A B
            omega
          refine le_trans natDegree_mul_le ?_
          omega
      have hsum : (weierstrassCubicDeriv A * u.q +
          2 * weierstrassCubic A B * Polynomial.derivative u.q).natDegree ≤ u.q.natDegree + 2 :=
        le_trans (natDegree_add_le _ _) (max_le h1 h2)
      omega
  · -- q-component of `δ u`: `2 p'`
    simp only [delta_q]
    by_cases h2p : (2 : Polynomial R) * Polynomial.derivative u.p = 0
    · simp [h2p]
    · simp only [h2p, ↓reduceIte]
      have hpd : Polynomial.derivative u.p ≠ 0 := by
        intro h; apply h2p; simp [h]
      have hpos : 1 ≤ u.p.natDegree := by
        by_contra hlt
        have h0 : u.p.natDegree = 0 := by omega
        have : Polynomial.derivative u.p = 0 := by
          rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
        exact hpd this
      have hdeg : ((2 : Polynomial R) * Polynomial.derivative u.p).natDegree ≤
          u.p.natDegree - 1 := by
        refine le_trans natDegree_mul_le ?_
        have htwo : (2 : Polynomial R).natDegree = 0 := by
          rw [show (2 : Polynomial R) = C 2 by rw [map_ofNat]]
          exact natDegree_C _
        have hd : (Polynomial.derivative u.p).natDegree ≤ u.p.natDegree - 1 :=
          natDegree_derivative_le u.p
        omega
      omega

end WeierstrassCoordRing

end CoordRing

/-! ### Section 4.2: Commuting Frame `D_0, D_1, ..., D_m` and Signed Polar Weight Bound -/

noncomputable section CommutingFrame

variable {R : Type*} [CommRing R] {A B : R} {m : ℕ}

lemma mvPoly_coeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) (d : Fin m →₀ ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [AddMonoidAlgebra.coeff_add]

/-- Coefficientwise action of the invariant derivation `δ` on
`MvPolynomial (Fin m) (WeierstrassCoordRing R A B)`. -/
def deltaCoeff (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (WeierstrassCoordRing.delta (P.coeff d))

@[simp] lemma coeff_deltaCoeff (d : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    (deltaCoeff P).coeff d =
      WeierstrassCoordRing.delta (P.coeff d) := by
  classical
  unfold deltaCoeff
  rw [mvPoly_coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      simp [hbd]
    · intro h; exact absurd hd h
  · have hzero : P.coeff d = 0 := by
      rwa [MvPolynomial.notMem_support_iff] at hd
    rw [hzero, WeierstrassCoordRing.delta_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b ≠ d := fun h => hd (h ▸ hb)
    simp [hbd]

lemma deltaCoeff_add (P Q : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    deltaCoeff (P + Q) = deltaCoeff P + deltaCoeff Q := by
  apply MvPolynomial.ext
  intro d
  simp [WeierstrassCoordRing.delta_add]

/-- The partial derivative `D_i = ∂/∂X_i` (`1 ≤ i ≤ m`, indexed by `Fin m`). -/
def frameDPos (i : Fin m)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  MvPolynomial.pderiv i P

/-- The diagonal invariant frame vector field `D_0 = δ + ∑_{i=1}^m ∂/∂X_i`. -/
def frameD0 (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  deltaCoeff P + ∑ i : Fin m, MvPolynomial.pderiv i P

/-- The global commuting frame `(D_0, D_1, ..., D_m)` indexed by `Fin (m + 1)`. -/
def frameD (a : Fin (m + 1)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) →
      MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  Fin.cases frameD0 frameDPos a

@[simp] lemma frameD_zero (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    frameD 0 P = frameD0 P := rfl

@[simp] lemma frameD_succ (i : Fin m) (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    frameD i.succ P = MvPolynomial.pderiv i P := rfl

lemma coeff_pderiv_eq (i : Fin m) (d : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    (MvPolynomial.pderiv i P).coeff d =
      ((d i + 1 : ℕ) : WeierstrassCoordRing R A B) *
        P.coeff (d + Finsupp.single i (1 : ℕ)) := by
  rw [MvPolynomial.coeff_pderiv, mul_comm]
  push_cast
  rfl

lemma deltaCoeff_pderiv_comm (i : Fin m)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    deltaCoeff (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (deltaCoeff P) := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_deltaCoeff, coeff_pderiv_eq, WeierstrassCoordRing.delta_natCast_mul]

lemma pderiv_pderiv_comm (i j : Fin m)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_pderiv_eq]
  have hadd : d + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
      d + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) := by
    rw [add_assoc, add_comm (Finsupp.single i (1 : ℕ)), ← add_assoc]
  rw [hadd]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (d + Finsupp.single i (1 : ℕ)) j = d j := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (d + Finsupp.single j (1 : ℕ)) i = d i := by
      simp [Finsupp.single_eq_of_ne hij]
    rw [h1, h2]
    ring

lemma frameD0_pderiv_comm (i : Fin m)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    frameD0 (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (frameD0 P) := by
  apply MvPolynomial.ext
  intro d
  unfold frameD0
  rw [coeff_pderiv_eq]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, mvPoly_coeff_sum,
    mul_add, Finset.mul_sum]
  congr 1
  · rw [deltaCoeff_pderiv_comm, coeff_pderiv_eq]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_pderiv_comm j i P, coeff_pderiv_eq]

/-- **Commutativity of the invariant frame (`[D_a, D_b] = 0`):**
All operators `D_0, D_1, ..., D_m` commute pairwise on
`MvPolynomial (Fin m) (WeierstrassCoordRing R A B)`. -/
theorem frameD_comm (a b : Fin (m + 1))
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    frameD a (frameD b P) = frameD b (frameD a P) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact frameD0_pderiv_comm j P
  · refine Fin.cases ?_ (fun j => ?_) b
    · exact (frameD0_pderiv_comm i P).symm
    · exact pderiv_pderiv_comm i j P

/-- Iterated application of the partial derivatives `∏_{i} (∂/∂X_i)^{α_i}`. -/
def pderivIter (α : Fin m → ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  (List.finRange m).foldr (fun i acc => (MvPolynomial.pderiv i)^[α i] acc) P

/-- Multi-index differential operator `D^γ = D_0^{γ_0} D_1^{γ_1} ⋯ D_m^{γ_m}`. -/
def frameIter (γ : Fin (m + 1) → ℕ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) :
    MvPolynomial (Fin m) (WeierstrassCoordRing R A B) :=
  (frameD0^[γ 0]) (pderivIter (fun i => γ i.succ) P)

/-- Membership in the elliptic polar section space `S_W(N)`: every nonzero monomial `c · X^d`
has weighted polar degree `w₀ * polarWeight c + ∑ᵢ wᵢ dᵢ ≤ N`. -/
def InPolarSectionSpace (w₀ : ℝ) (w : Fin m → ℝ) (N : ℝ)
    (P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) : Prop :=
  ∀ d : Fin m →₀ ℕ, P.coeff d ≠ 0 →
    w₀ * (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ) +
      ∑ i : Fin m, w i * (d i : ℝ) ≤ N

lemma inPolarSectionSpace_mono {w₀ : ℝ} {w : Fin m → ℝ} {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N₁ P) :
    InPolarSectionSpace w₀ w N₂ P :=
  fun d hd => le_trans (hP d hd) hN

lemma inPolarSectionSpace_zero (w₀ : ℝ) (w : Fin m → ℝ) (N : ℝ) :
    InPolarSectionSpace w₀ w N (0 : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)) := by
  intro d hd
  simp at hd

lemma inPolarSectionSpace_add {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {N : ℝ}
    {P Q : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) (hQ : InPolarSectionSpace w₀ w N Q) :
    InPolarSectionSpace w₀ w N (P + Q) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at hd ⊢
  have hw_le : (WeierstrassCoordRing.polarWeight (P.coeff d + Q.coeff d) : ℝ) ≤
      max (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ)
          (WeierstrassCoordRing.polarWeight (Q.coeff d) : ℝ) := by
    exact_mod_cast WeierstrassCoordRing.polarWeight_add_le _ _
  by_cases hPd : P.coeff d = 0
  · have hQd : Q.coeff d ≠ 0 := by intro h; apply hd; simp [hPd, h]
    simpa [hPd] using hQ d hQd
  · by_cases hQd : Q.coeff d = 0
    · simpa [hQd] using hP d hPd
    · have h1 := hP d hPd
      have h2 := hQ d hQd
      rcases le_total
          (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ)
          (WeierstrassCoordRing.polarWeight (Q.coeff d) : ℝ) with hle | hle
      · rw [max_eq_right hle] at hw_le
        nlinarith
      · rw [max_eq_left hle] at hw_le
        nlinarith

lemma inPolarSectionSpace_sum {ι : Type*} {s : Finset ι} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    {w : Fin m → ℝ} {N : ℝ}
    {f : ι → MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hf : ∀ i ∈ s, InPolarSectionSpace w₀ w N (f i)) :
    InPolarSectionSpace w₀ w N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inPolarSectionSpace_zero w₀ w N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inPolarSectionSpace_add hw₀ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inPolarSectionSpace_deltaCoeff {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {N : ℝ}
    {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) :
    InPolarSectionSpace w₀ w (N + w₀) (deltaCoeff P) := by
  intro d hd
  rw [coeff_deltaCoeff] at hd ⊢
  have hPd : P.coeff d ≠ 0 := by
    intro h; apply hd; simp [h]
  have h1 := hP d hPd
  have hw_le : (WeierstrassCoordRing.polarWeight
      (WeierstrassCoordRing.delta (P.coeff d)) : ℝ) ≤
      (WeierstrassCoordRing.polarWeight (P.coeff d) : ℝ) + 1 := by
    exact_mod_cast WeierstrassCoordRing.polarWeight_delta_le (P.coeff d)
  nlinarith

lemma inPolarSectionSpace_pderiv {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ} {N : ℝ}
    (i : Fin m) {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) :
    InPolarSectionSpace w₀ w (N - w i) (MvPolynomial.pderiv i P) := by
  intro d hd
  rw [coeff_pderiv_eq] at hd ⊢
  have hPd : P.coeff (d + Finsupp.single i (1 : ℕ)) ≠ 0 := by
    intro h; apply hd; simp [h]
  have h1 := hP (d + Finsupp.single i (1 : ℕ)) hPd
  have hw_le : (WeierstrassCoordRing.polarWeight
      (((d i + 1 : ℕ) : WeierstrassCoordRing R A B) *
        P.coeff (d + Finsupp.single i (1 : ℕ))) : ℝ) ≤
      (WeierstrassCoordRing.polarWeight
        (P.coeff (d + Finsupp.single i (1 : ℕ))) : ℝ) := by
    exact_mod_cast WeierstrassCoordRing.polarWeight_natCast_mul_le (d i + 1) _
  have hsum : ∑ j : Fin m, w j * ((d + Finsupp.single i (1 : ℕ)) j : ℝ) =
      (∑ j : Fin m, w j * (d j : ℝ)) + w i := by
    have hpt : ∀ j : Fin m, w j * ((d + Finsupp.single i (1 : ℕ)) j : ℝ) =
        w j * (d j : ℝ) + if j = i then w i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [mul_add]
      · simp [hji]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  rw [hsum] at h1
  nlinarith

lemma inPolarSectionSpace_frameD0 {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) {N : ℝ}
    {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) :
    InPolarSectionSpace w₀ w (N + w₀) (frameD0 P) := by
  unfold frameD0
  refine inPolarSectionSpace_add hw₀ (inPolarSectionSpace_deltaCoeff hw₀ hP) ?_
  refine inPolarSectionSpace_sum hw₀ fun i _ => ?_
  refine inPolarSectionSpace_mono ?_ (inPolarSectionSpace_pderiv hw₀ i hP)
  have := hw i
  linarith

lemma inPolarSectionSpace_pderiv_iterate {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (i : Fin m) (k : ℕ) :
    ∀ {N : ℝ} {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)},
      InPolarSectionSpace w₀ w N P →
      InPolarSectionSpace w₀ w (N - w i * (k : ℝ)) ((MvPolynomial.pderiv i)^[k] P) := by
  induction k with
  | zero =>
    intro N P hP
    simpa using hP
  | succ k ih =>
    intro N P hP
    rw [Function.iterate_succ_apply']
    have hstep := inPolarSectionSpace_pderiv hw₀ i (ih hP)
    refine inPolarSectionSpace_mono ?_ hstep
    push_cast
    linarith

lemma inPolarSectionSpace_frameD0_iterate {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) (k : ℕ) :
    ∀ {N : ℝ} {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)},
      InPolarSectionSpace w₀ w N P →
      InPolarSectionSpace w₀ w (N + w₀ * (k : ℝ)) (frameD0^[k] P) := by
  induction k with
  | zero =>
    intro N P hP
    simpa using hP
  | succ k ih =>
    intro N P hP
    rw [Function.iterate_succ_apply']
    have hstep := inPolarSectionSpace_frameD0 hw₀ hw (ih hP)
    refine inPolarSectionSpace_mono ?_ hstep
    push_cast
    linarith

lemma inPolarSectionSpace_pderivIter_list {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (α : Fin m → ℕ) (L : List (Fin m)) :
    ∀ {N : ℝ} {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)},
      InPolarSectionSpace w₀ w N P →
      InPolarSectionSpace w₀ w (N - (L.map fun i => w i * (α i : ℝ)).sum)
        (L.foldr (fun i acc => (MvPolynomial.pderiv i)^[α i] acc) P) := by
  induction L with
  | nil =>
    intro N P hP
    simpa using hP
  | cons i L ih =>
    intro N P hP
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hstep := inPolarSectionSpace_pderiv_iterate hw₀ i (α i) (ih hP)
    refine inPolarSectionSpace_mono ?_ hstep
    linarith

/-- **Proposition 4.2(b) (Signed Polar Weight Bound):**
For every `N : ℝ`, `P ∈ S_W(N)`, and multi-index `γ : Fin (m + 1) → ℕ`,
`D^γ P ∈ S_W(N + w₀ γ₀ - ∑_{i=1}^m w_i γ_i)`. -/
theorem inPolarSectionSpace_frameIter {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) {N : ℝ}
    {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) (γ : Fin (m + 1) → ℕ) :
    InPolarSectionSpace w₀ w
      (N + w₀ * (γ 0 : ℝ) - ∑ i : Fin m, w i * (γ i.succ : ℝ))
      (frameIter γ P) := by
  unfold frameIter pderivIter
  have hlist : ((List.finRange m).map fun i => w i * (γ i.succ : ℝ)).sum =
      ∑ i : Fin m, w i * (γ i.succ : ℝ) := by
    rw [Fin.sum_univ_def]
  have h1 := inPolarSectionSpace_pderivIter_list hw₀ (fun i => γ i.succ) (List.finRange m) hP
  rw [hlist] at h1
  have h2 := inPolarSectionSpace_frameD0_iterate hw₀ hw (γ 0) h1
  refine inPolarSectionSpace_mono ?_ h2
  linarith

/-- The `V`-weighted jet cost `cost_V(γ) = ∑_{a=0}^m v_a γ_a`. -/
def jetCost (v : Fin (m + 1) → ℝ) (γ : Fin (m + 1) → ℕ) : ℝ :=
  ∑ a : Fin (m + 1), v a * (γ a : ℝ)

/-- **Proposition 4.2(b) (Second inclusion):**
If `v_0 > 0` and `v_i ≥ 0`, then
`D^γ P ∈ S_W(N + (w₀ / v₀) * cost_V(γ))`. -/
theorem inPolarSectionSpace_frameIter_costV {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) {v : Fin (m + 1) → ℝ} (hv0 : 0 < v 0)
    (hv : ∀ i : Fin m, 0 ≤ v i.succ) {N : ℝ}
    {P : MvPolynomial (Fin m) (WeierstrassCoordRing R A B)}
    (hP : InPolarSectionSpace w₀ w N P) (γ : Fin (m + 1) → ℕ) :
    InPolarSectionSpace w₀ w (N + (w₀ / v 0) * jetCost v γ) (frameIter γ P) := by
  refine inPolarSectionSpace_mono ?_ (inPolarSectionSpace_frameIter hw₀ hw hP γ)
  have hsum_w : 0 ≤ ∑ i : Fin m, w i * (γ i.succ : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  have hcost_ge : v 0 * (γ 0 : ℝ) ≤ jetCost v γ := by
    unfold jetCost
    rw [Fin.sum_univ_succ]
    have hrest : 0 ≤ ∑ i : Fin m, v i.succ * (γ i.succ : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (Nat.cast_nonneg _)
    linarith
  have hw0_le : w₀ * (γ 0 : ℝ) ≤ (w₀ / v 0) * jetCost v γ := by
    have h1 : w₀ * (γ 0 : ℝ) = (w₀ / v 0) * (v 0 * (γ 0 : ℝ)) := by
      field_simp [ne_of_gt hv0]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hcost_ge (div_nonneg hw₀ (le_of_lt hv0))
  linarith

end CommutingFrame

end EllipticLog.InvariantFrame
