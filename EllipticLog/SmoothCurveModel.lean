import EllipticLog.InvariantFrame
import EllipticLog.FunctionFieldZeroPole
import EllipticLog.FormalGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic Pullback of `ω_E = dx / (2y)` on a Smooth Projective Curve (Proposition 4.5, Step 3)

This module formalizes Step 3 of Proposition 4.5 of *Irrationality Exponents of Real Elliptic
Logarithms*: for a nonsingular short Weierstrass elliptic curve `E : y² = x³ + A x + B` over `ℂ`
(`4 A³ + 27 B² ≠ 0`) and a non-constant morphism `π_E : Γ̄ → E` from a smooth projective curve `Γ̄`
with function field `L / ℂ`, the pullback `π_E^*(ω_E) = dx / (2y)` is a nonzero holomorphic
1-form on `Γ̄`, and hence is not exact (`¬ ∃ f ∈ L, df = π_E^*(ω_E)`).

Main results:
1. `omegaE_regular_on_affine`: Explicit Bézout identity in `ℂ[X]` between `X³ + A X + B` and
   `3 X² + A` whenever `4 A³ + 27 B² ≠ 0`.
2. `omegaE_no_finite_poles`: At any finite place (`v(x) ≥ 0`, `v(y) ≥ 0`),
   `min (v(2y)) (v(3x² + A)) = 0`, so either `2y` or `3x² + A` is a unit and
   `ω_E = dx / (2y) = dy / (3x² + A)` has valuation `≥ 0`.
3. `omegaE_no_infinite_poles`: At any infinite place (`v(x) < 0`), `2 v(y) = 3 v(x)`, so
   `z = -x / y` and `w = -1 / y` satisfy `v(z) > 0`, `v(w) = 3 v(z) > 0`,
   `v(1 - 2 A z w - 3 B w²) = 0`, and `ω_E = dz / (1 - 2 A z w - 3 B w²)` has valuation `≥ 0`.
4. `pullback_omegaE_not_exact`: Combining (2), (3), and `FunctionFieldZeroPole`'s
   `no_pole_of_deriv_holomorphic` and `norm_zero_pole_consequence` (via
   `not_exact_of_holomorphic_nonzero`), if `π_E` is non-constant (`d x ≠ 0`), then no rational
   function `f ∈ L` satisfies `d f = (2 y)⁻¹ • d x`.
-/

noncomputable section

namespace EllipticLog.SmoothCurveModel

open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open scoped Classical

/-! ### Part 1: Nonsingular Weierstrass Bézout Identity (`omegaE_regular_on_affine`) -/

section AffineBezout

/-- Exact polynomial Bézout identity in `R[X]` between `X³ + A X + B` and `3 X² + A`
yielding the Weierstrass discriminant factor `4 A³ + 27 B²`. -/
lemma weierstrass_bezout_ring {R : Type*} [CommRing R] (A B : R) :
    (C (27 * B) - C (18 * A) * X) * (X ^ 3 + C A * X + C B) +
      (C (6 * A) * X ^ 2 - C (9 * B) * X + C (4 * A ^ 2)) * (3 * X ^ 2 + C A) =
      C (4 * A ^ 3 + 27 * B ^ 2) := by
  have h3 : (3 : Polynomial R) = C (3 : R) := by rw [map_ofNat]
  have h18 : C (18 * A) = C (18 : R) * C A := by rw [map_mul]
  have h27 : C (27 * B) = C (27 : R) * C B := by rw [map_mul]
  have h6 : C (6 * A) = C (6 : R) * C A := by rw [map_mul]
  have h9 : C (9 * B) = C (9 : R) * C B := by rw [map_mul]
  have h4a2 : C (4 * A ^ 2) = C (4 : R) * C A ^ 2 := by rw [map_mul, map_pow]
  have h4a3 : C (4 * A ^ 3 + 27 * B ^ 2) = C (4 : R) * C A ^ 3 + C (27 : R) * C B ^ 2 := by
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
  rw [h3, h18, h27, h6, h9, h4a2, h4a3]
  simp only [map_ofNat]
  ring

/-- **Bézout identity on a nonsingular affine short Weierstrass curve (`omegaE_regular_on_affine`)**:
If `4 A³ + 27 B² ≠ 0` in `ℂ`, then `X³ + A X + B` and `3 X² + A` generate the unit ideal in `ℂ[X]`:
`∃ U V : Polynomial ℂ, U * (X³ + C A * X + C B) + V * (3 * X² + C A) = 1`. -/
theorem omegaE_regular_on_affine (A B : ℂ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ U V : Polynomial ℂ,
      U * (X ^ 3 + C A * X + C B) + V * (3 * X ^ 2 + C A) = 1 := by
  let Δ := 4 * A ^ 3 + 27 * B ^ 2
  refine ⟨C Δ⁻¹ * (C (27 * B) - C (18 * A) * X),
          C Δ⁻¹ * (C (6 * A) * X ^ 2 - C (9 * B) * X + C (4 * A ^ 2)), ?_⟩
  have hbez := weierstrass_bezout_ring A B
  calc
    C Δ⁻¹ * (C (27 * B) - C (18 * A) * X) * (X ^ 3 + C A * X + C B) +
        C Δ⁻¹ * (C (6 * A) * X ^ 2 - C (9 * B) * X + C (4 * A ^ 2)) * (3 * X ^ 2 + C A)
      = C Δ⁻¹ * ((C (27 * B) - C (18 * A) * X) * (X ^ 3 + C A * X + C B) +
          (C (6 * A) * X ^ 2 - C (9 * B) * X + C (4 * A ^ 2)) * (3 * X ^ 2 + C A)) := by ring
    _ = C Δ⁻¹ * C Δ := by rw [hbez]
    _ = C (Δ⁻¹ * Δ) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hΔ, map_one]

/-- Same Bézout identity expressed in terms of `InvariantFrame.weierstrassCubic` and
`InvariantFrame.weierstrassCubicDeriv`. -/
theorem omegaE_regular_on_affine_weierstrassCubic (A B : ℂ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ U V : Polynomial ℂ,
      U * weierstrassCubic A B + V * weierstrassCubicDeriv A = 1 := by
  rcases omegaE_regular_on_affine A B hΔ with ⟨U, V, hUV⟩
  refine ⟨U, V, ?_⟩
  simpa [weierstrassCubic, weierstrassCubicDeriv, map_ofNat] using hUV

end AffineBezout

/-! ### Helper Lemmas on `LaurentSeries ℂ` Valuations (`orderTop`) and Derivatives -/

section LaurentValuationHelpers

lemma coeff_algebraMap_laurent (c : ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c).coeff n = if n = 0 then c else 0 := by
  change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).coeff n = if n = 0 then c else 0
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [HahnSeries.coeff_single_of_ne hn]
    simp [hn]

/-- Nonzero constants have valuation `0` in `LaurentSeries ℂ`. -/
lemma orderTop_algebraMap_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    (algebraMap ℂ (LaurentSeries ℂ) c).orderTop = (0 : WithTop ℤ) := by
  apply le_antisymm
  · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [coeff_algebraMap_laurent]; simpa)
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hn0 : n ≠ 0 := ne_of_lt (WithTop.coe_lt_coe.mp hn)
    rw [coeff_algebraMap_laurent, ite_eq_right_iff]
    intro h
    exact absurd h hn0

lemma orderTop_algebraMap_nonneg (c : ℂ) :
    (0 : WithTop ℤ) ≤ (algebraMap ℂ (LaurentSeries ℂ) c).orderTop := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [orderTop_algebraMap_of_ne_zero hc]

lemma orderTop_one : ((1 : LaurentSeries ℂ)).orderTop = (0 : WithTop ℤ) := by
  simp

lemma orderTop_natCast_nonneg (n : ℕ) :
    (0 : WithTop ℤ) ≤ ((n : LaurentSeries ℂ)).orderTop := by
  have h : (n : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) (n : ℂ) := by
    simp
  rw [h]
  exact orderTop_algebraMap_nonneg (n : ℂ)

lemma two_ne_zero_laurent : (2 : LaurentSeries ℂ) ≠ 0 := by
  have h : (2 : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) (2 : ℂ) := by
    rw [map_ofNat]
  rw [h]
  exact (_root_.map_ne_zero _).mpr (by norm_num)

lemma orderTop_mul_eq (f g : LaurentSeries ℂ) :
    (f * g).orderTop = f.orderTop + g.orderTop :=
  HahnSeries.orderTop_mul f g

lemma orderTop_pow_eq (f : LaurentSeries ℂ) (n : ℕ) :
    (f ^ n).orderTop = n • f.orderTop := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, orderTop_mul_eq, ih, succ_nsmul]

lemma orderTop_neg_eq (f : LaurentSeries ℂ) : (-f).orderTop = f.orderTop :=
  HahnSeries.orderTop_neg

lemma orderTop_add_ge_min (f g : LaurentSeries ℂ) :
    min f.orderTop g.orderTop ≤ (f + g).orderTop :=
  HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_mul_nonneg {f g : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : (0 : WithTop ℤ) ≤ g.orderTop) :
    (0 : WithTop ℤ) ≤ (f * g).orderTop := by
  rw [orderTop_mul_eq]
  exact add_nonneg hf hg

lemma orderTop_add_nonneg {f g : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : (0 : WithTop ℤ) ≤ g.orderTop) :
    (0 : WithTop ℤ) ≤ (f + g).orderTop :=
  le_trans (le_min hf hg) (orderTop_add_ge_min f g)

lemma orderTop_pow_nonneg {f : LaurentSeries ℂ} (hf : (0 : WithTop ℤ) ≤ f.orderTop) (n : ℕ) :
    (0 : WithTop ℤ) ≤ (f ^ n).orderTop := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact orderTop_mul_nonneg ih hf

/-- If `f.orderTop = (n : WithTop ℤ)`, then `f.coeff n ≠ 0`. -/
lemma coeff_ne_zero_of_orderTop_eq {f : LaurentSeries ℂ} {n : ℤ}
    (hn : f.orderTop = (n : WithTop ℤ)) : f.coeff n ≠ 0 := by
  intro h0
  have hle : ((n + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro k hk
    have hk_lt : k < n + 1 := WithTop.coe_lt_coe.mp hk
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk_lt) with hlt | rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hn ▸ WithTop.coe_lt_coe.mpr hlt)
    · exact h0
  rw [hn] at hle
  have := WithTop.coe_le_coe.mp hle
  omega

/-- Strict ultrametric triangle inequality: if `f.orderTop < g.orderTop`, then
`(f + g).orderTop = f.orderTop`. -/
lemma orderTop_add_eq_left {f g : LaurentSeries ℂ} (h : f.orderTop < g.orderTop) :
    (f + g).orderTop = f.orderTop := by
  have hf_ne_top : f.orderTop ≠ ⊤ := ne_top_of_lt h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hf_ne_top
  have hle : f.orderTop ≤ (f + g).orderTop := by
    have hmin : min f.orderTop g.orderTop = f.orderTop := min_eq_left (le_of_lt h)
    rw [← hmin]
    exact orderTop_add_ge_min f g
  apply le_antisymm _ hle
  have hfn : f.coeff n ≠ 0 := coeff_ne_zero_of_orderTop_eq hn.symm
  have hgn : g.coeff n = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (hn ▸ h)
  have hfg : (f + g).coeff n ≠ 0 := by
    rw [HahnSeries.coeff_add, hgn, add_zero]
    exact hfn
  rw [← hn]
  exact HahnSeries.orderTop_le_of_coeff_ne_zero hfg

/-- Evaluating any polynomial `P ∈ ℂ[X]` at a regular Laurent series (`0 ≤ x.orderTop`)
yields a regular Laurent series (`0 ≤ (aeval x P).orderTop`). -/
lemma orderTop_aeval_nonneg (P : Polynomial ℂ) {x : LaurentSeries ℂ}
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    (0 : WithTop ℤ) ≤ (Polynomial.aeval x P).orderTop := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact orderTop_add_nonneg hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact orderTop_mul_nonneg (orderTop_algebraMap_nonneg c) (orderTop_pow_nonneg hx n)

/-- Formal differentiation preserves regularity (`0 ≤ f.orderTop → 0 ≤ (f').orderTop`). -/
lemma orderTop_derivative_nonneg {f : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) :
    (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro m hm
  have hm_lt : m < 0 := WithTop.coe_lt_coe.mp hm
  rw [EllipticLog.laurent_derivative_coeff]
  by_cases hm1 : m + 1 = 0
  · rw [hm1]; simp
  · have hm1_lt : ((m + 1 : ℤ) : WithTop ℤ) < f.orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hf
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hm1_lt, mul_zero]

/-- If `f.orderTop = 0`, then `f ≠ 0` and `f⁻¹.orderTop = 0`. -/
lemma orderTop_inv_eq_zero {f : LaurentSeries ℂ} (hf : f.orderTop = (0 : WithTop ℤ)) :
    f ≠ 0 ∧ (f⁻¹).orderTop = (0 : WithTop ℤ) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hf
    exact WithTop.top_ne_coe hf
  refine ⟨hf_ne, ?_⟩
  have hmul : f * f⁻¹ = 1 := mul_inv_cancel₀ hf_ne
  have hord := congrArg HahnSeries.orderTop hmul
  rw [orderTop_mul_eq, hf, zero_add, orderTop_one] at hord
  exact hord

/-- For `g.orderTop = 0` and `0 ≤ f.orderTop`, the quotient `f / g` has `0 ≤ (f / g).orderTop`. -/
lemma orderTop_div_nonneg_of_unit {f g : LaurentSeries ℂ}
    (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : g.orderTop = (0 : WithTop ℤ)) :
    (0 : WithTop ℤ) ≤ (f / g).orderTop := by
  rw [div_eq_mul_inv, orderTop_mul_eq, (orderTop_inv_eq_zero hg).2, add_zero]
  exact hf

/-- If `x, y : LaurentSeries ℂ` satisfy `y² = x³ + A x + B` and `0 ≤ x.orderTop`, then
`0 ≤ y.orderTop`. -/
lemma orderTop_y_nonneg_of_x_nonneg {A B : ℂ} {x y : LaurentSeries ℂ}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x +
      algebraMap ℂ (LaurentSeries ℂ) B)
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    (0 : WithTop ℤ) ≤ y.orderTop := by
  have hrhs : (0 : WithTop ℤ) ≤ (y ^ 2).orderTop := by
    rw [hE]
    refine orderTop_add_nonneg (orderTop_add_nonneg (orderTop_pow_nonneg hx 3) ?_)
      (orderTop_algebraMap_nonneg B)
    exact orderTop_mul_nonneg (orderTop_algebraMap_nonneg A) hx
  rw [sq, orderTop_mul_eq] at hrhs
  cases hy : y.orderTop with
  | top => simp
  | coe m =>
    rw [hy, ← WithTop.coe_add] at hrhs
    have hm : (0 : ℤ) ≤ m + m := WithTop.coe_le_coe.mp hrhs
    exact WithTop.coe_le_coe.mpr (by omega)

/-- Formal derivative of a constant in `LaurentSeries ℂ` is `0`. -/
lemma laurent_derivative_algebraMap (c : ℂ) :
    LaurentSeries.derivative ℂ (algebraMap ℂ (LaurentSeries ℂ) c) = 0 := by
  ext n
  rw [EllipticLog.laurent_derivative_coeff, coeff_algebraMap_laurent, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

/-- Leibniz product rule for `LaurentSeries.derivative ℂ`. -/
lemma laurent_derivative_mul (f g : LaurentSeries ℂ) :
    LaurentSeries.derivative ℂ (f * g) =
      LaurentSeries.derivative ℂ f * g + f * LaurentSeries.derivative ℂ g := by
  ext n
  rw [EllipticLog.laurent_derivative_coeff, HahnSeries.coeff_add,
    HahnSeries.coeff_mul, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  set S := Finset.antidiagonal f.isPWO_support g.isPWO_support (n + 1)
  set S1 := Finset.antidiagonal (LaurentSeries.derivative ℂ f).isPWO_support g.isPWO_support n
  set S2 := Finset.antidiagonal f.isPWO_support (LaurentSeries.derivative ℂ g).isPWO_support n
  have hsplit :
      ∑ p ∈ S, ((n + 1 : ℤ) : ℂ) * (f.coeff p.1 * g.coeff p.2) =
        (∑ p ∈ S, ((p.1 : ℂ) * f.coeff p.1) * g.coeff p.2) +
        (∑ p ∈ S, f.coeff p.1 * ((p.2 : ℂ) * g.coeff p.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n + 1 := (Finset.mem_antidiagonal.mp hp).2.2
    have hcast : ((n + 1 : ℤ) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) := by
      rw [← hsum]; push_cast; ring
    rw [hcast]
    ring
  rw [hsplit]
  congr 1
  · -- First sum: shift `(a, b) ↦ (a - 1, b)`
    let e1 : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1 - 1, p.2)
        invFun := fun p => (p.1 + 1, p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
    have hsub1 : S1 ⊆ S.map e1.toEmbedding := by
      intro p hp
      rw [Finset.mem_map]
      refine ⟨(p.1 + 1, p.2), ?_, ?_⟩
      · rcases Finset.mem_antidiagonal.mp hp with ⟨hp1, hp2, hsum⟩
        refine Finset.mem_antidiagonal.mpr ⟨?_, hp2, by omega⟩
        change f.coeff (p.1 + 1) ≠ 0
        intro hf0
        apply hp1
        change (LaurentSeries.derivative ℂ f).coeff p.1 = 0
        rw [EllipticLog.laurent_derivative_coeff, hf0, mul_zero]
      · ext
        · dsimp [e1]; omega
        · dsimp [e1]
    calc
      ∑ p ∈ S, ((p.1 : ℂ) * f.coeff p.1) * g.coeff p.2
        = ∑ q ∈ S.map e1.toEmbedding,
            (LaurentSeries.derivative ℂ f).coeff q.1 * g.coeff q.2 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp [e1]
          rw [EllipticLog.laurent_derivative_coeff]
          have h1 : p.1 - 1 + 1 = p.1 := by ring
          rw [h1]
      _ = ∑ q ∈ S1, (LaurentSeries.derivative ℂ f).coeff q.1 * g.coeff q.2 := by
          symm
          refine Finset.sum_subset hsub1 fun q hq hqnot => ?_
          rw [Finset.mem_map] at hq
          rcases hq with ⟨p, hp, rfl⟩
          rcases Finset.mem_antidiagonal.mp hp with ⟨_, hp2, hsum⟩
          by_cases hfd : (LaurentSeries.derivative ℂ f).coeff (p.1 - 1) = 0
          · dsimp [e1]; rw [hfd, zero_mul]
          · exfalso
            apply hqnot
            exact Finset.mem_antidiagonal.mpr ⟨hfd, hp2, by dsimp [e1]; omega⟩
  · -- Second sum: shift `(a, b) ↦ (a, b - 1)`
    let e2 : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1, p.2 - 1)
        invFun := fun p => (p.1, p.2 + 1)
        left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
    have hsub2 : S2 ⊆ S.map e2.toEmbedding := by
      intro p hp
      rw [Finset.mem_map]
      refine ⟨(p.1, p.2 + 1), ?_, ?_⟩
      · rcases Finset.mem_antidiagonal.mp hp with ⟨hp1, hp2, hsum⟩
        refine Finset.mem_antidiagonal.mpr ⟨hp1, ?_, by omega⟩
        change g.coeff (p.2 + 1) ≠ 0
        intro hg0
        apply hp2
        change (LaurentSeries.derivative ℂ g).coeff p.2 = 0
        rw [EllipticLog.laurent_derivative_coeff, hg0, mul_zero]
      · ext
        · dsimp [e2]
        · dsimp [e2]; omega
    calc
      ∑ p ∈ S, f.coeff p.1 * ((p.2 : ℂ) * g.coeff p.2)
        = ∑ q ∈ S.map e2.toEmbedding,
            f.coeff q.1 * (LaurentSeries.derivative ℂ g).coeff q.2 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp [e2]
          rw [EllipticLog.laurent_derivative_coeff]
          have h2 : p.2 - 1 + 1 = p.2 := by ring
          rw [h2]
      _ = ∑ q ∈ S2, f.coeff q.1 * (LaurentSeries.derivative ℂ g).coeff q.2 := by
          symm
          refine Finset.sum_subset hsub2 fun q hq hqnot => ?_
          rw [Finset.mem_map] at hq
          rcases hq with ⟨p, hp, rfl⟩
          rcases Finset.mem_antidiagonal.mp hp with ⟨hp1, _, hsum⟩
          by_cases hgd : (LaurentSeries.derivative ℂ g).coeff (p.2 - 1) = 0
          · dsimp [e2]; rw [hgd, mul_zero]
          · exfalso
            apply hqnot
            exact Finset.mem_antidiagonal.mpr ⟨hp1, hgd, by dsimp [e2]; omega⟩

lemma laurent_derivative_algebraMap_mul (c : ℂ) (f : LaurentSeries ℂ) :
    LaurentSeries.derivative ℂ (algebraMap ℂ (LaurentSeries ℂ) c * f) =
      algebraMap ℂ (LaurentSeries ℂ) c * LaurentSeries.derivative ℂ f := by
  rw [laurent_derivative_mul, laurent_derivative_algebraMap, zero_mul, zero_add]

lemma laurent_derivative_sq (f : LaurentSeries ℂ) :
    LaurentSeries.derivative ℂ (f ^ 2) = 2 * f * LaurentSeries.derivative ℂ f := by
  rw [sq, laurent_derivative_mul]
  ring

lemma laurent_derivative_cube (f : LaurentSeries ℂ) :
    LaurentSeries.derivative ℂ (f ^ 3) = 3 * f ^ 2 * LaurentSeries.derivative ℂ f := by
  rw [pow_succ, laurent_derivative_mul, laurent_derivative_sq]
  ring

/-- Differentiating `y² = x³ + A x + B` in `LaurentSeries ℂ` yields
`2 y y' = (3 x² + A) x'`. -/
lemma weierstrass_deriv_relation {A B : ℂ} {x y : LaurentSeries ℂ}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x +
      algebraMap ℂ (LaurentSeries ℂ) B) :
    2 * y * LaurentSeries.derivative ℂ y =
      (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) * LaurentSeries.derivative ℂ x := by
  have hd := congrArg (LaurentSeries.derivative ℂ) hE
  simp only [map_add, laurent_derivative_sq, laurent_derivative_cube,
    laurent_derivative_algebraMap_mul, laurent_derivative_algebraMap, add_zero] at hd
  linear_combination hd

end LaurentValuationHelpers

/-! ### Part 2: Holomorphicity of `ω_E` at Every Finite Place (`omegaE_no_finite_poles`) -/

section FinitePlaces

/-- **Holomorphicity of `ω_E` at every finite place (`omegaE_no_finite_poles`)**:
At any discrete valuation (`LaurentSeries ℂ` expansion) with `y² = x³ + A x + B`,
`4 A³ + 27 B² ≠ 0`, `v(x) ≥ 0`, and `v(y) ≥ 0`:
1. `min (v(2 y)) (v(3 x² + A)) = 0` (at least one of `2y` and `3x² + A` is a unit of valuation `0`);
2. Any 1-form coefficient `ω : LaurentSeries ℂ` satisfying `2 y ω = x'` and `(3 x² + A) ω = y'`
   (in particular `ω = x' / (2 y)` whenever `y ≠ 0`) is holomorphic: `0 ≤ ω.orderTop`. -/
theorem omegaE_no_finite_poles {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : LaurentSeries ℂ}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x +
      algebraMap ℂ (LaurentSeries ℂ) B)
    (hx : (0 : WithTop ℤ) ≤ x.orderTop)
    (hy : (0 : WithTop ℤ) ≤ y.orderTop) :
    min (2 * y).orderTop (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop =
      (0 : WithTop ℤ) ∧
    ∀ ω : LaurentSeries ℂ,
      2 * y * ω = LaurentSeries.derivative ℂ x →
      (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) * ω = LaurentSeries.derivative ℂ y →
      (0 : WithTop ℤ) ≤ ω.orderTop := by
  have h2y_nonneg : (0 : WithTop ℤ) ≤ (2 * y).orderTop :=
    orderTop_mul_nonneg (orderTop_natCast_nonneg 2) hy
  have h3x_nonneg : (0 : WithTop ℤ) ≤ (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop :=
    orderTop_add_nonneg
      (orderTop_mul_nonneg (orderTop_natCast_nonneg 3) (orderTop_pow_nonneg hx 2))
      (orderTop_algebraMap_nonneg A)
  have hmin_eq :
      min (2 * y).orderTop (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop =
        (0 : WithTop ℤ) := by
    apply le_antisymm _ (le_min h2y_nonneg h3x_nonneg)
    by_contra hlt
    have hlt' : (0 : WithTop ℤ) <
        min (2 * y).orderTop (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop :=
      lt_of_not_ge hlt
    have h2y_pos : (0 : WithTop ℤ) < (2 * y).orderTop := lt_of_lt_of_le hlt' (min_le_left _ _)
    have h3x_pos : (0 : WithTop ℤ) < (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop :=
      lt_of_lt_of_le hlt' (min_le_right _ _)
    have h2_ord : ((2 : LaurentSeries ℂ)).orderTop = (0 : WithTop ℤ) := by
      have h2eq : (2 : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) (2 : ℂ) := by
        rw [map_ofNat]
      rw [h2eq]
      exact orderTop_algebraMap_of_ne_zero (by norm_num)
    have hy_pos : (0 : WithTop ℤ) < y.orderTop := by
      rw [orderTop_mul_eq, h2_ord, zero_add] at h2y_pos
      exact h2y_pos
    have hy2_pos : (0 : WithTop ℤ) < (y ^ 2).orderTop := by
      rw [sq, orderTop_mul_eq]
      cases hyo : y.orderTop with
      | top => simp
      | coe m =>
        rw [hyo] at hy_pos
        have hm : (0 : ℤ) < m := WithTop.coe_lt_coe.mp hy_pos
        rw [← WithTop.coe_add]
        exact WithTop.coe_lt_coe.mpr (by omega)
    rcases omegaE_regular_on_affine A B hΔ with ⟨U, V, hUV⟩
    have heval := congrArg (Polynomial.aeval x) hUV
    simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      map_ofNat] at heval
    rw [← hE] at heval
    have hU_nonneg : (0 : WithTop ℤ) ≤ (Polynomial.aeval x U).orderTop :=
      orderTop_aeval_nonneg U hx
    have hV_nonneg : (0 : WithTop ℤ) ≤ (Polynomial.aeval x V).orderTop :=
      orderTop_aeval_nonneg V hx
    have hterm1 : (0 : WithTop ℤ) < (Polynomial.aeval x U * y ^ 2).orderTop := by
      rw [orderTop_mul_eq]
      cases hU : (Polynomial.aeval x U).orderTop with
      | top => simp
      | coe u =>
        rw [hU] at hU_nonneg
        have hu : (0 : ℤ) ≤ u := WithTop.coe_le_coe.mp hU_nonneg
        cases hy2 : (y ^ 2).orderTop with
        | top => simp
        | coe k =>
          rw [hy2] at hy2_pos
          have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp hy2_pos
          rw [← WithTop.coe_add]
          exact WithTop.coe_lt_coe.mpr (by omega)
    have hterm2 :
        (0 : WithTop ℤ) <
          (Polynomial.aeval x V * (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A)).orderTop := by
      rw [orderTop_mul_eq]
      cases hV : (Polynomial.aeval x V).orderTop with
      | top => simp
      | coe v =>
        rw [hV] at hV_nonneg
        have hv : (0 : ℤ) ≤ v := WithTop.coe_le_coe.mp hV_nonneg
        cases h3 : (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop with
        | top => simp
        | coe k =>
          rw [h3] at h3x_pos
          have hk : (0 : ℤ) < k := WithTop.coe_lt_coe.mp h3x_pos
          rw [← WithTop.coe_add]
          exact WithTop.coe_lt_coe.mpr (by omega)
    have h1_pos : (0 : WithTop ℤ) < (1 : LaurentSeries ℂ).orderTop := by
      rw [← heval]
      exact lt_of_lt_of_le (lt_min hterm1 hterm2) (orderTop_add_ge_min _ _)
    rw [orderTop_one] at h1_pos
    exact lt_irrefl _ h1_pos
  refine ⟨hmin_eq, fun ω hω1 hω2 => ?_⟩
  rcases min_choice (2 * y).orderTop (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop with
    hleft | hright
  · have hunit : (2 * y).orderTop = (0 : WithTop ℤ) := hleft.symm.trans hmin_eq
    have hdx : (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ x).orderTop :=
      orderTop_derivative_nonneg hx
    rw [← hω1, orderTop_mul_eq, hunit, zero_add] at hdx
    exact hdx
  · have hunit : (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A).orderTop = (0 : WithTop ℤ) :=
      hright.symm.trans hmin_eq
    have hdy : (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ y).orderTop :=
      orderTop_derivative_nonneg hy
    rw [← hω2, orderTop_mul_eq, hunit, zero_add] at hdy
    exact hdy

/-- Corollary for `ω = x' / (2 y)` when `y ≠ 0` at a finite place (`0 ≤ x.orderTop`). -/
lemma omegaE_div_nonneg_finite {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : LaurentSeries ℂ}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x +
      algebraMap ℂ (LaurentSeries ℂ) B)
    (hy_ne : y ≠ 0)
    (hx : (0 : WithTop ℤ) ≤ x.orderTop) :
    (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ x / (2 * y)).orderTop := by
  have hy : (0 : WithTop ℤ) ≤ y.orderTop := orderTop_y_nonneg_of_x_nonneg hE hx
  have h2y_ne : (2 : LaurentSeries ℂ) * y ≠ 0 := mul_ne_zero two_ne_zero_laurent hy_ne
  refine (omegaE_no_finite_poles hΔ hE hx hy).2 (LaurentSeries.derivative ℂ x / (2 * y)) ?_ ?_
  · exact mul_div_cancel₀ _ h2y_ne
  · apply mul_left_cancel₀ h2y_ne
    calc
      2 * y * ((3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) *
          (LaurentSeries.derivative ℂ x / (2 * y)))
        = (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) *
            (2 * y * (LaurentSeries.derivative ℂ x / (2 * y))) := by ring
      _ = (3 * x ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A) * LaurentSeries.derivative ℂ x := by
          rw [mul_div_cancel₀ _ h2y_ne]
      _ = 2 * y * LaurentSeries.derivative ℂ y := (weierstrass_deriv_relation hE).symm

end FinitePlaces

/-! ### Part 3: Holomorphicity of `ω_E` at Every Infinite Place (`omegaE_no_infinite_poles`) -/

section InfinitePlaces

/-- **Holomorphicity of `ω_E` at every infinite place (`omegaE_no_infinite_poles`)**:
At any discrete valuation (`LaurentSeries ℂ` expansion) with `y² = x³ + A x + B` and `v(x) < 0`:
1. `2 * v(y) = 3 * v(x)` (and `x ≠ 0`, `y ≠ 0`);
2. Setting `z := -x / y` and `w := -1 / y`, we have `v(z) > 0`, `v(w) = 3 * v(z) > 0`, and
   `w = z³ + A z w² + B w³`;
3. The formal-group denominator `D := 1 - 2 A z w - 3 B w²` has valuation `0` (is a unit);
4. `x' / (2 y) = z' / D`, and consequently `0 ≤ (x' / (2 y)).orderTop`. -/
theorem omegaE_no_infinite_poles {A B : ℂ} {x y : LaurentSeries ℂ}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x +
      algebraMap ℂ (LaurentSeries ℂ) B)
    (hx : x.orderTop < (0 : WithTop ℤ)) :
    let z : LaurentSeries ℂ := -x / y
    let w : LaurentSeries ℂ := -1 / y
    let D : LaurentSeries ℂ :=
      1 - 2 * algebraMap ℂ (LaurentSeries ℂ) A * z * w -
        3 * algebraMap ℂ (LaurentSeries ℂ) B * w ^ 2
    2 • y.orderTop = 3 • x.orderTop ∧
    (0 : WithTop ℤ) < z.orderTop ∧
    w.orderTop = 3 • z.orderTop ∧
    (0 : WithTop ℤ) < w.orderTop ∧
    D.orderTop = (0 : WithTop ℤ) ∧
    LaurentSeries.derivative ℂ x / (2 * y) = LaurentSeries.derivative ℂ z / D ∧
    (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ x / (2 * y)).orderTop := by
  intro z w D
  have hx_ne_top : x.orderTop ≠ ⊤ := ne_top_of_lt hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hx_ne_top
  have hn_neg : n < 0 := WithTop.coe_lt_coe.mp (hn ▸ hx)
  -- Step 1: Compute `(x³ + A x + B).orderTop = 3 * n`, hence `2 • y.orderTop = 3 • x.orderTop`.
  have hx3_ord : (x ^ 3).orderTop = ((3 * n : ℤ) : WithTop ℤ) := by
    rw [orderTop_pow_eq, ← hn]
    show (3 : ℕ) • (n : WithTop ℤ) = ((3 * n : ℤ) : WithTop ℤ)
    norm_cast
  have hAx_gt : (x ^ 3).orderTop < (algebraMap ℂ (LaurentSeries ℂ) A * x).orderTop := by
    rw [hx3_ord, orderTop_mul_eq, ← hn]
    have hA := orderTop_algebraMap_nonneg A
    cases hAord : (algebraMap ℂ (LaurentSeries ℂ) A).orderTop with
    | top =>
      rw [WithTop.top_add]
      exact WithTop.coe_lt_top _
    | coe a =>
      rw [hAord] at hA
      have ha : (0 : ℤ) ≤ a := WithTop.coe_le_coe.mp hA
      rw [← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
  have hB_gt :
      (x ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * x).orderTop <
        (algebraMap ℂ (LaurentSeries ℂ) B).orderTop := by
    rw [orderTop_add_eq_left hAx_gt, hx3_ord]
    have hB := orderTop_algebraMap_nonneg B
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hB
  have hy2_ord : (y ^ 2).orderTop = ((3 * n : ℤ) : WithTop ℤ) := by
    rw [hE, orderTop_add_eq_left hB_gt, orderTop_add_eq_left hAx_gt, hx3_ord]
  have hy_ne_top : y.orderTop ≠ ⊤ := by
    intro htop
    rw [sq, orderTop_mul_eq, htop] at hy2_ord
    exact WithTop.top_ne_coe hy2_ord
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hy_ne_top
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at hy_ne_top
    exact hy_ne_top rfl
  have h2m_eq_3n : 2 * m = 3 * n := by
    have h2 : (y ^ 2).orderTop = ((2 * m : ℤ) : WithTop ℤ) := by
      rw [sq, orderTop_mul_eq, ← hm, ← WithTop.coe_add]
      congr 1
      ring
    rw [h2] at hy2_ord
    exact WithTop.coe_injective hy2_ord
  have h2y_eq_3x : 2 • y.orderTop = 3 • x.orderTop := by
    rw [← hm, ← hn]
    show (2 : ℕ) • (m : WithTop ℤ) = (3 : ℕ) • (n : WithTop ℤ)
    norm_cast
  -- Step 2: Valuations of `z = -x / y` and `w = -1 / y`.
  have hyinv_ord : (y⁻¹).orderTop = ((-m : ℤ) : WithTop ℤ) := by
    have h1 := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hy_ne)
    rw [orderTop_mul_eq, ← hm, orderTop_one] at h1
    cases hinv : (y⁻¹).orderTop with
    | top =>
      rw [hinv] at h1
      exact absurd h1 WithTop.top_ne_coe
    | coe k =>
      rw [hinv, ← WithTop.coe_add] at h1
      have hk : m + k = 0 := WithTop.coe_injective h1
      congr 1
      omega
  have hz_ord : z.orderTop = ((n - m : ℤ) : WithTop ℤ) := by
    show (-x / y).orderTop = ((n - m : ℤ) : WithTop ℤ)
    rw [div_eq_mul_inv, orderTop_mul_eq, orderTop_neg_eq, ← hn, hyinv_ord, ← WithTop.coe_add,
      sub_eq_add_neg]
  have hw_ord : w.orderTop = ((-m : ℤ) : WithTop ℤ) := by
    show (-1 / y).orderTop = ((-m : ℤ) : WithTop ℤ)
    rw [div_eq_mul_inv, orderTop_mul_eq, orderTop_neg_eq, orderTop_one, zero_add, hyinv_ord]
  have hz_pos : (0 : WithTop ℤ) < z.orderTop := by
    rw [hz_ord]
    exact WithTop.coe_lt_coe.mpr (by omega)
  have hw_eq_3z : w.orderTop = 3 • z.orderTop := by
    rw [hw_ord, hz_ord]
    show ((-m : ℤ) : WithTop ℤ) = (3 : ℕ) • ((n - m : ℤ) : WithTop ℤ)
    have h3 : (3 : ℕ) • ((n - m : ℤ) : WithTop ℤ) = ((3 * (n - m) : ℤ) : WithTop ℤ) := by
      norm_cast
    rw [h3]
    congr 1
    omega
  have hw_pos : (0 : WithTop ℤ) < w.orderTop := by
    rw [hw_ord]
    exact WithTop.coe_lt_coe.mpr (by omega)
  -- Step 3: `D = 1 - 2 A z w - 3 B w²` has valuation `0`.
  have hzw_pos : (0 : WithTop ℤ) < (2 * algebraMap ℂ (LaurentSeries ℂ) A * z * w).orderTop := by
    have h2A : (0 : WithTop ℤ) ≤ (2 * algebraMap ℂ (LaurentSeries ℂ) A).orderTop :=
      orderTop_mul_nonneg (orderTop_natCast_nonneg 2) (orderTop_algebraMap_nonneg A)
    have hrw : 2 * algebraMap ℂ (LaurentSeries ℂ) A * z * w =
        (2 * algebraMap ℂ (LaurentSeries ℂ) A) * (z * w) := by ring
    rw [hrw, orderTop_mul_eq (2 * algebraMap ℂ (LaurentSeries ℂ) A) (z * w),
      orderTop_mul_eq z w, hz_ord, hw_ord]
    cases hc : (2 * algebraMap ℂ (LaurentSeries ℂ) A).orderTop with
    | top =>
      rw [WithTop.top_add]
      exact WithTop.coe_lt_top _
    | coe a =>
      rw [hc] at h2A
      have ha : (0 : ℤ) ≤ a := WithTop.coe_le_coe.mp h2A
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
  have hw2_pos : (0 : WithTop ℤ) < (3 * algebraMap ℂ (LaurentSeries ℂ) B * w ^ 2).orderTop := by
    have h3B : (0 : WithTop ℤ) ≤ (3 * algebraMap ℂ (LaurentSeries ℂ) B).orderTop :=
      orderTop_mul_nonneg (orderTop_natCast_nonneg 3) (orderTop_algebraMap_nonneg B)
    rw [orderTop_mul_eq (3 * algebraMap ℂ (LaurentSeries ℂ) B) (w ^ 2), sq,
      orderTop_mul_eq w w, hw_ord]
    cases hc : (3 * algebraMap ℂ (LaurentSeries ℂ) B).orderTop with
    | top =>
      rw [WithTop.top_add]
      exact WithTop.coe_lt_top _
    | coe b =>
      rw [hc] at h3B
      have hb : (0 : ℤ) ≤ b := WithTop.coe_le_coe.mp h3B
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
  have hD_ord : D.orderTop = (0 : WithTop ℤ) := by
    have hD_eq : D = 1 + (-(2 * algebraMap ℂ (LaurentSeries ℂ) A * z * w) +
        -(3 * algebraMap ℂ (LaurentSeries ℂ) B * w ^ 2)) := by
      show 1 - 2 * algebraMap ℂ (LaurentSeries ℂ) A * z * w -
          3 * algebraMap ℂ (LaurentSeries ℂ) B * w ^ 2 = _
      ring
    rw [hD_eq, orderTop_add_eq_left]
    · exact orderTop_one
    · rw [orderTop_one]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (orderTop_add_ge_min _ _)
      · rwa [orderTop_neg_eq]
      · rwa [orderTop_neg_eq]
  -- Step 4: Formal-group equation `w = z³ + A z w² + B w³` and differential identity
  -- `x' / (2 y) = z' / D`.
  have hw_ne : w ≠ 0 := by
    show -1 / y ≠ 0
    exact div_ne_zero (by norm_num) hy_ne
  have hD_ne : D ≠ 0 := (orderTop_inv_eq_zero hD_ord).1
  have h2y_ne : (2 : LaurentSeries ℂ) * y ≠ 0 := mul_ne_zero two_ne_zero_laurent hy_ne
  have hfg : w = z ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * z * w ^ 2 +
      algebraMap ℂ (LaurentSeries ℂ) B * w ^ 3 := by
    show -1 / y = (-x / y) ^ 3 + algebraMap ℂ (LaurentSeries ℂ) A * (-x / y) * (-1 / y) ^ 2 +
      algebraMap ℂ (LaurentSeries ℂ) B * (-1 / y) ^ 3
    have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy_ne
    field_simp [hy_ne, hy3]
    linear_combination -hE
  have hdw : LaurentSeries.derivative ℂ w * D =
      (3 * z ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A * w ^ 2) * LaurentSeries.derivative ℂ z := by
    have hd := congrArg (LaurentSeries.derivative ℂ) hfg
    have hmul_Az : algebraMap ℂ (LaurentSeries ℂ) A * z * w ^ 2 =
        algebraMap ℂ (LaurentSeries ℂ) A * (z * w ^ 2) := by ring
    rw [hmul_Az] at hd
    simp only [map_add, laurent_derivative_cube, laurent_derivative_mul, laurent_derivative_sq,
      laurent_derivative_algebraMap, zero_mul, zero_add] at hd
    dsimp only [D]
    linear_combination hd
  have hmain : z * (3 * z ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A * w ^ 2) = w * (2 + D) := by
    dsimp only [D]
    linear_combination -3 * hfg
  have hxw : x * w = z := by
    show x * (-1 / y) = -x / y
    ring
  have hdxw : LaurentSeries.derivative ℂ x * w ^ 2 =
      LaurentSeries.derivative ℂ z * w - z * LaurentSeries.derivative ℂ w := by
    have hd := congrArg (LaurentSeries.derivative ℂ) hxw
    rw [laurent_derivative_mul] at hd
    have hmul := congrArg (· * w) hd
    linear_combination hmul - LaurentSeries.derivative ℂ w * hxw
  have hpull : LaurentSeries.derivative ℂ x * w * D = -2 * LaurentSeries.derivative ℂ z := by
    apply mul_left_cancel₀ hw_ne
    calc
      w * (LaurentSeries.derivative ℂ x * w * D)
        = (LaurentSeries.derivative ℂ x * w ^ 2) * D := by ring
      _ = (LaurentSeries.derivative ℂ z * w - z * LaurentSeries.derivative ℂ w) * D := by
          rw [hdxw]
      _ = LaurentSeries.derivative ℂ z * w * D -
            z * (LaurentSeries.derivative ℂ w * D) := by ring
      _ = LaurentSeries.derivative ℂ z * w * D -
            z * ((3 * z ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A * w ^ 2) *
              LaurentSeries.derivative ℂ z) := by rw [hdw]
      _ = LaurentSeries.derivative ℂ z * (w * D -
            z * (3 * z ^ 2 + algebraMap ℂ (LaurentSeries ℂ) A * w ^ 2)) := by ring
      _ = LaurentSeries.derivative ℂ z * (w * D - w * (2 + D)) := by rw [hmain]
      _ = w * (-2 * LaurentSeries.derivative ℂ z) := by ring
  have hxd_eq : LaurentSeries.derivative ℂ x * D = 2 * y * LaurentSeries.derivative ℂ z := by
    have hwy : w * y = -1 := by
      show (-1 / y) * y = -1
      exact div_mul_cancel₀ (-1) hy_ne
    have hmul := congrArg (· * y) hpull
    have h1 : LaurentSeries.derivative ℂ x * (w * y) * D =
        -2 * y * LaurentSeries.derivative ℂ z := by
      linear_combination hmul
    rw [hwy] at h1
    linear_combination -h1
  have homega_eq :
      LaurentSeries.derivative ℂ x / (2 * y) = LaurentSeries.derivative ℂ z / D := by
    rw [div_eq_div_iff h2y_ne hD_ne]
    linear_combination hxd_eq
  have homega_nonneg : (0 : WithTop ℤ) ≤ (LaurentSeries.derivative ℂ x / (2 * y)).orderTop := by
    rw [homega_eq]
    exact orderTop_div_nonneg_of_unit (orderTop_derivative_nonneg (le_of_lt hz_pos)) hD_ord
  exact ⟨h2y_eq_3x, hz_pos, hw_eq_3z, hw_pos, hD_ord, homega_eq, homega_nonneg⟩

end InfinitePlaces

/-! ### Part 4: Non-Exactness of `π_E^*(ω_E)` (`pullback_omegaE_not_exact`) -/

section PullbackNonExact

/-- On a nonsingular short Weierstrass curve `y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`) over `ℂ`,
if `π_E` is non-constant (`d x ≠ 0` in the module of Kähler differentials `Ω`), then `y ≠ 0`
in the function field `L`. -/
lemma weierstrass_y_ne_zero_of_dx_ne_zero
    {L Ω : Type*} [Field L] [Algebra ℂ L]
    [AddCommGroup Ω] [Module ℂ Ω] [Module L Ω] [IsScalarTower ℂ L Ω]
    (d : Derivation ℂ L Ω)
    {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : L}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ L A * x + algebraMap ℂ L B)
    (hdx : d x ≠ 0) :
    y ≠ 0 := by
  intro hy0
  have hcubic : x ^ 3 + algebraMap ℂ L A * x + algebraMap ℂ L B = 0 := by
    rw [← hE, hy0, zero_pow (by norm_num)]
  rcases omegaE_regular_on_affine A B hΔ with ⟨U, V, hUV⟩
  have heval := congrArg (Polynomial.aeval x) hUV
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    map_ofNat] at heval
  rw [hcubic, mul_zero, zero_add] at heval
  have h3x_ne : 3 * x ^ 2 + algebraMap ℂ L A ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heval
    exact zero_ne_one heval
  have hd_cubic : (3 * x ^ 2 + algebraMap ℂ L A) • d x = 0 := by
    have hd := congrArg d hcubic
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
      map_zero, smul_zero, add_zero] at hd
    have hcomb : (3 * x ^ 2 + algebraMap ℂ L A) • d x =
        (3 : ℕ) • (x ^ 2 • d x) + algebraMap ℂ L A • d x := by
      rw [add_smul, mul_smul]
      congr 1
      have h3 : (3 : L) = ((3 : ℕ) : L) := by norm_cast
      rw [h3, Nat.cast_smul_eq_nsmul]
    rw [hcomb]
    simpa using hd
  have hdx0 : d x = 0 := by
    have hinv := congrArg ((3 * x ^ 2 + algebraMap ℂ L A)⁻¹ • ·) hd_cubic
    rw [smul_smul, inv_mul_cancel₀ h3x_ne, one_smul, smul_zero] at hinv
    exact hinv
  exact hdx hdx0

/-- **Non-exactness of `π_E^*(ω_E)` on a smooth projective curve (`pullback_omegaE_not_exact`)**:
Let `L / RatFunc ℂ` be the function field of a smooth projective curve `Γ̄` over `ℂ`, equipped
with an exterior derivative `d : Derivation ℂ L Ω` and local Laurent-series expansions
`embed v : L →ₐ[ℂ] LaurentSeries ℂ`, `expand v : Ω →ₗ[ℂ] LaurentSeries ℂ` across all places
`v : Place` satisfying:
- compatibility with formal differentiation: `expand v (d f) = LaurentSeries.derivative ℂ (embed v f)`;
- `L`-linearity of local 1-form expansion: `expand v (g • η) = embed v g * expand v η`;
- valuative integrality criterion: every `f : L` with no poles (`∀ v, 0 ≤ (embed v f).orderTop`)
  is integral over both `Polynomial ℂ` and `(RatFunc.inftyValuation ℂ).integer`.

If `(x, y)` defines a non-constant morphism `π_E : Γ̄ → E` to a nonsingular short Weierstrass
curve `y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`, `d x ≠ 0`), then the pullback
`π_E^*(ω_E) = (2 y)⁻¹ • d x` is nonzero and holomorphic at every place, and hence NO rational
function `f ∈ L` satisfies `d f = (2 y)⁻¹ • d x`. -/
theorem pullback_omegaE_not_exact
    {L Ω Place : Type*} [Field L]
    [Algebra ℂ L] [Algebra (Polynomial ℂ) L] [Algebra (RatFunc ℂ) L]
    [IsScalarTower ℂ (Polynomial ℂ) L] [IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L]
    [IsScalarTower ℂ (RatFunc ℂ) L] [FunctionField ℂ L]
    [AddCommGroup Ω] [Module ℂ Ω] [Module L Ω] [IsScalarTower ℂ L Ω]
    (d : Derivation ℂ L Ω)
    (embed : Place → (L →ₐ[ℂ] LaurentSeries ℂ))
    (expand : Place → (Ω →ₗ[ℂ] LaurentSeries ℂ))
    (hcompat : ∀ (v : Place) (f : L), expand v (d f) = LaurentSeries.derivative ℂ (embed v f))
    (hsmul : ∀ (v : Place) (g : L) (η : Ω), expand v (g • η) = embed v g * expand v η)
    (hregular : ∀ (f : L), (∀ v : Place, (0 : WithTop ℤ) ≤ (embed v f).orderTop) →
      IsIntegral (Polynomial ℂ) f ∧ IsIntegral (RatFunc.inftyValuation ℂ).integer f)
    {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x y : L}
    (hE : y ^ 2 = x ^ 3 + algebraMap ℂ L A * x + algebraMap ℂ L B)
    (hdx : d x ≠ 0) :
    ¬ ∃ f : L, d f = (2 * y)⁻¹ • d x := by
  have hy_ne : y ≠ 0 := weierstrass_y_ne_zero_of_dx_ne_zero d hΔ hE hdx
  have h2_ne : (2 : L) ≠ 0 := by
    have h2eq : (2 : L) = algebraMap ℂ L (2 : ℂ) := by rw [map_ofNat]
    rw [h2eq]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2y_ne : (2 : L) * y ≠ 0 := mul_ne_zero h2_ne hy_ne
  have hω_ne : (2 * y)⁻¹ • d x ≠ 0 := by
    intro h0
    have h1 := congrArg ((2 * y) • ·) h0
    rw [smul_smul, mul_inv_cancel₀ h2y_ne, one_smul, smul_zero] at h1
    exact hdx h1
  have hω_hol : ∀ v : Place, (0 : WithTop ℤ) ≤ (expand v ((2 * y)⁻¹ • d x)).orderTop := by
    intro v
    have hexp : expand v ((2 * y)⁻¹ • d x) =
        LaurentSeries.derivative ℂ (embed v x) / (2 * embed v y) := by
      rw [hsmul, hcompat, map_inv₀, map_mul, map_ofNat, div_eq_inv_mul]
    rw [hexp]
    have hEv : (embed v y) ^ 2 = (embed v x) ^ 3 +
        algebraMap ℂ (LaurentSeries ℂ) A * embed v x + algebraMap ℂ (LaurentSeries ℂ) B := by
      have h := congrArg (embed v) hE
      simpa only [map_add, map_mul, map_pow, AlgHom.commutes] using h
    have hyv_ne : embed v y ≠ 0 := (_root_.map_ne_zero (embed v)).mpr hy_ne
    rcases le_or_gt (0 : WithTop ℤ) (embed v x).orderTop with hfin | hinf
    · exact omegaE_div_nonneg_finite hΔ hEv hyv_ne hfin
    · exact (omegaE_no_infinite_poles hEv hinf).2.2.2.2.2.2
  exact EllipticLog.not_exact_of_holomorphic_nonzero d embed expand hcompat hregular hω_ne hω_hol

end PullbackNonExact

end EllipticLog.SmoothCurveModel
