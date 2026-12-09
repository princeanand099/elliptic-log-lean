import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Integral Formal-Group Parametrization and Formal Elliptic Logarithm (Section 2.2, Lemma 2.1)

For a short Weierstrass elliptic curve `Y² Z = X³ + A X Z² + B Z³` with `A, B ∈ ℤ`, we construct:
1. The unique formal power series `wSeries A B ∈ ℤ[[z]]` solving `w = z³ + A z w² + B w³`,
   and prove `w(z) ∈ z³ + z⁷ ℤ[[z]]`.
2. The formal invariant differential coefficient series
   `omegaSeries A B = (1 - 2 A z w(z) - 3 B w(z)²)⁻¹ ∈ 1 + z⁴ ℤ[[z]]`
   and the exact differential identity `(w - z w') (1 - 2 A z w - 3 B w²) = -2 w`.
3. The formal elliptic logarithm `ellSeries A B ∈ ℚ[[z]]` satisfying
   `ℓ(z) = z + ∑_{n ≥ 5} (c_n / n) z^n` with `c_n ∈ ℤ` and `ℓ'(z) = omegaSeries A B`.
-/

namespace EllipticLog.FormalGroup

open PowerSeries

section Construction

/-- Recursive coefficient sequence of the formal-group power series `w(z) = z³ + A z w² + B w³`. -/
def wCoeff (A B : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 =>
    A * (∑ i : Fin (n + 4), wCoeff A B i.val * wCoeff A B (n + 3 - i.val)) +
    B * (∑ i : Fin (n + 4),
          ∑ j : Fin (n + 4 - i.val),
            if h : i.val + j.val = 0 then 0
            else wCoeff A B i.val * wCoeff A B j.val * wCoeff A B (n + 4 - i.val - j.val))
termination_by n => n
decreasing_by
  all_goals omega

@[simp] lemma wCoeff_zero (A B : ℤ) : wCoeff A B 0 = 0 := by simp [wCoeff]
@[simp] lemma wCoeff_one (A B : ℤ) : wCoeff A B 1 = 0 := by simp [wCoeff]
@[simp] lemma wCoeff_two (A B : ℤ) : wCoeff A B 2 = 0 := by simp [wCoeff]
@[simp] lemma wCoeff_three (A B : ℤ) : wCoeff A B 3 = 1 := by simp [wCoeff]

lemma wCoeff_four (A B : ℤ) : wCoeff A B 4 = 0 := by
  rw [wCoeff]; simp [Fin.sum_univ_succ]

lemma wCoeff_five (A B : ℤ) : wCoeff A B 5 = 0 := by
  rw [wCoeff]; simp [Fin.sum_univ_succ, wCoeff_four]

lemma wCoeff_six (A B : ℤ) : wCoeff A B 6 = 0 := by
  rw [wCoeff]; simp [Fin.sum_univ_succ, wCoeff_four, wCoeff_five]

lemma wCoeff_seven (A B : ℤ) : wCoeff A B 7 = A := by
  rw [wCoeff]; simp [Fin.sum_univ_succ, wCoeff_four, wCoeff_five, wCoeff_six]

/-- The integral formal-group power series `w(z) ∈ ℤ[[z]]`. -/
noncomputable def wSeries (A B : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (wCoeff A B)

@[simp] lemma coeff_wSeries (A B : ℤ) (n : ℕ) :
    PowerSeries.coeff n (wSeries A B) = wCoeff A B n :=
  PowerSeries.coeff_mk n (wCoeff A B)

@[simp] lemma constantCoeff_wSeries (A B : ℤ) :
    PowerSeries.constantCoeff (wSeries A B) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_wSeries, wCoeff_zero]

/-- Helper: `coeff n (f * g)` equals the `Fin (n + 1)` sum. -/
private lemma coeff_mul_eq_sum_fin (f g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i : Fin (n + 1), PowerSeries.coeff i.val f * PowerSeries.coeff (n - i.val) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
    ← Fin.sum_univ_eq_sum_range]

/-- Helper: `coeff n (w^2)` equals the `Fin (n + 1)` sum. -/
private lemma coeff_sq_eq_sum (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) =
      ∑ i : Fin (n + 1), PowerSeries.coeff i.val f * PowerSeries.coeff (n - i.val) f := by
  rw [sq, coeff_mul_eq_sum_fin]

/-- Helper: `coeff n (w^3)` equals the double `Fin` sum. -/
private lemma coeff_cube_eq_sum (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (f ^ 3) =
      ∑ i : Fin (n + 1),
        ∑ j : Fin (n + 1 - i.val),
          PowerSeries.coeff i.val f * PowerSeries.coeff j.val f *
            PowerSeries.coeff (n - i.val - j.val) f := by
  rw [pow_succ', coeff_mul_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_sq_eq_sum, Finset.mul_sum]
  have hsub : n - i.val + 1 = n + 1 - i.val := by omega
  let e : Fin (n - i.val + 1) ≃ Fin (n + 1 - i.val) := finCongr hsub
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
  ring

/-- Lemma 2.1(a): `wSeries A B` satisfies `w = z³ + A z w² + B w³` in `ℤ[[z]]`. -/
theorem wSeries_eq (A B : ℤ) :
    wSeries A B =
      X ^ 3 + C A * X * (wSeries A B) ^ 2 + C B * (wSeries A B) ^ 3 := by
  ext n
  match n with
  | 0 =>
    simp [map_add, coeff_X_pow, mul_assoc, coeff_cube_eq_sum]
  | 1 =>
    simp [map_add, coeff_X_pow, mul_assoc, coeff_sq_eq_sum, coeff_cube_eq_sum, Fin.sum_univ_succ]
  | 2 =>
    simp [map_add, coeff_X_pow, mul_assoc, coeff_sq_eq_sum, coeff_cube_eq_sum, Fin.sum_univ_succ]
  | 3 =>
    simp [map_add, coeff_X_pow, mul_assoc, coeff_sq_eq_sum, coeff_cube_eq_sum, Fin.sum_univ_succ]
  | n + 4 =>
    have hX3 : PowerSeries.coeff (n + 4) (X ^ 3 : PowerSeries ℤ) = 0 := by
      rw [coeff_X_pow]; simp
    have hmul1 : PowerSeries.coeff (n + 4) (C A * X * (wSeries A B) ^ 2) =
        A * PowerSeries.coeff (n + 3) ((wSeries A B) ^ 2) := by
      rw [mul_assoc, coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    have hmul2 : PowerSeries.coeff (n + 4) (C B * (wSeries A B) ^ 3) =
        B * PowerSeries.coeff (n + 4) ((wSeries A B) ^ 3) := by
      rw [coeff_C_mul]
    rw [map_add, map_add, hX3, zero_add, hmul1, hmul2,
      coeff_sq_eq_sum, coeff_cube_eq_sum, coeff_wSeries]
    simp only [coeff_wSeries, wCoeff]
    congr 1
    congr 1
    symm
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (n + 4 + 1 - (Fin.last (n + 4)).val),
        wCoeff A B (Fin.last (n + 4)).val * wCoeff A B j.val *
          wCoeff A B (n + 4 - (Fin.last (n + 4)).val - j.val) = 0 := by
      simp [Fin.last]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : n + 4 + 1 - i.castSucc.val = (n + 4 - i.val) + 1 := by
      simp only [Fin.val_castSucc]; omega
    let e : Fin (n + 4 + 1 - i.castSucc.val) ≃ Fin ((n + 4 - i.val) + 1) := finCongr hsub
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
    have hlastj : wCoeff A B i.castSucc.val *
        wCoeff A B ((e.symm (Fin.last (n + 4 - i.val))).val) *
        wCoeff A B (n + 4 - i.castSucc.val - (e.symm (Fin.last (n + 4 - i.val))).val) = 0 := by
      have hz : n + 4 - i.castSucc.val - (e.symm (Fin.last (n + 4 - i.val))).val = 0 := by
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, Fin.val_castSucc]
        omega
      rw [hz, wCoeff_zero, mul_zero]
    rw [hlastj, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
    split_ifs with h
    · have hi0 : i.val = 0 := by omega
      have hwi : wCoeff A B i.val = 0 := by rw [hi0]; exact wCoeff_zero A B
      rw [hwi, zero_mul, zero_mul]
    · rfl

/-- Uniqueness in Lemma 2.1(a): any `u ∈ ℤ[[z]]` with `u(0) = 0` solving `u = z³ + A z u² + B u³`
    equals `wSeries A B`. -/
theorem wSeries_unique (A B : ℤ) (u : PowerSeries ℤ) (hu0 : PowerSeries.constantCoeff u = 0)
    (hu : u = X ^ 3 + C A * X * u ^ 2 + C B * u ^ 3) :
    u = wSeries A B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc : PowerSeries.coeff n u =
        PowerSeries.coeff n (X ^ 3 + C A * X * u ^ 2 + C B * u ^ 3) :=
      congrArg (PowerSeries.coeff n) hu
    have hcW : PowerSeries.coeff n (wSeries A B) =
        PowerSeries.coeff n (X ^ 3 + C A * X * (wSeries A B) ^ 2 + C B * (wSeries A B) ^ 3) :=
      congrArg (PowerSeries.coeff n) (wSeries_eq A B)
    rw [hc, hcW, map_add, map_add, map_add, map_add]
    congr 1
    · congr 1
      rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul]
      cases n with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          coeff_sq_eq_sum, coeff_sq_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih i.val (by omega), ih (m - i.val) (by omega)]
    · rw [coeff_C_mul, coeff_C_mul, coeff_cube_eq_sum, coeff_cube_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hu_zero : PowerSeries.coeff 0 u = 0 := by
        rwa [PowerSeries.coeff_zero_eq_constantCoeff]
      have hw_zero : PowerSeries.coeff 0 (wSeries A B) = 0 := by simp
      by_cases h1 : i.val = 0
      · have hu1 : PowerSeries.coeff i.val u = 0 := by rw [h1]; exact hu_zero
        have hw1 : PowerSeries.coeff i.val (wSeries A B) = 0 := by rw [h1]; exact hw_zero
        rw [hu1, hw1, zero_mul, zero_mul, zero_mul, zero_mul]
      · by_cases h2 : j.val = 0
        · have hu2 : PowerSeries.coeff j.val u = 0 := by rw [h2]; exact hu_zero
          have hw2 : PowerSeries.coeff j.val (wSeries A B) = 0 := by rw [h2]; exact hw_zero
          rw [hu2, hw2, mul_zero, zero_mul, mul_zero, zero_mul]
        · by_cases h3 : n - i.val - j.val = 0
          · rw [h3, hu_zero, hw_zero, mul_zero, mul_zero]
          · rw [ih i.val (by omega), ih j.val (by omega), ih (n - i.val - j.val) (by omega)]

/-- The denominator `1 - 2 A z w(z) - 3 B w(z)²` of the invariant differential `ω_E`. -/
noncomputable def omegaDenom (A B : ℤ) : PowerSeries ℤ :=
  1 - 2 * C A * X * wSeries A B - 3 * C B * (wSeries A B) ^ 2

@[simp] lemma constantCoeff_omegaDenom (A B : ℤ) :
    PowerSeries.constantCoeff (omegaDenom A B) = 1 := by
  unfold omegaDenom
  simp [map_sub, map_mul, map_pow]

lemma isUnit_omegaDenom (A B : ℤ) : IsUnit (omegaDenom A B) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_omegaDenom]
  exact isUnit_one

/-- The integral power series `(1 - 2 A z w(z) - 3 B w(z)²)⁻¹ ∈ ℤ[[z]]`. -/
noncomputable def omegaSeries (A B : ℤ) : PowerSeries ℤ :=
  ↑((isUnit_omegaDenom A B).unit⁻¹)

lemma omegaDenom_mul_omegaSeries (A B : ℤ) :
    omegaDenom A B * omegaSeries A B = 1 :=
  (isUnit_omegaDenom A B).mul_val_inv

@[simp] lemma constantCoeff_omegaSeries (A B : ℤ) :
    PowerSeries.constantCoeff (omegaSeries A B) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (omegaDenom_mul_omegaSeries A B)
  simp [map_mul, constantCoeff_omegaDenom] at h
  exact h

/-- Lemma 2.1(b): Exact formal differential identity
    `(w - z w') (1 - 2 A z w - 3 B w²) = -2 w` in `ℤ[[z]]`. -/
theorem formal_differential_identity (A B : ℤ) :
    (wSeries A B - X * PowerSeries.derivative (wSeries A B)) * omegaDenom A B =
      -(2 * wSeries A B) := by
  set w := wSeries A B
  have hw : w = X ^ 3 + C A * X * w ^ 2 + C B * w ^ 3 := wSeries_eq A B
  have hd : PowerSeries.derivative w =
      3 * X ^ 2 + C A * w ^ 2 + 2 * C A * X * w * PowerSeries.derivative w +
        3 * C B * w ^ 2 * PowerSeries.derivative w := by
    have h1 := congrArg PowerSeries.derivative hw
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, PowerSeries.derivative_C] at h1
    linear_combination h1
  have hdw : PowerSeries.derivative w * omegaDenom A B = 3 * X ^ 2 + C A * w ^ 2 := by
    unfold omegaDenom
    linear_combination hd
  have hmain : X * (3 * X ^ 2 + C A * w ^ 2) = w * (2 + omegaDenom A B) := by
    unfold omegaDenom
    linear_combination -3 * hw
  calc
    (w - X * PowerSeries.derivative w) * omegaDenom A B
      = w * omegaDenom A B - X * (PowerSeries.derivative w * omegaDenom A B) := by ring
    _ = w * omegaDenom A B - X * (3 * X ^ 2 + C A * w ^ 2) := by rw [hdw]
    _ = w * omegaDenom A B - w * (2 + omegaDenom A B) := by rw [hmain]
    _ = -(2 * w) := by ring

/-- Lemma 2.1(b): `omegaDenom A B` starts with `1 + O(z⁴)`. -/
lemma coeff_omegaDenom_one_to_three (A B : ℤ) :
    PowerSeries.coeff 1 (omegaDenom A B) = 0 ∧
    PowerSeries.coeff 2 (omegaDenom A B) = 0 ∧
    PowerSeries.coeff 3 (omegaDenom A B) = 0 := by
  have h1 : PowerSeries.coeff 1 (omegaDenom A B) = 0 := by
    unfold omegaDenom
    simp [map_sub, mul_assoc, coeff_sq_eq_sum, Fin.sum_univ_succ]
  have h2 : PowerSeries.coeff 2 (omegaDenom A B) = 0 := by
    unfold omegaDenom
    simp [map_sub, mul_assoc, coeff_sq_eq_sum, Fin.sum_univ_succ]
  have h3 : PowerSeries.coeff 3 (omegaDenom A B) = 0 := by
    unfold omegaDenom
    simp [map_sub, mul_assoc, coeff_sq_eq_sum, Fin.sum_univ_succ]
  exact ⟨h1, h2, h3⟩

/-- Lemma 2.1(b): `omegaSeries A B` starts with `1 + O(z⁴)`. -/
lemma coeff_omegaSeries_one_to_three (A B : ℤ) :
    PowerSeries.coeff 1 (omegaSeries A B) = 0 ∧
    PowerSeries.coeff 2 (omegaSeries A B) = 0 ∧
    PowerSeries.coeff 3 (omegaSeries A B) = 0 := by
  obtain ⟨hd1, hd2, hd3⟩ := coeff_omegaDenom_one_to_three A B
  have hmul := omegaDenom_mul_omegaSeries A B
  have hd0 : PowerSeries.coeff 0 (omegaDenom A B) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaDenom]
  have hs0 : PowerSeries.coeff 0 (omegaSeries A B) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaSeries]
  have hc1 : PowerSeries.coeff 1 (omegaSeries A B) = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    rw [coeff_mul_eq_sum_fin] at h
    simp [Fin.sum_univ_succ, hd0, hd1, hs0] at h
    exact h
  have hc2 : PowerSeries.coeff 2 (omegaSeries A B) = 0 := by
    have h := congrArg (PowerSeries.coeff 2) hmul
    rw [coeff_mul_eq_sum_fin] at h
    simp [Fin.sum_univ_succ, hd0, hd1, hd2, hs0, hc1] at h
    exact h
  have hc3 : PowerSeries.coeff 3 (omegaSeries A B) = 0 := by
    have h := congrArg (PowerSeries.coeff 3) hmul
    rw [coeff_mul_eq_sum_fin] at h
    simp [Fin.sum_univ_succ, hd0, hd1, hd2, hd3, hs0, hc1, hc2] at h
    exact h
  exact ⟨hc1, hc2, hc3⟩

/-- Lemma 2.1(c): The formal elliptic logarithm `ℓ(z) = ∫₀^z ω_E ∈ ℚ[[z]]`. -/
noncomputable def ellSeries (A B : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else ((PowerSeries.coeff (n - 1) (omegaSeries A B) : ℤ) : ℚ) / (n : ℚ)

@[simp] lemma coeff_ellSeries_zero (A B : ℤ) :
    PowerSeries.coeff 0 (ellSeries A B) = 0 := by
  simp [ellSeries]

@[simp] lemma coeff_ellSeries_succ (A B : ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (ellSeries A B) =
      ((PowerSeries.coeff n (omegaSeries A B) : ℤ) : ℚ) / (n + 1 : ℚ) := by
  simp [ellSeries]

lemma coeff_ellSeries_one (A B : ℤ) :
    PowerSeries.coeff 1 (ellSeries A B) = 1 := by
  rw [coeff_ellSeries_succ, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_omegaSeries]
  norm_num

lemma coeff_ellSeries_two_to_four (A B : ℤ) :
    PowerSeries.coeff 2 (ellSeries A B) = 0 ∧
    PowerSeries.coeff 3 (ellSeries A B) = 0 ∧
    PowerSeries.coeff 4 (ellSeries A B) = 0 := by
  obtain ⟨h1, h2, h3⟩ := coeff_omegaSeries_one_to_three A B
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_ellSeries_succ, h1]; simp
  · rw [coeff_ellSeries_succ, h2]; simp
  · rw [coeff_ellSeries_succ, h3]; simp

/-- Exact formal derivative `d/dz ℓ(z) = omegaSeries A B` in `ℚ[[z]]`. -/
theorem derivative_ellSeries (A B : ℤ) :
    PowerSeries.derivative (ellSeries A B) =
      (omegaSeries A B).map (Int.castRingHom ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_ellSeries_succ, PowerSeries.coeff_map]
  simp only [eq_intCast]
  have hne : (n + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hne]

end Construction

end EllipticLog.FormalGroup
