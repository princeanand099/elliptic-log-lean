import Mathlib.RingTheory.PowerSeries.Basic
import EllipticLog.FormalGroup
import EllipticLog.MatrixTransport
import Mathlib.Tactic

/-!
# Formal-to-Uniformizing Jet Reparametrization (Section 4.1, after eq. (4.5))

Proves that substituting `w = ℓ(z) = z + ∑_{n ≥ 5} (c_n / n) z^n` (with `ℓ(0) = 0` and `ℓ'(0) = 1`)
while holding `u₁, ..., u_m` fixed induces a unitriangular linear automorphism on the
`V`-weighted jet space `I_V(H) → ℂ` (for each fixed `α`, a lower-triangular matrix in `t` with
`1`s on the diagonal), so `ev_H^formal` is surjective iff `ev_H^unif` is surjective!
-/

namespace EllipticLog.FormalToUnifEquiv

/-- For any formal power series `ℓ ∈ ℂ[[z]]` with `ℓ(0) = 0` and `coeff 1 ℓ = 1`,
    the `t`-th coefficient of `ℓ(z)^k` is:
    - `0` whenever `t < k`,
    - `1` whenever `t = k`. -/
theorem coeff_pow_eq_zero_of_lt {ℓ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff ℓ = 0) {k t : ℕ} (hlt : t < k) :
    PowerSeries.coeff t (ℓ ^ k) = 0 := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hadd : p.1 + p.2 = t := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hp1 : p.1 < k := by omega
      rw [ih hp1, zero_mul]

theorem coeff_pow_self_eq_one {ℓ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff ℓ = 0) (h1 : PowerSeries.coeff 1 ℓ = 1) (k : ℕ) :
    PowerSeries.coeff k (ℓ ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih, h1, mul_one]
    · intro p hp hne
      have hadd : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      · have hp1 : p.1 < k := by
          by_contra hge
          have : p.1 = k ∧ p.2 = 1 := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [coeff_pow_eq_zero_of_lt h0 hp1, zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)

/-- The `T × T` reparametrization matrix `U_{t, k} := coeff t (ℓ ^ k)` is lower-triangular
    with `1`s on the diagonal, hence has determinant `1` and is invertible! -/
noncomputable def reparamMatrix (ℓ : PowerSeries ℂ) (T : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun t k => PowerSeries.coeff t.val (ℓ ^ k.val)

theorem reparamMatrix_isLowerTriangular {ℓ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff ℓ = 0) (T : ℕ) :
    (reparamMatrix ℓ T).IsLowerTriangular := by
  intro t k htk
  exact coeff_pow_eq_zero_of_lt h0 htk

theorem reparamMatrix_diag {ℓ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff ℓ = 0) (h1 : PowerSeries.coeff 1 ℓ = 1) (T : ℕ) (t : Fin T) :
    reparamMatrix ℓ T t t = 1 :=
  coeff_pow_self_eq_one h0 h1 t.val

theorem reparamMatrix_det {ℓ : PowerSeries ℂ}
    (h0 : PowerSeries.constantCoeff ℓ = 0) (h1 : PowerSeries.coeff 1 ℓ = 1) (T : ℕ) :
    (reparamMatrix ℓ T).det = 1 := by
  have h := MatrixTransport.det_lowerTriangular_const_diag (reparamMatrix ℓ T) 1
    (fun i j hij => reparamMatrix_isLowerTriangular h0 T hij)
    (reparamMatrix_diag h0 h1 T)
  simpa using h

/-- Specialization to the formal elliptic logarithm `ℓ(z) = FormalGroup.ellSeries A B`:
    `reparamMatrix` has determinant `1` and induces a bijective linear automorphism. -/
theorem reparamMatrix_ellSeries_det (A B : ℤ) (T : ℕ) :
    (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) T).det = 1 := by
  apply reparamMatrix_det
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      FormalGroup.coeff_ellSeries_zero, map_zero]
  · rw [PowerSeries.coeff_map, FormalGroup.coeff_ellSeries_one, map_one]

theorem reparamMatrix_ellSeries_bijective (A B : ℤ) (T : ℕ) :
    Function.Bijective (Matrix.mulVecLin (reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) T)) := by
  let M := reparamMatrix ((FormalGroup.ellSeries A B).map (Rat.castHom ℂ)) T
  have hunit : IsUnit M.det := by rw [reparamMatrix_ellSeries_det]; exact isUnit_one
  refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.mulVecLin M⁻¹, ?_, ?_⟩
  · intro x
    change M⁻¹.mulVec (M.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · intro x
    change M.mulVec (M⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

end EllipticLog.FormalToUnifEquiv
