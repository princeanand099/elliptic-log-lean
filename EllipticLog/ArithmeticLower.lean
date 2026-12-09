import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Truncated-Logarithm Denominator Clearing and Arithmetic Lower Bound (Sections 5.1 & 5.3)

This file formalizes the arithmetic denominator-clearing machinery and the arithmetic lower bound
(Proposition 5.3) of *Irrationality Exponents of Real Elliptic Logarithms*:

1. **Chebyshev `lcmUpto` divisibility, logarithmic upper bound, and truncated-logarithm clearing**
   (Section 5.1):
   - `dvd_lcmUpto`: for `1 ≤ n ≤ N`, `n ∣ Nat.lcmUpto N`.
   - `log_lcmUpto_le`: `Real.log (Nat.lcmUpto N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ)` via Mathlib's
     `Chebyshev.psi_eq_log_lcmUpto` and `Chebyshev.psi_le_const_mul_self`.
   - `lcmUpto_smul_truncLogPoly_mem_int`: for any `c : ℕ → ℤ`, multiplying the truncated logarithm
     polynomial `G_N(z) = ∑_{n=1}^N (c n / n) z^n ∈ ℚ[z]` by `Nat.lcmUpto N` yields a polynomial
     in `ℤ[z]`.
   - `polar_degree_le_floor`: `a₀ + b ≤ ⌊H / (2 w₀)⌋₊` whenever `b ≤ 1` and
     `w₀ * (2 a₀ + 3 b) ≤ H`.

2. **Multinomial denominator-clearing lemma** (Section 5.3):
   - `mvPoly_coeff_prod_C_add_X_pow`: exact extraction of `[u^α] ∏_i (c_i + u_i)^{a_i}` in
     `MvPolynomial (Fin m) S`.
   - `multinomial_denominator_clearing`: for `α_i ≤ a_i`, `p_i, q_i ∈ ℤ` (`q_i ≠ 0`), `λ ∈ R`,
     and `d_i * G_i ∈ ℤ[z]`, multiplying `[u^α] ∏_i (λ (p_i / q_i) + G_i(z) + u_i)^{a_i}` by
     `∏_i (q_i^{a_i - α_i} * d_i^{a_i})` yields a polynomial in `R[z]`.

3. **Arithmetic lower bound (Proposition 5.3)**:
   - `arith_lower_bound_general`: general Chebyshev constant `C_cheb ≥ 0` form.
   - `arith_lower_bound_log3`: specialization to `C_cheb = Real.log 3` under the Rosser–Schoenfeld
     hypothesis `log d_{N_i} ≤ (log 3) * N_i`.
   - `arith_lower_bound_unconditional`: unconditional specialization using `Nat.lcmUpto` and
     Mathlib's `Chebyshev.psi_le_const_mul_self` constant `Real.log 4 + 4`.
-/

namespace EllipticLog.ArithmeticLower

open Finset BigOperators

/-! ## Section 1: Chebyshev `lcmUpto` and truncated logarithm clearing -/

section ChebyshevClearing

/-- For every `N ≥ 1` and `1 ≤ n ≤ N`, `n` divides `Nat.lcmUpto N`. -/
theorem dvd_lcmUpto {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) : n ∣ Nat.lcmUpto N := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

/-- Unconditional Chebyshev upper bound on `log (lcm(1, ..., N))` using Mathlib's
`Chebyshev.psi_eq_log_lcmUpto` and `Chebyshev.psi_le_const_mul_self`. -/
theorem log_lcmUpto_le (N : ℕ) :
    Real.log (Nat.lcmUpto N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

/-- The truncated logarithm polynomial `G_N(z) = ∑_{n=1}^{N} (c n / n) z^n ∈ ℚ[z]`. -/
noncomputable def truncLogPoly (c : ℕ → ℤ) (N : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Finset.Icc 1 N, Polynomial.C ((c n : ℚ) / (n : ℚ)) * Polynomial.X ^ n

/-- The cleared integer polynomial `(lcm(1, ..., N)) · G_N(z) ∈ ℤ[z]`. -/
noncomputable def clearedTruncLogPoly (c : ℕ → ℤ) (N : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.Icc 1 N,
    Polynomial.C (c n * ((Nat.lcmUpto N / n : ℕ) : ℤ)) * Polynomial.X ^ n

/-- Explicit identification of `(Nat.lcmUpto N : ℚ) • truncLogPoly c N` with the cast of
`clearedTruncLogPoly c N`. -/
theorem map_clearedTruncLogPoly (c : ℕ → ℤ) (N : ℕ) :
    (clearedTruncLogPoly c N).map (Int.castRingHom ℚ) =
      (Nat.lcmUpto N : ℚ) • truncLogPoly c N := by
  unfold clearedTruncLogPoly truncLogPoly
  rw [Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  have hdvd : n ∣ Nat.lcmUpto N := dvd_lcmUpto hn1 hnN
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  have hmul : ((Nat.lcmUpto N / n : ℕ) : ℚ) * (n : ℚ) = (Nat.lcmUpto N : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  rw [eq_intCast, Int.cast_mul, Int.cast_natCast]
  congr 1
  field_simp [hn0]
  rw [mul_assoc, hmul, mul_comm]

/-- Multiplying the truncated logarithm polynomial `G_N(z) = ∑_{n=1}^{N} (c n / n) z^n ∈ ℚ[z]`
by `Nat.lcmUpto N` yields a polynomial with integer coefficients. -/
theorem lcmUpto_smul_truncLogPoly_mem_int (c : ℕ → ℤ) (N : ℕ) :
    ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) = (Nat.lcmUpto N : ℚ) • truncLogPoly c N :=
  ⟨clearedTruncLogPoly c N, map_clearedTruncLogPoly c N⟩

/-- Section 5.1 polar degree bound: if `b ≤ 1` and `w₀ * (2 * a₀ + 3 * b) ≤ H` with `w₀ > 0`,
then `a₀ + b ≤ ⌊H / (2 * w₀)⌋₊`. -/
theorem polar_degree_le_floor {a₀ b : ℕ} {w₀ H : ℝ}
    (hw₀ : 0 < w₀) (hb : b ≤ 1) (hwt : w₀ * (2 * (a₀ : ℝ) + 3 * (b : ℝ)) ≤ H) :
    a₀ + b ≤ ⌊H / (2 * w₀)⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  push_cast
  nlinarith

end ChebyshevClearing

/-! ## Section 2: Multinomial denominator-clearing lemma -/

section MultinomialClearing

/-- Product of monomials in `MvPolynomial` equals the monomial with summed exponent and
multiplied coefficients. -/
private lemma mvPoly_prod_monomial {σ S : Type*} [CommSemiring S] {ι : Type*}
    (s : Finset ι) (e : ι → σ →₀ ℕ) (r : ι → S) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (r i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
        MvPolynomial.monomial_mul_monomial]

/-- Extracting the `[u^α]` coefficient from `∏ i, (c i + u_i)^{a i}` in
`MvPolynomial (Fin m) S`. -/
theorem mvPoly_coeff_prod_C_add_X_pow {S : Type*} [CommSemiring S] {m : ℕ}
    (c : Fin m → S) (a α : Fin m → ℕ) (hα : ∀ i, α i ≤ a i) :
    (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).coeff
      (Finsupp.equivFunOnFinite.symm α) =
      ∏ i : Fin m, ((a i).choose (α i) : S) * (c i) ^ (a i - α i) := by
  have hfactor : ∀ i : Fin m,
      (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i) =
        ∑ k ∈ Finset.range (a i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (((a i).choose k : S) * (c i) ^ (a i - k)) := by
    intro i
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, MvPolynomial.X_pow_eq_monomial, mul_assoc,
      ← map_natCast MvPolynomial.C, ← map_mul, mul_comm (MvPolynomial.monomial _ _),
      MvPolynomial.C_mul_monomial, mul_one, mul_comm ((c i) ^ _)]
  simp_rw [hfactor]
  rw [Finset.prod_sum, MvPolynomial.coeff_sum]
  let αf : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
  let α_pi : ∀ i ∈ (Finset.univ : Finset (Fin m)), ℕ := fun i _ => α i
  have hsum_single : ∀ (f : Fin m → ℕ),
      (∑ i : Fin m, Finsupp.single i (f i)) = Finsupp.equivFunOnFinite.symm f := by
    intro f
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single α_pi]
  · have h1 :
        (∏ i ∈ (Finset.univ : Finset (Fin m)).attach,
          MvPolynomial.monomial (Finsupp.single i.1 (α_pi i.1 i.2))
            (((a i.1).choose (α_pi i.1 i.2) : S) * (c i.1) ^ (a i.1 - α_pi i.1 i.2))) =
        ∏ i : Fin m, MvPolynomial.monomial (Finsupp.single i (α i))
          (((a i).choose (α i) : S) * (c i) ^ (a i - α i)) :=
      Finset.prod_attach Finset.univ (fun i =>
        MvPolynomial.monomial (Finsupp.single i (α i))
          (((a i).choose (α i) : S) * (c i) ^ (a i - α i)))
    rw [h1, mvPoly_prod_monomial, hsum_single α, MvPolynomial.coeff_monomial]
    simp
  · intro g _ hne
    have h1 :
        (∏ i ∈ (Finset.univ : Finset (Fin m)).attach,
          MvPolynomial.monomial (Finsupp.single i.1 (g i.1 i.2))
            (((a i.1).choose (g i.1 i.2) : S) * (c i.1) ^ (a i.1 - g i.1 i.2))) =
        ∏ i : Fin m, MvPolynomial.monomial (Finsupp.single i (g i (Finset.mem_univ i)))
          (((a i).choose (g i (Finset.mem_univ i)) : S) *
            (c i) ^ (a i - g i (Finset.mem_univ i))) :=
      Finset.prod_attach Finset.univ (fun i =>
        MvPolynomial.monomial (Finsupp.single i (g i (Finset.mem_univ i)))
          (((a i).choose (g i (Finset.mem_univ i)) : S) *
            (c i) ^ (a i - g i (Finset.mem_univ i))))
    rw [h1, mvPoly_prod_monomial, hsum_single, MvPolynomial.coeff_monomial]
    simp only [EmbeddingLike.apply_eq_iff_eq, ite_eq_right_iff]
    intro heq
    exfalso
    apply hne
    funext i hi
    exact congrFun heq i
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_pi]
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hα i))

/-- Single-factor denominator-clearing identity: if `d · G = H` in `ℤ[z]` and `α ≤ a`, then
multiplying `(q^{a - α} * d^a) * C(a, α) * (λ (p/q) + G(z))^{a - α}` clears all denominators
and yields the image of an explicit polynomial in `R[z]`. -/
theorem single_factor_denominator_clearing
    {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (ι : R →+* K) (lam : R) (p q d : ℤ) (hq : q ≠ 0)
    (a α : ℕ) (hα : α ≤ a)
    (G : Polynomial ℚ) (H : Polynomial ℤ)
    (hG : H.map (Int.castRingHom ℚ) = (d : ℚ) • G) :
    Polynomial.C ((q : K) ^ (a - α) * (d : K) ^ a) *
      (((a.choose α : Polynomial K) *
        (Polynomial.C (ι lam * ((p : K) / (q : K))) + G.map (Rat.castHom K)) ^ (a - α))) =
    (Polynomial.C ((d : R) ^ α * (a.choose α : R)) *
      (Polynomial.C (lam * (p : R) * (d : R)) +
        Polynomial.C (q : R) * H.map (Int.castRingHom R)) ^ (a - α)).map ι := by
  have hqK : (q : K) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hHmap : H.map (Int.castRingHom K) = Polynomial.C (d : K) * G.map (Rat.castHom K) := by
    have hcomp : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      RingHom.eq_intCast' _
    calc
      H.map (Int.castRingHom K)
          = (H.map (Int.castRingHom ℚ)).map (Rat.castHom K) := by
              rw [Polynomial.map_map, hcomp]
      _ = ((d : ℚ) • G).map (Rat.castHom K) := by rw [hG]
      _ = Polynomial.C (d : K) * G.map (Rat.castHom K) := by
              rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]
              simp
  have hcompR : ι.comp (Int.castRingHom R) = Int.castRingHom K := RingHom.eq_intCast' _
  have hd_split : (d : K) ^ a = (d : K) ^ α * (d : K) ^ (a - α) := by
    rw [← pow_add, Nat.add_sub_cancel' hα]
  have hbase :
      Polynomial.C ((q : K) * (d : K)) *
        (Polynomial.C (ι lam * ((p : K) / (q : K))) + G.map (Rat.castHom K)) =
      Polynomial.C (ι lam * (p : K) * (d : K)) +
        Polynomial.C (q : K) * H.map (Int.castRingHom K) := by
    rw [mul_add, ← Polynomial.C_mul, hHmap, ← mul_assoc]
    congr 1
    · congr 1
      field_simp [hqK]
    · rw [Polynomial.C_mul, mul_assoc]
  have hpow :
      Polynomial.C ((q : K) ^ (a - α) * (d : K) ^ (a - α)) *
        (Polynomial.C (ι lam * ((p : K) / (q : K))) + G.map (Rat.castHom K)) ^ (a - α) =
      (Polynomial.C (ι lam * (p : K) * (d : K)) +
        Polynomial.C (q : K) * H.map (Int.castRingHom K)) ^ (a - α) := by
    rw [← mul_pow, Polynomial.C_pow, ← mul_pow, hbase]
  have hrhs :
      (Polynomial.C ((d : R) ^ α * (a.choose α : R)) *
        (Polynomial.C (lam * (p : R) * (d : R)) +
          Polynomial.C (q : R) * H.map (Int.castRingHom R)) ^ (a - α)).map ι =
      Polynomial.C ((d : K) ^ α * (a.choose α : K)) *
        (Polynomial.C (ι lam * (p : K) * (d : K)) +
          Polynomial.C (q : K) * H.map (Int.castRingHom K)) ^ (a - α) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcompR]
    simp only [map_mul, map_pow, map_intCast, map_natCast]
  rw [hrhs, hd_split]
  calc
    Polynomial.C ((q : K) ^ (a - α) * ((d : K) ^ α * (d : K) ^ (a - α))) *
        ((a.choose α : Polynomial K) *
          (Polynomial.C (ι lam * ((p : K) / (q : K))) + G.map (Rat.castHom K)) ^ (a - α))
      = Polynomial.C ((d : K) ^ α * (a.choose α : K)) *
          (Polynomial.C ((q : K) ^ (a - α) * (d : K) ^ (a - α)) *
            (Polynomial.C (ι lam * ((p : K) / (q : K))) + G.map (Rat.castHom K)) ^ (a - α)) := by
          simp only [Polynomial.C_mul, Polynomial.C_eq_natCast]
          ring
    _ = Polynomial.C ((d : K) ^ α * (a.choose α : K)) *
          (Polynomial.C (ι lam * (p : K) * (d : K)) +
            Polynomial.C (q : K) * H.map (Int.castRingHom K)) ^ (a - α) := by
          rw [hpow]

/-- **Multinomial denominator-clearing lemma (Section 5.3):**
For any `a_i, α_i ∈ ℕ` with `α_i ≤ a_i`, `p_i, q_i ∈ ℤ` (`q_i ≠ 0`), `λ ∈ R` (mapped into a
characteristic-zero field `K` via `ι : R →+* K`), and `G_i ∈ ℚ[z]` with `d_i · G_i ∈ ℤ[z]`,
multiplying `[u^α] ∏_i (λ (p_i / q_i) + G_i(z) + u_i)^{a_i}` by
`∏_i (q_i^{a_i - α_i} * d_i^{a_i})` yields a polynomial in `R[z]`. -/
theorem multinomial_denominator_clearing
    {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (ι : R →+* K) {m : ℕ} (lam : R)
    (p q d : Fin m → ℤ) (hq : ∀ i, q i ≠ 0)
    (a α : Fin m → ℕ) (hα : ∀ i, α i ≤ a i)
    (G : Fin m → Polynomial ℚ) (H : Fin m → Polynomial ℤ)
    (hG : ∀ i, (H i).map (Int.castRingHom ℚ) = (d i : ℚ) • G i) :
    ∃ P : Polynomial R,
      P.map ι =
        Polynomial.C (∏ i : Fin m, (q i : K) ^ (a i - α i) * (d i : K) ^ (a i)) *
          (∏ i : Fin m,
            (MvPolynomial.C
              (Polynomial.C (ι lam * ((p i : K) / (q i : K))) +
                (G i).map (Rat.castHom K)) + MvPolynomial.X i) ^ (a i)).coeff
            (Finsupp.equivFunOnFinite.symm α) := by
  refine ⟨∏ i : Fin m,
    Polynomial.C ((d i : R) ^ (α i) * ((a i).choose (α i) : R)) *
      (Polynomial.C (lam * (p i : R) * (d i : R)) +
        Polynomial.C (q i : R) * (H i).map (Int.castRingHom R)) ^ (a i - α i), ?_⟩
  rw [mvPoly_coeff_prod_C_add_X_pow _ a α hα, Polynomial.map_prod, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (single_factor_denominator_clearing ι lam (p i) (q i) (d i) (hq i)
    (a i) (α i) (hα i) (G i) (H i) (hG i)).symm

/-- Explicit multinomial sum identity matching Section 5.3 of the manuscript:
`∏_i (q_i^{a_i - α_i} d_i^{a_i}) * [u^α] ∏_i (λ (p_i/q_i) + G_i(z) + u_i)^{a_i}` equals the
sum over `r_i ≤ a_i - α_i` of
`∏_i q_i^{r_i} d_i^{a_i - r_i} C(a_i, α_i) C(a_i - α_i, r_i) (λ p_i)^{a_i - α_i - r_i} (d_i G_i(z))^{r_i}`
in `R[z]`. -/
theorem single_factor_multinomial_sum_eq
    {R : Type*} [CommRing R] (lam : R) (p q d : ℤ)
    (a α : ℕ) (hα : α ≤ a) (H : Polynomial ℤ) :
    Polynomial.C ((d : R) ^ α * (a.choose α : R)) *
      (Polynomial.C (lam * (p : R) * (d : R)) +
        Polynomial.C (q : R) * H.map (Int.castRingHom R)) ^ (a - α) =
    ∑ r ∈ Finset.range (a - α + 1),
      Polynomial.C ((q : R) ^ r * (d : R) ^ (a - r) *
        (a.choose α : R) * ((a - α).choose r : R) *
        (lam * (p : R)) ^ (a - α - r)) *
      (H.map (Int.castRingHom R)) ^ r := by
  rw [add_comm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ a - α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow_d : (d : R) ^ α * (d : R) ^ (a - α - r) = (d : R) ^ (a - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
  have hsplit : (lam * (p : R) * (d : R)) ^ (a - α - r) =
      (lam * (p : R)) ^ (a - α - r) * (d : R) ^ (a - α - r) := mul_pow _ _ _
  rw [hsplit]
  calc
    Polynomial.C ((d : R) ^ α * ↑(a.choose α)) *
        (Polynomial.C ((q : R) ^ r) * (H.map (Int.castRingHom R)) ^ r *
          Polynomial.C ((lam * (p : R)) ^ (a - α - r) * (d : R) ^ (a - α - r)) *
          Polynomial.C ↑((a - α).choose r))
      = Polynomial.C ((q : R) ^ r * ((d : R) ^ α * (d : R) ^ (a - α - r)) *
          ↑(a.choose α) * ↑((a - α).choose r) * (lam * (p : R)) ^ (a - α - r)) *
          (H.map (Int.castRingHom R)) ^ r := by
          simp only [Polynomial.C_mul]
          ring
    _ = Polynomial.C ((q : R) ^ r * (d : R) ^ (a - r) *
          ↑(a.choose α) * ↑((a - α).choose r) * (lam * (p : R)) ^ (a - α - r)) *
          (H.map (Int.castRingHom R)) ^ r := by
          rw [hpow_d]

end MultinomialClearing

/-! ## Section 3: Proposition 5.3 (Arithmetic lower bound) -/

section ArithmeticLowerBound

/-- **Proposition 5.3 (general Chebyshev constant form):**
Given `M_H ≥ 1` rows and `M_H` columns with weights `1 ≤ w_1 ≤ w_2 ≤ ... ≤ w_m`,
`log q_i ∈ (w_i - 1, w_i]`, `w · a ≤ H`, `w · α ≤ H`, `N_i = ⌈κ_0 w_i⌉`,
`log d_i ≤ C_cheb * N_i`, and the scaled-determinant integrality lower bound
`1 ≤ |Δ_H| * (∏_{col} ∏_i (q_i d_i)^{a_i}) / (∏_{row} ∏_i q_i^{α_i})`,
we have
`Real.log |Δ_H| / (M_H * H) ≥ -(1 - W_H) - κ_0 * C_cheb - (1 + C_cheb) / w_1`. -/
theorem arith_lower_bound_general
    {m M_H : ℕ} (hm : 0 < m) (hMH : 1 ≤ M_H)
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (hRow : Fintype.card Row = M_H) (hCol : Fintype.card Col = M_H)
    (w q d : Fin m → ℝ)
    (hw1 : 1 ≤ w ⟨0, hm⟩)
    (hw_le : ∀ i : Fin m, w ⟨0, hm⟩ ≤ w i)
    (hq_pos : ∀ i : Fin m, 0 < q i)
    (hq_lower : ∀ i : Fin m, w i - 1 < Real.log (q i))
    (hq_upper : ∀ i : Fin m, Real.log (q i) ≤ w i)
    (hd_pos : ∀ i : Fin m, 0 < d i)
    (κ₀ C_cheb H : ℝ) (hκ₀ : 0 ≤ κ₀) (hC : 0 ≤ C_cheb) (hH : 0 < H)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, N i = ⌈κ₀ * w i⌉₊)
    (hd_bound : ∀ i : Fin m, Real.log (d i) ≤ C_cheb * (N i : ℝ))
    (α : Row → Fin m → ℕ) (a : Col → Fin m → ℕ)
    (hα : ∀ r : Row, ∑ i : Fin m, w i * (α r i : ℝ) ≤ H)
    (ha : ∀ c : Col, ∑ i : Fin m, w i * (a c i : ℝ) ≤ H)
    (Δ_H : ℝ) (hΔ : Δ_H ≠ 0)
    (hdet : 1 ≤ |Δ_H| * (∏ c : Col, ∏ i : Fin m, (q i * d i) ^ (a c i)) /
      (∏ r : Row, ∏ i : Fin m, (q i) ^ (α r i))) :
    let W_H : ℝ := (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) / ((M_H : ℝ) * H);
    -(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w ⟨0, hm⟩ ≤
      Real.log |Δ_H| / ((M_H : ℝ) * H) := by
  intro W_H
  set w₁ : ℝ := w ⟨0, hm⟩
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le zero_lt_one hw1
  have hMH_pos : (0 : ℝ) < (M_H : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hMH)
  have hMH_H_pos : 0 < (M_H : ℝ) * H := mul_pos hMH_pos hH
  have habs_pos : 0 < |Δ_H| := abs_pos.mpr hΔ
  have hPcol_pos : 0 < ∏ c : Col, ∏ i : Fin m, (q i * d i) ^ (a c i) :=
    Finset.prod_pos fun c _ => Finset.prod_pos fun i _ =>
      pow_pos (mul_pos (hq_pos i) (hd_pos i)) _
  have hProw_pos : 0 < ∏ r : Row, ∏ i : Fin m, (q i) ^ (α r i) :=
    Finset.prod_pos fun r _ => Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
  -- Step 1: Take logarithms of the determinant integrality bound
  have hlog_det :
      0 ≤ Real.log |Δ_H| +
        (∑ c : Col, ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i))) -
        (∑ r : Row, ∑ i : Fin m, (α r i : ℝ) * Real.log (q i)) := by
    have h1 := Real.log_le_log zero_lt_one hdet
    rw [Real.log_one, Real.log_div (mul_pos habs_pos hPcol_pos).ne' hProw_pos.ne',
      Real.log_mul habs_pos.ne' hPcol_pos.ne'] at h1
    have hlog_col :
        Real.log (∏ c : Col, ∏ i : Fin m, (q i * d i) ^ (a c i)) =
          ∑ c : Col, ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i)) := by
      rw [Real.log_prod (fun c _ => (Finset.prod_pos fun i _ =>
        pow_pos (mul_pos (hq_pos i) (hd_pos i)) _).ne')]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Real.log_prod (fun i _ => (pow_pos (mul_pos (hq_pos i) (hd_pos i)) _).ne')]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_pow, Real.log_mul (hq_pos i).ne' (hd_pos i).ne']
    have hlog_row :
        Real.log (∏ r : Row, ∏ i : Fin m, (q i) ^ (α r i)) =
          ∑ r : Row, ∑ i : Fin m, (α r i : ℝ) * Real.log (q i) := by
      rw [Real.log_prod (fun r _ => (Finset.prod_pos fun i _ => pow_pos (hq_pos i) _).ne')]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.log_prod (fun i _ => (pow_pos (hq_pos i) _).ne')]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_pow]
    rwa [hlog_col, hlog_row] at h1
  -- Step 2: Upper bound each column sum
  have hcol_bound : ∀ c : Col,
      ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i)) ≤
        (1 + κ₀ * C_cheb + C_cheb / w₁) * H := by
    intro c
    have hsum_a : ∑ i : Fin m, (a c i : ℝ) ≤ H / w₁ := by
      rw [le_div_iff₀ hw₁_pos, mul_comm, Finset.mul_sum]
      calc
        ∑ i : Fin m, w₁ * (a c i : ℝ)
          ≤ ∑ i : Fin m, w i * (a c i : ℝ) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hw_le i) (Nat.cast_nonneg _)
        _ ≤ H := ha c
    have hterm : ∀ i : Fin m,
        (a c i : ℝ) * (Real.log (q i) + Real.log (d i)) ≤
          (1 + κ₀ * C_cheb) * (w i * (a c i : ℝ)) + C_cheb * (a c i : ℝ) := by
      intro i
      have hwi_nonneg : 0 ≤ w i := le_trans (le_of_lt hw₁_pos) (hw_le i)
      have hN_le : (N i : ℝ) ≤ κ₀ * w i + 1 := by
        rw [hN i]
        exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hκ₀ hwi_nonneg))
      have hd_le : Real.log (d i) ≤ C_cheb * (κ₀ * w i + 1) :=
        le_trans (hd_bound i) (mul_le_mul_of_nonneg_left hN_le hC)
      have hq_le : Real.log (q i) ≤ w i := hq_upper i
      have ha_nonneg : (0 : ℝ) ≤ (a c i : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i))
        ≤ ∑ i : Fin m, ((1 + κ₀ * C_cheb) * (w i * (a c i : ℝ)) + C_cheb * (a c i : ℝ)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (1 + κ₀ * C_cheb) * (∑ i : Fin m, w i * (a c i : ℝ)) +
            C_cheb * (∑ i : Fin m, (a c i : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 + κ₀ * C_cheb) * H + C_cheb * (H / w₁) := by
          gcongr
          exact ha c
      _ = (1 + κ₀ * C_cheb + C_cheb / w₁) * H := by ring
  have hcol_total :
      ∑ c : Col, ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i)) ≤
        (M_H : ℝ) * ((1 + κ₀ * C_cheb + C_cheb / w₁) * H) := by
    calc
      ∑ c : Col, ∑ i : Fin m, (a c i : ℝ) * (Real.log (q i) + Real.log (d i))
        ≤ ∑ _c : Col, ((1 + κ₀ * C_cheb + C_cheb / w₁) * H) :=
          Finset.sum_le_sum fun c _ => hcol_bound c
      _ = (Fintype.card Col : ℝ) * ((1 + κ₀ * C_cheb + C_cheb / w₁) * H) := by
          simp
      _ = (M_H : ℝ) * ((1 + κ₀ * C_cheb + C_cheb / w₁) * H) := by rw [hCol]
  -- Step 3: Lower bound each row sum
  have hrow_bound : ∀ r : Row,
      (∑ i : Fin m, w i * (α r i : ℝ)) - H / w₁ ≤
        ∑ i : Fin m, (α r i : ℝ) * Real.log (q i) := by
    intro r
    have hsum_α : ∑ i : Fin m, (α r i : ℝ) ≤ H / w₁ := by
      rw [le_div_iff₀ hw₁_pos, mul_comm, Finset.mul_sum]
      calc
        ∑ i : Fin m, w₁ * (α r i : ℝ)
          ≤ ∑ i : Fin m, w i * (α r i : ℝ) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hw_le i) (Nat.cast_nonneg _)
        _ ≤ H := hα r
    have hterm : ∀ i : Fin m,
        w i * (α r i : ℝ) - (α r i : ℝ) ≤ (α r i : ℝ) * Real.log (q i) := by
      intro i
      have hα_nonneg : (0 : ℝ) ≤ (α r i : ℝ) := Nat.cast_nonneg _
      have hq_lo : w i - 1 ≤ Real.log (q i) := le_of_lt (hq_lower i)
      nlinarith
    calc
      (∑ i : Fin m, w i * (α r i : ℝ)) - H / w₁
        ≤ (∑ i : Fin m, w i * (α r i : ℝ)) - (∑ i : Fin m, (α r i : ℝ)) := by linarith
      _ = ∑ i : Fin m, (w i * (α r i : ℝ) - (α r i : ℝ)) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin m, (α r i : ℝ) * Real.log (q i) :=
          Finset.sum_le_sum fun i _ => hterm i
  have hrow_total :
      (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) - (M_H : ℝ) * (H / w₁) ≤
        ∑ r : Row, ∑ i : Fin m, (α r i : ℝ) * Real.log (q i) := by
    calc
      (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) - (M_H : ℝ) * (H / w₁)
        = (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) -
            (∑ _r : Row, (H / w₁)) := by
          simp [hRow]
      _ = ∑ r : Row, ((∑ i : Fin m, w i * (α r i : ℝ)) - H / w₁) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ r : Row, ∑ i : Fin m, (α r i : ℝ) * Real.log (q i) :=
          Finset.sum_le_sum fun r _ => hrow_bound r
  -- Step 4: Combine and divide by M_H * H
  have hcombined :
      ((-(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁) * ((M_H : ℝ) * H)) ≤
        Real.log |Δ_H| := by
    have hWH_mul : W_H * ((M_H : ℝ) * H) = ∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ) := by
      dsimp only [W_H]
      exact div_mul_cancel₀ _ hMH_H_pos.ne'
    have hEq :
        (-(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁) * ((M_H : ℝ) * H) =
        -(M_H : ℝ) * ((1 + κ₀ * C_cheb + C_cheb / w₁) * H) +
          (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) - (M_H : ℝ) * (H / w₁) := by
      rw [← hWH_mul]
      ring
    rw [hEq]
    linarith
  exact (le_div_iff₀ hMH_H_pos).mpr hcombined

/-- **Proposition 5.3 (Rosser–Schoenfeld specialization `C_cheb = log 3`):**
Under `log d_{N_i} ≤ (log 3) * N_i`, yields the exact manuscript inequality
`Real.log |Δ_H| / (M_H * H) ≥ -(1 - W_H) - κ₀ * Real.log 3 - (1 + Real.log 3) / w₁`. -/
theorem arith_lower_bound_log3
    {m M_H : ℕ} (hm : 0 < m) (hMH : 1 ≤ M_H)
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (hRow : Fintype.card Row = M_H) (hCol : Fintype.card Col = M_H)
    (w q : Fin m → ℝ)
    (hw1 : 1 ≤ w ⟨0, hm⟩)
    (hw_le : ∀ i : Fin m, w ⟨0, hm⟩ ≤ w i)
    (hq_pos : ∀ i : Fin m, 0 < q i)
    (hq_lower : ∀ i : Fin m, w i - 1 < Real.log (q i))
    (hq_upper : ∀ i : Fin m, Real.log (q i) ≤ w i)
    (κ₀ H : ℝ) (hκ₀ : 0 ≤ κ₀) (hH : 0 < H)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, N i = ⌈κ₀ * w i⌉₊)
    (hRS : ∀ i : Fin m, Real.log (Nat.lcmUpto (N i) : ℝ) ≤ Real.log 3 * (N i : ℝ))
    (α : Row → Fin m → ℕ) (a : Col → Fin m → ℕ)
    (hα : ∀ r : Row, ∑ i : Fin m, w i * (α r i : ℝ) ≤ H)
    (ha : ∀ c : Col, ∑ i : Fin m, w i * (a c i : ℝ) ≤ H)
    (Δ_H : ℝ) (hΔ : Δ_H ≠ 0)
    (hdet : 1 ≤ |Δ_H| *
      (∏ c : Col, ∏ i : Fin m, (q i * (Nat.lcmUpto (N i) : ℝ)) ^ (a c i)) /
      (∏ r : Row, ∏ i : Fin m, (q i) ^ (α r i))) :
    let W_H : ℝ := (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) / ((M_H : ℝ) * H);
    -(1 - W_H) - κ₀ * Real.log 3 - (1 + Real.log 3) / w ⟨0, hm⟩ ≤
      Real.log |Δ_H| / ((M_H : ℝ) * H) :=
  arith_lower_bound_general hm hMH hRow hCol w q (fun i => (Nat.lcmUpto (N i) : ℝ))
    hw1 hw_le hq_pos hq_lower hq_upper
    (fun i => Nat.cast_pos.mpr (Nat.lcmUpto_pos (N i)))
    κ₀ (Real.log 3) H hκ₀ (Real.log_nonneg (by norm_num)) hH
    N hN hRS α a hα ha Δ_H hΔ hdet

/-- **Proposition 5.3 (unconditional Mathlib Chebyshev specialization):**
Using `Nat.lcmUpto` and Mathlib's unconditional `Chebyshev.psi_le_const_mul_self`
(`C_cheb = Real.log 4 + 4`), yields
`Real.log |Δ_H| / (M_H * H) ≥ -(1 - W_H) - κ₀ * (Real.log 4 + 4) - (1 + (Real.log 4 + 4)) / w₁`
with zero external prime-number-theory assumptions. -/
theorem arith_lower_bound_unconditional
    {m M_H : ℕ} (hm : 0 < m) (hMH : 1 ≤ M_H)
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (hRow : Fintype.card Row = M_H) (hCol : Fintype.card Col = M_H)
    (w q : Fin m → ℝ)
    (hw1 : 1 ≤ w ⟨0, hm⟩)
    (hw_le : ∀ i : Fin m, w ⟨0, hm⟩ ≤ w i)
    (hq_pos : ∀ i : Fin m, 0 < q i)
    (hq_lower : ∀ i : Fin m, w i - 1 < Real.log (q i))
    (hq_upper : ∀ i : Fin m, Real.log (q i) ≤ w i)
    (κ₀ H : ℝ) (hκ₀ : 0 ≤ κ₀) (hH : 0 < H)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, N i = ⌈κ₀ * w i⌉₊)
    (α : Row → Fin m → ℕ) (a : Col → Fin m → ℕ)
    (hα : ∀ r : Row, ∑ i : Fin m, w i * (α r i : ℝ) ≤ H)
    (ha : ∀ c : Col, ∑ i : Fin m, w i * (a c i : ℝ) ≤ H)
    (Δ_H : ℝ) (hΔ : Δ_H ≠ 0)
    (hdet : 1 ≤ |Δ_H| *
      (∏ c : Col, ∏ i : Fin m, (q i * (Nat.lcmUpto (N i) : ℝ)) ^ (a c i)) /
      (∏ r : Row, ∏ i : Fin m, (q i) ^ (α r i))) :
    let W_H : ℝ := (∑ r : Row, ∑ i : Fin m, w i * (α r i : ℝ)) / ((M_H : ℝ) * H);
    -(1 - W_H) - κ₀ * (Real.log 4 + 4) - (1 + (Real.log 4 + 4)) / w ⟨0, hm⟩ ≤
      Real.log |Δ_H| / ((M_H : ℝ) * H) :=
  arith_lower_bound_general hm hMH hRow hCol w q (fun i => (Nat.lcmUpto (N i) : ℝ))
    hw1 hw_le hq_pos hq_lower hq_upper
    (fun i => Nat.cast_pos.mpr (Nat.lcmUpto_pos (N i)))
    κ₀ (Real.log 4 + 4) H hκ₀ (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) hH
    N hN (fun i => log_lcmUpto_le (N i)) α a hα ha Δ_H hΔ hdet

end ArithmeticLowerBound

end EllipticLog.ArithmeticLower
