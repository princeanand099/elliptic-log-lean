import EllipticLog.FormalGroup
import EllipticLog.BosmaLenstra
import EllipticLog.SimplexCount
import EllipticLog.MatrixTransport
import EllipticLog.ArithmeticLower
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Truncated-Logarithm Bosma–Lenstra Evaluation & Minor Extraction (Proposition 5.1)

This module formalizes Proposition 5.1 of *Irrationality Exponents of Real Elliptic Logarithms*:

1. **Truncated formal elliptic logarithm & remainder (`G_trunc`, `tauSeries`)**:
   - `G_trunc A B N ∈ ℚ[z]` of degree `≤ N` agreeing with `FormalGroup.ellSeries A B` through
     degree `N`, with remainder `tauSeries A B N = (G_trunc A B N : PowerSeries ℚ) - ellSeries A B`
     vanishing through degree `N` (`coeff_tauSeries_eq_zero`).
   - Denominator clearing via `ArithmeticLower`: `(Nat.lcmUpto N : ℚ) • G_trunc A B N` has
     integer coefficients (`lcmUpto_smul_G_trunc_mem_int`).

2. **Unitriangular substitution automorphism `T^{(1)}` (Proposition 5.1 item 1)**:
   - On the finite jet space indexed by `JetIdx m = ℕ × (Fin m → ℕ)` ordered by nondecreasing
     `V`-weight `v₀ * t + θ⁻¹ * (w · α)`, the substitution `u_i ↦ u_i + τ_i(z)` with
     `ord_z(τ_i) ≥ N_i + 1` and `w_i / θ < v₀ * (N_i + 1)` induces a lower-triangular matrix
     `T1Matrix` with `1`s on the diagonal (`T1Matrix_isLowerTriangular`, `T1Matrix_diag`),
     hence `det = 1` (`T1Matrix_det`) and bijectivity (`T1Matrix_bijective`).
   - Exact identification with `MvPolynomial` substitution (`mvPoly_subst_coeff_eq_T1Entry`).

3. **Lower-triangular multiplier automorphism `T^{(2)}` (Proposition 5.1 item 2)**:
   - Multiplication by `Ψ_λ(z) = F_2(Q_λ, R(z))^{d_H} ∈ ℂ[[z]]` induces a lower-triangular
     matrix `T2Matrix` with constant diagonal `(Y_λ * Z_λ)^{d_H}` (`constantCoeff_psiSeries`,
     `T2Matrix_isLowerTriangular`, `T2Matrix_diag`), hence `det = ((Y_λ * Z_λ)^{d_H})^J`
     (`T2Matrix_psiSeries_det`) and bijectivity whenever `Y_λ ≠ 0` and `Z_λ ≠ 0`
     (`T2Matrix_psiSeries_bijective`).

4. **Proposition 5.1 Minor Extraction (`minor_extraction_of_formal_surjective`)**:
   - Combining `T^{(1)}`, `T^{(2)}`, and `MatrixTransport.exists_nonzero_minor_of_surjective`:
     if `ev_H^formal : S_W(H) →ₗ[ℂ] (Λ × Fin J → ℂ)` is surjective, then `ev_H^BL` is surjective
     and there exists an `M_H × M_H` minor `A_H` with nonzero determinant `Δ_H = A_H.det ≠ 0`.
-/

namespace EllipticLog.TruncatedEvalMap

open Finset BigOperators Matrix

/-! ## Section 1: Truncated formal elliptic logarithm and formal remainder -/

section TruncatedLog

/-- The truncated formal elliptic logarithm polynomial `G_N(z) ∈ ℚ[z]` of degree `≤ N`,
matching `FormalGroup.ellSeries A B` through degree `N`. -/
noncomputable def G_trunc (A B : ℤ) (N : ℕ) : Polynomial ℚ :=
  ArithmeticLower.truncLogPoly
    (fun n => PowerSeries.coeff (n - 1) (FormalGroup.omegaSeries A B)) N

/-- The formal truncation remainder `τ_N(z) = G_N(z) - ℓ(z) ∈ ℚ[[z]]`. -/
noncomputable def tauSeries (A B : ℤ) (N : ℕ) : PowerSeries ℚ :=
  (G_trunc A B N : PowerSeries ℚ) - FormalGroup.ellSeries A B

/-- Explicit formula for the `n`-th coefficient of `G_trunc A B N`. -/
theorem coeff_G_trunc (A B : ℤ) (N n : ℕ) :
    (G_trunc A B N).coeff n =
      if 1 ≤ n ∧ n ≤ N then
        ((PowerSeries.coeff (n - 1) (FormalGroup.omegaSeries A B) : ℤ) : ℚ) / (n : ℚ)
      else 0 := by
  unfold G_trunc ArithmeticLower.truncLogPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : 1 ≤ n ∧ n ≤ N
  · simp only [hn]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have hne : n ≠ k := Ne.symm hkn
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr hn) hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : n ≠ k := by
      intro heq
      subst heq
      exact hn (Finset.mem_Icc.mp hk)
    simp [hkn]

/-- `G_trunc A B N` has degree at most `N`. -/
theorem G_trunc_natDegree_le (A B : ℤ) (N : ℕ) : (G_trunc A B N).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_G_trunc]
  have hnot : ¬ (1 ≤ n ∧ n ≤ N) := by omega
  simp [hnot]

/-- `G_trunc A B N` agrees with `FormalGroup.ellSeries A B` on all degrees `n ≤ N`. -/
theorem coeff_G_trunc_eq_ellSeries (A B : ℤ) (N n : ℕ) (hn : n ≤ N) :
    (G_trunc A B N).coeff n = PowerSeries.coeff n (FormalGroup.ellSeries A B) := by
  rw [coeff_G_trunc]
  cases n with
  | zero =>
    simp [FormalGroup.coeff_ellSeries_zero]
  | succ k =>
    have h1 : 1 ≤ k + 1 ∧ k + 1 ≤ N := ⟨Nat.succ_le_succ (Nat.zero_le k), hn⟩
    simp [h1, FormalGroup.coeff_ellSeries_succ]

/-- All coefficients of `tauSeries A B N` of degree `≤ N` vanish. -/
theorem coeff_tauSeries_eq_zero (A B : ℤ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (tauSeries A B N) = 0 := by
  unfold tauSeries
  rw [map_sub, Polynomial.coeff_coe, coeff_G_trunc_eq_ellSeries A B N n hn, sub_self]

/-- Multiplying `G_trunc A B N` by `Nat.lcmUpto N` clears all denominators and produces
an integer polynomial in `ℤ[z]`. -/
theorem lcmUpto_smul_G_trunc_mem_int (A B : ℤ) (N : ℕ) :
    ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) = (Nat.lcmUpto N : ℚ) • G_trunc A B N :=
  ArithmeticLower.lcmUpto_smul_truncLogPoly_mem_int
    (fun n => PowerSeries.coeff (n - 1) (FormalGroup.omegaSeries A B)) N

/-- If `f` vanishes below degree `a` and `g` vanishes below degree `b`, then `f * g`
vanishes below degree `a + b`. -/
lemma coeff_mul_eq_zero_of_lt {R : Type*} [CommRing R] {f g : PowerSeries R} {a b : ℕ}
    (hf : ∀ n < a, PowerSeries.coeff n f = 0) (hg : ∀ n < b, PowerSeries.coeff n g = 0)
    {n : ℕ} (hn : n < a + b) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < a
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 < b := by omega
    rw [hg p.2 h2, mul_zero]

/-- If `f` vanishes below degree `a`, then `f ^ k` vanishes below degree `k * a`. -/
lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : PowerSeries R} {a k : ℕ}
    (hf : ∀ n < a, PowerSeries.coeff n f = 0) {n : ℕ} (hn : n < k * a) :
    PowerSeries.coeff n (f ^ k) = 0 := by
  induction k generalizing n with
  | zero => simp at hn
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lt (fun m hm => ih hm) hf (by linarith)

/-- If each `τ i` vanishes through degree `N i`, then `∏ i ∈ s, (τ i) ^ (e i)` vanishes
below degree `∑ i ∈ s, e i * (N i + 1)`. -/
lemma coeff_finset_prod_pow_eq_zero_of_lt {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (τ : ι → PowerSeries R) (N : ι → ℕ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (e : ι → ℕ) {n : ℕ} (hn : n < ∑ i ∈ s, e i * (N i + 1)) :
    PowerSeries.coeff n (∏ i ∈ s, (τ i) ^ (e i)) = 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp at hn
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.sum_insert hi] at hn
    refine coeff_mul_eq_zero_of_lt
      (a := e i * (N i + 1)) (b := ∑ j ∈ s, e j * (N j + 1))
      (fun m hm => coeff_pow_eq_zero_of_lt (fun r hr => hτ i r (by omega)) hm)
      (fun m hm => ih hm) hn

/-- Specialization to `Fin m`: if each `τ i` vanishes through degree `N i`, then
`∏ i : Fin m, (τ i) ^ (e i)` vanishes below degree `∑ i : Fin m, e i * (N i + 1)`. -/
lemma coeff_prod_pow_eq_zero_of_lt {R : Type*} [CommRing R] {m : ℕ}
    (τ : Fin m → PowerSeries R) (N : Fin m → ℕ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (e : Fin m → ℕ) {n : ℕ} (hn : n < ∑ i : Fin m, e i * (N i + 1)) :
    PowerSeries.coeff n (∏ i : Fin m, (τ i) ^ (e i)) = 0 :=
  coeff_finset_prod_pow_eq_zero_of_lt Finset.univ τ N hτ e hn

end TruncatedLog

/-! ## Section 2: Jet space, `V`-weight ordering, and unitriangular substitution `T^{(1)}` -/

section UnitriangularSubstitution

/-- A jet multi-index `(t, α) ∈ ℕ × (Fin m → ℕ)` corresponding to the coefficient `[z^t u^α]`. -/
abbrev JetIdx (m : ℕ) := ℕ × (Fin m → ℕ)

/-- The `V`-weight `v₀ * t + θ⁻¹ * (w · α)` on jet multi-indices. -/
noncomputable def VWeight {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ) (p : JetIdx m) : ℝ :=
  v₀ * (p.1 : ℝ) + θ⁻¹ * (∑ i : Fin m, w i * (p.2 i : ℝ))

/-- Any finite set `I` of jet multi-indices admits an enumeration `Fin I.card ≃ I` in
nondecreasing order of `V`-weight. -/
noncomputable def weightOrderEquiv {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ) (I : Finset (JetIdx m)) :
    Fin I.card ≃ I :=
  let e0 : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let σ : Equiv.Perm (Fin I.card) := Tuple.sort (fun j => VWeight v₀ θ w (e0 j).1)
  σ.trans e0

/-- `weightOrderEquiv` orders `I` by nondecreasing `V`-weight. -/
theorem weightOrderEquiv_monotone {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ) (I : Finset (JetIdx m)) :
    Monotone (fun j : Fin I.card => VWeight v₀ θ w (weightOrderEquiv v₀ θ w I j).1) :=
  Tuple.monotone_sort (fun j => VWeight v₀ θ w ((Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm j).1)

/-- Matrix entry of the formal substitution `u_i ↦ u_i + τ_i(z)` on jet multi-indices:
the `[z^{row.1} u^{row.2}]` coefficient of `z^{col.1} ∏_i (u_i + τ_i(z))^{col.2 i}`. -/
noncomputable def T1Entry {m : ℕ} (τ : Fin m → PowerSeries ℂ) (row col : JetIdx m) : ℂ :=
  if (∀ i : Fin m, row.2 i ≤ col.2 i) ∧ col.1 ≤ row.1 then
    (∏ i : Fin m, ((col.2 i).choose (row.2 i) : ℂ)) *
      PowerSeries.coeff (row.1 - col.1) (∏ i : Fin m, (τ i) ^ (col.2 i - row.2 i))
  else 0

/-- Helper: product of monomials in `MvPolynomial` equals the monomial with summed exponent
and multiplied coefficients. -/
private lemma mvPoly_prod_monomial {σ S : Type*} [CommSemiring S] {ι : Type*}
    (s : Finset ι) (e : ι → σ →₀ ℕ) (r : ι → S) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (r i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

/-- If `∃ i, a i < α i`, then the `[u^α]` coefficient of `∏ i, (c i + u_i)^{a i}` is `0`. -/
lemma mvPoly_coeff_prod_C_add_X_pow_eq_zero {S : Type*} [CommSemiring S] {m : ℕ}
    (c : Fin m → S) (a α : Fin m → ℕ) (hnot : ¬ ∀ i, α i ≤ a i) :
    (∏ i : Fin m, (MvPolynomial.C (c i) + MvPolynomial.X i) ^ (a i)).coeff
      (Finsupp.equivFunOnFinite.symm α) = 0 := by
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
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
  refine Finset.sum_eq_zero fun g hg => ?_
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
  have hsum_single :
      (∑ i : Fin m, Finsupp.single i (g i (Finset.mem_univ i))) =
        Finsupp.equivFunOnFinite.symm (fun i => g i (Finset.mem_univ i)) := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h1, mvPoly_prod_monomial, hsum_single, MvPolynomial.coeff_monomial]
  have hne : Finsupp.equivFunOnFinite.symm (fun i => g i (Finset.mem_univ i)) ≠
      Finsupp.equivFunOnFinite.symm α := by
    intro heq
    have hgi₀ : g i₀ (Finset.mem_univ i₀) < a i₀ + 1 :=
      Finset.mem_range.mp ((Finset.mem_pi.mp hg) i₀ (Finset.mem_univ i₀))
    have heqi₀ : g i₀ (Finset.mem_univ i₀) = α i₀ := by
      have := congrArg (fun f : Fin m →₀ ℕ => f i₀) heq
      simpa using this
    omega
  simp [hne]

/-- Exact identification of `T1Entry` with the `[z^{row.1} u^{row.2}]` coefficient of the
`MvPolynomial` substitution `u_i ↦ u_i + τ_i(z)` applied to `z^{col.1} u^{col.2}`. -/
theorem mvPoly_subst_coeff_eq_T1Entry {m : ℕ}
    (τ : Fin m → PowerSeries ℂ) (row col : JetIdx m) :
    PowerSeries.coeff row.1
      ((MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm col.2)
            (PowerSeries.X ^ col.1 : PowerSeries ℂ))).coeff
        (Finsupp.equivFunOnFinite.symm row.2)) = T1Entry τ row col := by
  have haeval :
      MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm col.2)
          (PowerSeries.X ^ col.1 : PowerSeries ℂ)) =
      MvPolynomial.C (PowerSeries.X ^ col.1 : PowerSeries ℂ) *
        ∏ i : Fin m, (MvPolynomial.C (τ i) + MvPolynomial.X i) ^ (col.2 i) := by
    rw [MvPolynomial.aeval_monomial]
    simp only [MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [haeval, MvPolynomial.coeff_C_mul]
  unfold T1Entry
  by_cases hle : ∀ i : Fin m, row.2 i ≤ col.2 i
  · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow τ col.2 row.2 hle]
    rw [Finset.prod_mul_distrib]
    have hnat : (∏ i : Fin m, ((col.2 i).choose (row.2 i) : PowerSeries ℂ)) =
        PowerSeries.C (∏ i : Fin m, ((col.2 i).choose (row.2 i) : ℂ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [hnat, ← mul_assoc, mul_comm (PowerSeries.X ^ col.1), mul_assoc, PowerSeries.coeff_C_mul]
    by_cases ht : col.1 ≤ row.1
    · simp only [hle, ht]
      rw [PowerSeries.coeff_X_pow_mul']
      simp [ht]
    · simp only [hle, ht, and_false, ↓reduceIte]
      rw [PowerSeries.coeff_X_pow_mul']
      simp [ht]
  · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero τ col.2 row.2 hle, mul_zero, map_zero]
    simp [hle]

/-- Diagonal entries of `T^{(1)}` equal `1`. -/
@[simp] theorem T1Entry_diag {m : ℕ} (τ : Fin m → PowerSeries ℂ) (p : JetIdx m) :
    T1Entry τ p p = 1 := by
  unfold T1Entry
  simp [Nat.choose_self]

/-- Weak `V`-weight preservation of `T^{(1)}` (Proposition 5.1 item 1):
if `T1Entry τ row col ≠ 0`, then `VWeight v₀ θ w col ≤ VWeight v₀ θ w row`. -/
theorem T1Entry_VWeight_le {m : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (row col : JetIdx m) (hne : T1Entry τ row col ≠ 0) :
    VWeight v₀ θ w col ≤ VWeight v₀ θ w row := by
  unfold T1Entry at hne
  split_ifs at hne with hcond
  · rcases hcond with ⟨hαβ, hkt⟩
    have hcoeff_ne :
        PowerSeries.coeff (row.1 - col.1) (∏ i : Fin m, (τ i) ^ (col.2 i - row.2 i)) ≠ 0 := by
      intro h0
      apply hne
      rw [h0, mul_zero]
    have hge : ∑ i : Fin m, (col.2 i - row.2 i) * (N i + 1) ≤ row.1 - col.1 := by
      by_contra hlt
      push Not at hlt
      exact hcoeff_ne (coeff_prod_pow_eq_zero_of_lt τ N hτ (fun i => col.2 i - row.2 i) hlt)
    have ht : col.1 + ∑ i : Fin m, (col.2 i - row.2 i) * (N i + 1) ≤ row.1 := by omega
    exact SimplexCount.truncation_preserves_V_weight v₀ θ hθ w N hN col.1 row.1 row.2 col.2
      hαβ ht hv₀
  · exact absurd rfl hne

/-- Strict `V`-weight increase for off-diagonal entries of `T^{(1)}` (Proposition 5.1 item 1):
if `T1Entry τ row col ≠ 0` and `row ≠ col`, then `VWeight v₀ θ w col < VWeight v₀ θ w row`. -/
theorem T1Entry_VWeight_lt {m : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (row col : JetIdx m) (hrowcol : row ≠ col) (hne : T1Entry τ row col ≠ 0) :
    VWeight v₀ θ w col < VWeight v₀ θ w row := by
  unfold T1Entry at hne
  split_ifs at hne with hcond
  · rcases hcond with ⟨hαβ, hkt⟩
    have hcoeff_ne :
        PowerSeries.coeff (row.1 - col.1) (∏ i : Fin m, (τ i) ^ (col.2 i - row.2 i)) ≠ 0 := by
      intro h0
      apply hne
      rw [h0, mul_zero]
    have hge : ∑ i : Fin m, (col.2 i - row.2 i) * (N i + 1) ≤ row.1 - col.1 := by
      by_contra hlt
      push Not at hlt
      exact hcoeff_ne (coeff_prod_pow_eq_zero_of_lt τ N hτ (fun i => col.2 i - row.2 i) hlt)
    have ht : col.1 + ∑ i : Fin m, (col.2 i - row.2 i) * (N i + 1) ≤ row.1 := by omega
    by_cases hαeq : row.2 = col.2
    · have hkt_lt : col.1 < row.1 := by
        rcases lt_or_eq_of_le hkt with hlt | heq
        · exact hlt
        · exfalso
          exact hrowcol (Prod.ext heq.symm hαeq)
      unfold VWeight
      rw [hαeq]
      have hlt_real : (col.1 : ℝ) < (row.1 : ℝ) := Nat.cast_lt.mpr hkt_lt
      nlinarith
    · exact SimplexCount.truncation_strictly_increases_V_weight v₀ θ hθ w N hN col.1 row.1
        row.2 col.2 hαβ hαeq ht hv₀
  · exact absurd rfl hne

/-- Higher-weight terms `(col ∉ I_V(H))` do not contribute to any jet index in `I_V(H)`. -/
theorem T1Entry_eq_zero_of_outside_IV {m : ℕ}
    (v₀ θ H : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (row col : JetIdx m)
    (hrow : VWeight v₀ θ w row ≤ H) (hcol : H < VWeight v₀ θ w col) :
    T1Entry τ row col = 0 := by
  by_contra hne
  have hle := T1Entry_VWeight_le v₀ θ hv₀ hθ w N hN τ hτ row col hne
  linarith

/-- The `J × J` matrix of the substitution automorphism `T^{(1)}` on a jet space indexed by
`idx : Fin J → JetIdx m`. -/
noncomputable def T1Matrix {m J : ℕ} (idx : Fin J → JetIdx m) (τ : Fin m → PowerSeries ℂ) :
    Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun i j => T1Entry τ (idx i) (idx j)

/-- Proposition 5.1 item 1: `T1Matrix` is lower-triangular when `idx` is injective and
ordered by nondecreasing `V`-weight. -/
theorem T1Matrix_isLowerTriangular {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    ∀ i j : Fin J, i < j → T1Matrix idx τ i j = 0 := by
  intro i j hij
  by_contra hne
  have hrowcol : idx i ≠ idx j := fun h => (ne_of_lt hij) (hinj h)
  have hlt := T1Entry_VWeight_lt v₀ θ hv₀ hθ w N hN τ hτ (idx i) (idx j) hrowcol hne
  have hle := hmono hij.le
  linarith

/-- Every diagonal entry of `T1Matrix` is `1`. -/
@[simp] theorem T1Matrix_diag {m J : ℕ} (idx : Fin J → JetIdx m) (τ : Fin m → PowerSeries ℂ)
    (i : Fin J) :
    T1Matrix idx τ i i = 1 :=
  T1Entry_diag τ (idx i)

/-- Proposition 5.1 item 1: `T1Matrix` is unitriangular, hence `det (T1Matrix) = 1`. -/
theorem T1Matrix_det {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    (T1Matrix idx τ).det = 1 := by
  have h := MatrixTransport.det_lowerTriangular_const_diag (T1Matrix idx τ) (1 : ℂ)
    (T1Matrix_isLowerTriangular v₀ θ hv₀ hθ w N hN τ hτ idx hinj hmono)
    (T1Matrix_diag idx τ)
  simpa using h

/-- Helper: any square matrix over a field with nonzero determinant induces a bijective
linear map `mulVecLin`. -/
lemma mulVecLin_bijective_of_det_ne_zero {K : Type*} [Field K] {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n K) (hdet : M.det ≠ 0) :
    Function.Bijective M.mulVecLin := by
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨u, hu⟩ := hunit
  have hleft : Function.LeftInverse (↑u⁻¹ : Matrix n n K).mulVecLin M.mulVecLin := by
    intro v
    change (↑u⁻¹ : Matrix n n K) *ᵥ (M *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
  have hright : Function.RightInverse (↑u⁻¹ : Matrix n n K).mulVecLin M.mulVecLin := by
    intro v
    change M *ᵥ ((↑u⁻¹ : Matrix n n K) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Proposition 5.1 item 1: `T^{(1)}` is a bijective automorphism of `Fin J → ℂ`. -/
theorem T1Matrix_bijective {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    Function.Bijective (T1Matrix idx τ).mulVecLin := by
  apply mulVecLin_bijective_of_det_ne_zero
  rw [T1Matrix_det v₀ θ hv₀ hθ w N hN τ hτ idx hinj hmono]
  exact one_ne_zero

end UnitriangularSubstitution

/-! ## Section 3: Lower-triangular multiplier automorphism `T^{(2)}` -/

section MultiplierAutomorphism

/-- The formal-group power series `w(z) ∈ ℂ[[z]]` obtained by embedding `FormalGroup.wSeries A B`. -/
noncomputable def wSeriesComplex (A B : ℤ) : PowerSeries ℂ :=
  (FormalGroup.wSeries A B).map (Int.castRingHom ℂ)

@[simp] theorem constantCoeff_wSeriesComplex (A B : ℤ) :
    PowerSeries.constantCoeff (wSeriesComplex A B) = 0 := by
  unfold wSeriesComplex
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, FormalGroup.constantCoeff_wSeries, map_zero]

/-- The Bosma–Lenstra denominator series `F_2(Q, R(z)) ∈ ℂ[[z]]` where `Q = (X₁, Y₁, Z₁)`
and `R(z) = (z, -1, w(z))`. -/
noncomputable def F2Formal (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  BosmaLenstra.F2 (PowerSeries.C (A : ℂ)) (PowerSeries.C (B : ℂ))
    (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
    PowerSeries.X (-1) (wSeriesComplex A B)

/-- The clearing multiplier `Ψ_λ(z) = F_2(Q_λ, R(z))^{d_H} ∈ ℂ[[z]]`. -/
noncomputable def psiSeries (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (d_H : ℕ) : PowerSeries ℂ :=
  (F2Formal A B X₁ Y₁ Z₁) ^ d_H

/-- Constant term of `Ψ_λ(z)`: `Ψ_λ(0) = (Y_λ Z_λ)^{d_H}` (from `BosmaLenstra.coeff_zero_F2_formal`). -/
@[simp] theorem constantCoeff_psiSeries (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (d_H : ℕ) :
    PowerSeries.constantCoeff (psiSeries A B X₁ Y₁ Z₁ d_H) = (Y₁ * Z₁) ^ d_H := by
  unfold psiSeries F2Formal
  rw [map_pow, BosmaLenstra.coeff_zero_F2_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)]

/-- Matrix entry of multiplication by `ψ(z) ∈ ℂ[[z]]` on jet multi-indices. -/
noncomputable def T2Entry {m : ℕ} (ψ : PowerSeries ℂ) (row col : JetIdx m) : ℂ :=
  if row.2 = col.2 ∧ col.1 ≤ row.1 then
    PowerSeries.coeff (row.1 - col.1) ψ
  else 0

/-- Exact identification of `T2Entry` with the `[z^{row.1} u^{row.2}]` coefficient of
`ψ(z) * (z^{col.1} u^{col.2})` in `MvPolynomial (Fin m) (PowerSeries ℂ)`. -/
theorem mvPoly_mul_coeff_eq_T2Entry {m : ℕ} (ψ : PowerSeries ℂ) (row col : JetIdx m) :
    PowerSeries.coeff row.1
      ((MvPolynomial.C ψ *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm col.2)
            (PowerSeries.X ^ col.1 : PowerSeries ℂ)).coeff
        (Finsupp.equivFunOnFinite.symm row.2)) = T2Entry ψ row col := by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  unfold T2Entry
  by_cases hα : col.2 = row.2
  · have hf : Finsupp.equivFunOnFinite.symm col.2 = Finsupp.equivFunOnFinite.symm row.2 := by
      rw [hα]
    simp only [hf, ↓reduceIte, hα.symm, true_and]
    rw [mul_comm ψ, PowerSeries.coeff_X_pow_mul']
  · have hf : Finsupp.equivFunOnFinite.symm col.2 ≠ Finsupp.equivFunOnFinite.symm row.2 := by
      intro heq
      exact hα (Finsupp.equivFunOnFinite.symm.injective heq)
    have hα' : row.2 ≠ col.2 := Ne.symm hα
    simp [hf, hα']

/-- Diagonal entries of `T^{(2)}` equal `PowerSeries.constantCoeff ψ`. -/
@[simp] theorem T2Entry_diag {m : ℕ} (ψ : PowerSeries ℂ) (p : JetIdx m) :
    T2Entry ψ p p = PowerSeries.constantCoeff ψ := by
  unfold T2Entry
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Strict `V`-weight increase for off-diagonal entries of `T^{(2)}`. -/
theorem T2Entry_VWeight_lt {m : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (ψ : PowerSeries ℂ) (row col : JetIdx m)
    (hrowcol : row ≠ col) (hne : T2Entry ψ row col ≠ 0) :
    VWeight v₀ θ w col < VWeight v₀ θ w row := by
  unfold T2Entry at hne
  split_ifs at hne with hcond
  · rcases hcond with ⟨hα, hkt⟩
    have hkt_lt : col.1 < row.1 := by
      rcases lt_or_eq_of_le hkt with hlt | heq
      · exact hlt
      · exfalso
        exact hrowcol (Prod.ext heq.symm hα)
    unfold VWeight
    rw [hα]
    have hlt_real : (col.1 : ℝ) < (row.1 : ℝ) := Nat.cast_lt.mpr hkt_lt
    nlinarith
  · exact absurd rfl hne

/-- The `J × J` matrix of multiplication by `ψ(z)` on a jet space indexed by
`idx : Fin J → JetIdx m`. -/
noncomputable def T2Matrix {m J : ℕ} (idx : Fin J → JetIdx m) (ψ : PowerSeries ℂ) :
    Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun i j => T2Entry ψ (idx i) (idx j)

/-- Proposition 5.1 item 2: `T2Matrix` is lower-triangular when `idx` is injective and
ordered by nondecreasing `V`-weight. -/
theorem T2Matrix_isLowerTriangular {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (ψ : PowerSeries ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    ∀ i j : Fin J, i < j → T2Matrix idx ψ i j = 0 := by
  intro i j hij
  by_contra hne
  have hrowcol : idx i ≠ idx j := fun h => (ne_of_lt hij) (hinj h)
  have hlt := T2Entry_VWeight_lt v₀ θ hv₀ w ψ (idx i) (idx j) hrowcol hne
  have hle := hmono hij.le
  linarith

/-- Every diagonal entry of `T2Matrix idx ψ` is `PowerSeries.constantCoeff ψ`. -/
@[simp] theorem T2Matrix_diag {m J : ℕ} (idx : Fin J → JetIdx m) (ψ : PowerSeries ℂ)
    (i : Fin J) :
    T2Matrix idx ψ i i = PowerSeries.constantCoeff ψ :=
  T2Entry_diag ψ (idx i)

/-- Determinant of `T2Matrix idx ψ` equals `(constantCoeff ψ)^J`. -/
theorem T2Matrix_det {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (ψ : PowerSeries ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    (T2Matrix idx ψ).det = (PowerSeries.constantCoeff ψ) ^ J :=
  MatrixTransport.det_lowerTriangular_const_diag (T2Matrix idx ψ) (PowerSeries.constantCoeff ψ)
    (T2Matrix_isLowerTriangular v₀ θ hv₀ w ψ idx hinj hmono)
    (T2Matrix_diag idx ψ)

/-- Determinant of `T^{(2)}` for `Ψ_λ(z) = F_2(Q_λ, R(z))^{d_H}` equals `((Y_λ * Z_λ)^{d_H})^J`. -/
theorem T2Matrix_psiSeries_det {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (d_H : ℕ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    (T2Matrix idx (psiSeries A B X₁ Y₁ Z₁ d_H)).det = ((Y₁ * Z₁) ^ d_H) ^ J := by
  rw [T2Matrix_det v₀ θ hv₀ w _ idx hinj hmono, constantCoeff_psiSeries]

/-- Proposition 5.1 item 2: `T^{(2)}` for `Ψ_λ(z) = F_2(Q_λ, R(z))^{d_H}` is bijective
whenever `Y_λ ≠ 0` and `Z_λ ≠ 0`. -/
theorem T2Matrix_psiSeries_bijective {m J : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) (d_H : ℕ)
    (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    Function.Bijective (T2Matrix idx (psiSeries A B X₁ Y₁ Z₁ d_H)).mulVecLin := by
  apply mulVecLin_bijective_of_det_ne_zero
  rw [T2Matrix_psiSeries_det v₀ θ hv₀ w A B X₁ Y₁ Z₁ d_H idx hinj hmono]
  exact pow_ne_zero J (pow_ne_zero d_H (mul_ne_zero hY hZ))

end MultiplierAutomorphism

/-! ## Section 4: Proposition 5.1 Minor Extraction -/

section MinorExtraction

/-- The combined jet-space automorphism `T_λ = T^{(2)}_λ * T^{(1)}` on the `λ`-th block. -/
noncomputable def blockJetAuto {m J : ℕ} {Λ : Type*}
    (idx : Fin J → JetIdx m) (τ : Fin m → PowerSeries ℂ) (ψ : Λ → PowerSeries ℂ) (l : Λ) :
    Matrix (Fin J) (Fin J) ℂ :=
  T2Matrix idx (ψ l) * T1Matrix idx τ

/-- The global block-diagonal automorphism `T^{(2)} ∘ T^{(1)}` on `Λ × Fin J → ℂ`. -/
noncomputable def globalJetAuto {m J : ℕ} {Λ : Type*} [DecidableEq Λ]
    (idx : Fin J → JetIdx m) (τ : Fin m → PowerSeries ℂ) (ψ : Λ → PowerSeries ℂ) :
    Matrix (Λ × Fin J) (Λ × Fin J) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then blockJetAuto idx τ ψ p.1 p.2 q.2 else 0

/-- Each block `T^{(2)}_λ * T^{(1)}` is lower-triangular. -/
theorem blockJetAuto_isLowerTriangular {m J : ℕ} {Λ : Type*}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (ψ : Λ → PowerSeries ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (l : Λ) :
    ∀ i j : Fin J, i < j → blockJetAuto idx τ ψ l i j = 0 := by
  intro i j hij
  unfold blockJetAuto
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i < k
  · rw [T2Matrix_isLowerTriangular v₀ θ hv₀ w (ψ l) idx hinj hmono i k hik, zero_mul]
  · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
    rw [T1Matrix_isLowerTriangular v₀ θ hv₀ hθ w N hN τ hτ idx hinj hmono k j hkj, mul_zero]

/-- Each block `T^{(2)}_λ * T^{(1)}` has constant diagonal `constantCoeff (ψ l)`. -/
theorem blockJetAuto_diag {m J : ℕ} {Λ : Type*}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (ψ : Λ → PowerSeries ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (l : Λ) (i : Fin J) :
    blockJetAuto idx τ ψ l i i = PowerSeries.constantCoeff (ψ l) := by
  unfold blockJetAuto
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [T2Matrix_diag, T1Matrix_diag, mul_one]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [T1Matrix_isLowerTriangular v₀ θ hv₀ hθ w N hN τ hτ idx hinj hmono k i hlt, mul_zero]
    · rw [T2Matrix_isLowerTriangular v₀ θ hv₀ w (ψ l) idx hinj hmono i k hgt, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Determinant transport under the global block-diagonal automorphism `T^{(2)} ∘ T^{(1)}`:
multiplying any square matrix `A` on the left multiplies `det A` by
`∏ l : Λ, (constantCoeff (ψ l)) ^ J`. -/
theorem det_globalJetAuto_mul {m J : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (ψ : Λ → PowerSeries ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (A : Matrix (Λ × Fin J) (Λ × Fin J) ℂ) :
    (globalJetAuto idx τ ψ * A).det =
      (∏ l : Λ, (PowerSeries.constantCoeff (ψ l)) ^ J) * A.det :=
  MatrixTransport.det_blockDiag_lowerTriangular_mul
    (blockJetAuto idx τ ψ)
    (fun l => PowerSeries.constantCoeff (ψ l))
    (blockJetAuto_isLowerTriangular v₀ θ hv₀ hθ w N hN τ hτ ψ idx hinj hmono)
    (blockJetAuto_diag v₀ θ hv₀ hθ w N hN τ hτ ψ idx hinj hmono)
    A

/-- Determinant of the global Bosma–Lenstra jet automorphism `T^{(2)} ∘ T^{(1)}` equals
`∏ l : Λ, ((Y l * Z l) ^ d_H) ^ J`. -/
theorem det_globalJetAuto_psiSeries {m J : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (A B : ℤ) (d_H : ℕ) (X Y Z : Λ → ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).det =
      ∏ l : Λ, ((Y l * Z l) ^ d_H) ^ J := by
  have h := det_globalJetAuto_mul v₀ θ hv₀ hθ w N hN τ hτ
    (fun l => psiSeries A B (X l) (Y l) (Z l) d_H) idx hinj hmono 1
  simp only [mul_one, Matrix.det_one, constantCoeff_psiSeries] at h
  exact h

/-- Bijectivity of the global Bosma–Lenstra jet automorphism `T^{(2)} ∘ T^{(1)}` on
`Λ × Fin J → ℂ` whenever `Y_λ ≠ 0` and `Z_λ ≠ 0` for all `λ ∈ Λ`. -/
theorem globalJetAuto_psiSeries_bijective {m J : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (A B : ℤ) (d_H : ℕ) (X Y Z : Λ → ℂ)
    (hYZ : ∀ l : Λ, Y l ≠ 0 ∧ Z l ≠ 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j))) :
    Function.Bijective
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin := by
  apply mulVecLin_bijective_of_det_ne_zero
  rw [det_globalJetAuto_psiSeries v₀ θ hv₀ hθ w N hN τ hτ A B d_H X Y Z idx hinj hmono]
  exact Finset.prod_ne_zero_iff.mpr fun l _ =>
    pow_ne_zero J (pow_ne_zero d_H (mul_ne_zero (hYZ l).1 (hYZ l).2))

/-- **Proposition 5.1 (Truncated-Logarithm Bosma–Lenstra Evaluation & Minor Extraction):**
Given a surjective formal evaluation map `ev_formal : S →ₗ[ℂ] (Λ × Fin J → ℂ)` on a
space `S` spanned by `basis : ι → S`, the truncated Bosma–Lenstra evaluation map
`ev_BL = (T^{(2)} ∘ T^{(1)}) ∘ ev_formal` is surjective, and for any reindexing
`e : Λ × Fin J ≃ Fin M_H` there exist `M_H` columns `col : Fin M_H → ι` whose
`M_H × M_H` minor `A_H i j = ev_BL (basis (col j)) (e.symm i)` has nonzero determinant
`Δ_H = A_H.det ≠ 0`. -/
theorem minor_extraction_of_formal_surjective
    {m J M_H : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {S : Type*} [AddCommGroup S] [Module ℂ S] {ι : Type*}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (A B : ℤ) (d_H : ℕ) (X Y Z : Λ → ℂ)
    (hYZ : ∀ l : Λ, Y l ≠ 0 ∧ Z l ≠ 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (e : Λ × Fin J ≃ Fin M_H)
    (ev_formal : S →ₗ[ℂ] (Λ × Fin J → ℂ))
    (hsurj : Function.Surjective ev_formal)
    (basis : ι → S) (hspan : Submodule.span ℂ (Set.range basis) = ⊤) :
    let ev_BL : S →ₗ[ℂ] (Λ × Fin J → ℂ) :=
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp ev_formal
    Function.Surjective ev_BL ∧
      ∃ col : Fin M_H → ι,
        (Matrix.of (fun i j : Fin M_H => ev_BL (basis (col j)) (e.symm i))).det ≠ 0 := by
  intro ev_BL
  have hbij : Function.Bijective
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin :=
    globalJetAuto_psiSeries_bijective v₀ θ hv₀ hθ w N hN τ hτ A B d_H X Y Z hYZ idx hinj hmono
  have hsurj_BL : Function.Surjective ev_BL := hbij.surjective.comp hsurj
  refine ⟨hsurj_BL, ?_⟩
  let reindex : (Λ × Fin J → ℂ) →ₗ[ℂ] (Fin M_H → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ e.symm |>.toLinearMap
  have hsurj_re : Function.Surjective (reindex.comp ev_BL) :=
    (LinearEquiv.funCongrLeft ℂ ℂ e.symm).surjective.comp hsurj_BL
  exact MatrixTransport.exists_nonzero_minor_of_surjective
    (reindex.comp ev_BL) hsurj_re basis hspan

/-- Specialization of Proposition 5.1 (`minor_extraction_of_formal_surjective`) to the
actual formal elliptic logarithm truncation remainders `tauSeries A B (N i)` mapped to `ℂ`. -/
theorem minor_extraction_ellLog
    {m J M_H : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {S : Type*} [AddCommGroup S] [Module ℂ S] {ι : Type*}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (hθ : 0 < θ)
    (w : Fin m → ℝ) (N : Fin m → ℕ)
    (hN : ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (A B : ℤ) (d_H : ℕ) (X Y Z : Λ → ℂ)
    (hYZ : ∀ l : Λ, Y l ≠ 0 ∧ Z l ≠ 0)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (e : Λ × Fin J ≃ Fin M_H)
    (ev_formal : S →ₗ[ℂ] (Λ × Fin J → ℂ))
    (hsurj : Function.Surjective ev_formal)
    (basis : ι → S) (hspan : Submodule.span ℂ (Set.range basis) = ⊤) :
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let ev_BL : S →ₗ[ℂ] (Λ × Fin J → ℂ) :=
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp ev_formal
    Function.Surjective ev_BL ∧
      ∃ col : Fin M_H → ι,
        (Matrix.of (fun i j : Fin M_H => ev_BL (basis (col j)) (e.symm i))).det ≠ 0 := by
  intro τ ev_BL
  have hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0 := by
    intro i n hn
    change PowerSeries.coeff n ((tauSeries A B (N i)).map (Rat.castHom ℂ)) = 0
    rw [PowerSeries.coeff_map, coeff_tauSeries_eq_zero A B (N i) n hn, map_zero]
  exact minor_extraction_of_formal_surjective v₀ θ hv₀ hθ w N hN τ hτ A B d_H X Y Z hYZ
    idx hinj hmono e ev_formal hsurj basis hspan

end MinorExtraction

end EllipticLog.TruncatedEvalMap
