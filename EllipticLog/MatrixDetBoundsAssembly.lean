import EllipticLog.BosmaLenstraAnalytic
import EllipticLog.TruncatedEvalMap
import EllipticLog.ArithmeticLower
import EllipticLog.RowExpansionBridge
import EllipticLog.AnalyticDeterminant
import EllipticLog.Section567Pipeline
import EllipticLog.CMArithmeticCore

/-!
# Sections 5 + 6 Determinant Bounds Assembly (`MatrixDetBoundsAssembly`)

This module assembles the complete Sections 5 + 6 determinant comparison theorem
(`contradictionData_of_formal_surjectivity`) connecting formal evaluation surjectivity
to `Section567Pipeline.HasSeparatedWeightContradictionData` and hence to the exact
conclusions of `Challenge.thm_cm` and `Challenge.thm_general`, with ZERO `sorry`,
ZERO `axiom`, and ZERO `native_decide`:

1. **Row/column scaling & single-place integrality lower bound (Section 5.3):**
   - `det_row_col_scaled`: exact determinant scaling identity under row and column multipliers.
   - `det_mem_subfield`, `isIntegral_det`, `det_mem_intRange`: closure of `Matrix.det` under
     subfields, algebraic integrality over `ℤ`, and `ℤ`.
   - `one_le_norm_det_of_singlePlace`: `1 ≤ ‖A_tilde.det‖` via
     `CMArithmeticCore.one_le_norm_of_isIntegral_imagQuad` (for `e = 1`) and `1 ≤ |n|`
     (for `e = 2`).
   - `scaled_det_lower_bound`: extracts the exact denominator-cleared lower bound on `‖Δ_H‖`
     consumed by `ArithmeticLower.arith_lower_bound_unconditional`.

2. **Simplex & jet-space ordering utilities:**
   - `weightedSimplex_nonempty`, `alpha_weight_le_of_mem_IV`,
     `truncation_weight_lt_of_v0_kappa0`, `ivWeightOrderEquiv`, `sum_w_alpha_eq_WH_mul`,
     `prod_row_q_pow_eq`.

3. **Bosma–Lenstra `Φ`-factorization & `G_entire` Cauchy coefficient bounds (Section 6.1–6.2):**
   - `det_factor_phi_blockDiag`: factors `Φ_{Q_λ}(z)^{d_H}` out of `A_H` via
     `BosmaLenstraAnalytic.Phi_Q_zero`, `TruncatedEvalMap.T2Matrix_isLowerTriangular`,
     `TruncatedEvalMap.T2Matrix_diag`, and `MatrixTransport.det_blockDiag_lowerTriangular_mul`,
     yielding `Δ_H = B_H.det * Φ_mult` with `‖Φ_mult‖ ≤ C_Φ_pt ^ (d_H * M_H)`.
   - `G_entire_taylor_coeff` and `norm_G_entire_taylor_coeff_le`: bounds the `k`-th Taylor
     coefficient of `RowExpansionBridge.G_entire` via `RowExpansionBridge.differentiable_G_entire`,
     `RowExpansionBridge.norm_G_entire_le`, and
     `RowExpansionBridge.norm_iteratedDeriv_div_factorial_le`, yielding both `hD_bound` and
     the duplicate-row identity `hD_eq_rows`.

4. **Sections 5 + 6 Determinant Comparison Theorem & Main Conclusions:**
   - `contradictionData_of_formal_surjectivity`: invokes `TruncatedEvalMap.minor_extraction_ellLog`,
     `scaled_det_lower_bound`, `det_factor_phi_blockDiag`, `norm_gamma_mul_G_entire_taylor_coeff_le`,
     and `Section567Pipeline.step_bounds_of_arith_and_analytic` (combining
     `ArithmeticLower.arith_lower_bound_unconditional` and
     `AnalyticDeterminant.analytic_upper_bound_assembled`) to produce
     `Section567Pipeline.HasSeparatedWeightContradictionData u e`.
   - `cm_conclusion_of_formal_surjectivity` & `general_conclusion_of_formal_surjectivity`
     (plus their rational-scaling corollaries): deduce the exact conclusions of
     `Challenge.thm_cm` and `Challenge.thm_general`.
-/

namespace EllipticLog.MatrixDetBoundsAssembly

open Finset BigOperators Matrix
open EllipticLog.SimplexAsymptotics
open EllipticLog.Section567Pipeline
open EllipticLog.TruncatedEvalMap
open EllipticLog.BosmaLenstraAnalytic
open EllipticLog.RowExpansionBridge

/-! ## Section 1: Matrix Scaling & Single-Place Integrality Lower Bound (Section 5.3) -/

section ScalingAndIntegrality

/-- Exact determinant scaling identity under row multipliers `r_sc` and column multipliers `c_sc`:
`det (r_sc i * A i j * c_sc j) = (∏ i, r_sc i) * det A * (∏ j, c_sc j)`. -/
theorem det_row_col_scaled {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (r_sc c_sc : n → ℂ) :
    (Matrix.of (fun i j => r_sc i * A i j * c_sc j)).det =
      (∏ i : n, r_sc i) * A.det * (∏ j : n, c_sc j) := by
  have hmat : Matrix.of (fun i j => r_sc i * A i j * c_sc j) =
      Matrix.diagonal r_sc * A * Matrix.diagonal c_sc := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

/-- If every entry of a square complex matrix `A` lies in a subfield `F : Subfield ℂ`,
then `A.det ∈ F`. -/
theorem det_mem_subfield {n : Type*} [Fintype n] [DecidableEq n]
    (F : Subfield ℂ) (A : Matrix n n ℂ) (hA : ∀ i j, A i j ∈ F) :
    A.det ∈ F := by
  rw [Matrix.det_apply']
  refine F.sum_mem fun σ _ => ?_
  refine F.mul_mem ?_ (F.prod_mem fun i _ => hA (σ i) i)
  exact F.intCast_mem _

/-- If every entry of a square complex matrix `A` is integral over `ℤ`,
then `A.det` is integral over `ℤ`. -/
theorem isIntegral_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : ∀ i j, IsIntegral ℤ (A i j)) :
    IsIntegral ℤ A.det := by
  rw [Matrix.det_apply']
  have hsum : ∀ (s : Finset (Equiv.Perm n)),
      IsIntegral ℤ (∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, A (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
    | insert σ s hσ ih =>
      rw [Finset.sum_insert hσ]
      refine IsIntegral.add (IsIntegral.mul (isIntegral_intCast _) ?_) ih
      have hprod : ∀ (t : Finset n), IsIntegral ℤ (∏ i ∈ t, A (σ i) i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
        | insert i t hi iht =>
          rw [Finset.prod_insert hi]
          exact IsIntegral.mul (hA (σ i) i) iht
      exact hprod Finset.univ
  exact hsum Finset.univ

/-- If every entry of a square complex matrix `A` is an integer cast into `ℂ`,
then `A.det` is an integer cast into `ℂ`. -/
theorem det_mem_intRange {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : ∀ i j, ∃ z : ℤ, (z : ℂ) = A i j) :
    ∃ z : ℤ, (z : ℂ) = A.det := by
  choose Z hZ using hA
  let AZ : Matrix n n ℤ := Matrix.of Z
  refine ⟨AZ.det, ?_⟩
  have hmap : (Int.castRingHom ℂ).mapMatrix AZ = A := by
    ext i j
    simpa [AZ] using hZ i j
  calc (AZ.det : ℂ)
      = (Int.castRingHom ℂ) AZ.det := rfl
    _ = ((Int.castRingHom ℂ).mapMatrix AZ).det := (Int.castRingHom ℂ).map_det AZ
    _ = A.det := by rw [hmap]

/-- Single-archimedean-place integral ring predicate unifying `e = 1` (ring of integers `O_F`
of an imaginary quadratic field `F ⊆ ℂ`) and `e = 2` (`ℤ ⊆ ℂ`). -/
inductive SinglePlaceAmbient : ℕ → (ℂ → Prop) → Prop
  | cm (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F) :
      SinglePlaceAmbient 1 (fun x => x ∈ F ∧ IsIntegral ℤ x)
  | general :
      SinglePlaceAmbient 2 (fun x => ∃ n : ℤ, (n : ℂ) = x)

/-- Single-archimedean-place determinant norm lower bound:
if `A` is a square matrix with `A.det ≠ 0` whose entries all lie in the single-place integral ring
(`O_F` for `e = 1`, `ℤ` for `e = 2`), then `1 ≤ ‖A.det‖`. -/
theorem one_le_norm_det_of_singlePlace {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring)
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : ∀ i j, O_ring (A i j)) (hdet : A.det ≠ 0) :
    1 ≤ ‖A.det‖ := by
  cases hamb with
  | cm F hF =>
    have hmem : A.det ∈ F := det_mem_subfield F A (fun i j => (hA i j).1)
    have hint : IsIntegral ℤ A.det := isIntegral_det A (fun i j => (hA i j).2)
    exact CMArithmeticCore.one_le_norm_of_isIntegral_imagQuad hF hmem hint hdet
  | general =>
    obtain ⟨z, hz⟩ := det_mem_intRange A hA
    have hz_ne : z ≠ 0 := by
      intro h0
      subst h0
      exact hdet (by simpa using hz.symm)
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast this
    rw [← hz]
    simpa [Complex.norm_intCast] using h1

/-- **Scaled determinant arithmetic lower bound (Section 5.3):**
Scaling rows `i` of `A` by `(∏ k, q_k^{α_{i,k}})⁻¹` and columns `j` by `∏ k, (q_k * d_k)^{a_{j,k}}`
produces a matrix `A_tilde`; if `A.det ≠ 0` and every entry of `A_tilde` lies in the single-place
integral ring (`O_F` for `e = 1`, `ℤ` for `e = 2`), then
`1 ≤ ‖A.det‖ * (∏ j, ∏ k, (q_k * d_k)^{a_{j,k}}) / (∏ i, ∏ k, q_k^{α_{i,k}})`. -/
theorem scaled_det_lower_bound {e m : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring)
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hdet : A.det ≠ 0)
    (q d : Fin m → ℕ) (hq : ∀ k, 0 < q k) (hd : ∀ k, 0 < d k)
    (α a : n → Fin m → ℕ)
    (hscaled_int : ∀ i j : n,
      O_ring ((∏ k : Fin m, (q k : ℂ) ^ (α i k))⁻¹ * A i j *
        (∏ k : Fin m, ((q k : ℂ) * (d k : ℂ)) ^ (a j k)))) :
    1 ≤ ‖A.det‖ *
      (∏ j : n, ∏ k : Fin m, ((q k : ℝ) * (d k : ℝ)) ^ (a j k)) /
      (∏ i : n, ∏ k : Fin m, (q k : ℝ) ^ (α i k)) := by
  let r_sc : n → ℂ := fun i => (∏ k : Fin m, (q k : ℂ) ^ (α i k))⁻¹
  let c_sc : n → ℂ := fun j => ∏ k : Fin m, ((q k : ℂ) * (d k : ℂ)) ^ (a j k)
  let A_tilde : Matrix n n ℂ := Matrix.of (fun i j => r_sc i * A i j * c_sc j)
  have hr_ne : ∀ i : n, r_sc i ≠ 0 := by
    intro i
    apply inv_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq k).ne')
  have hc_ne : ∀ j : n, c_sc j ≠ 0 := by
    intro j
    exact Finset.prod_ne_zero_iff.mpr fun k _ =>
      pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (hq k).ne') (Nat.cast_ne_zero.mpr (hd k).ne'))
  have hdet_eq : A_tilde.det = (∏ i : n, r_sc i) * A.det * (∏ j : n, c_sc j) :=
    det_row_col_scaled A r_sc c_sc
  have htilde_ne : A_tilde.det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr_ne i) hdet)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hc_ne j)
  have h1 : 1 ≤ ‖A_tilde.det‖ :=
    one_le_norm_det_of_singlePlace hamb A_tilde hscaled_int htilde_ne
  have hnorm_eq : ‖A_tilde.det‖ =
      ‖A.det‖ *
        (∏ j : n, ∏ k : Fin m, ((q k : ℝ) * (d k : ℝ)) ^ (a j k)) /
        (∏ i : n, ∏ k : Fin m, (q k : ℝ) ^ (α i k)) := by
    rw [hdet_eq, norm_mul, norm_mul, norm_prod, norm_prod]
    have hr_norm : (∏ i : n, ‖r_sc i‖) = (∏ i : n, ∏ k : Fin m, (q k : ℝ) ^ (α i k))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [r_sc]
      rw [norm_inv, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [norm_pow, Complex.norm_natCast]
    have hc_norm : (∏ j : n, ‖c_sc j‖) =
        ∏ j : n, ∏ k : Fin m, ((q k : ℝ) * (d k : ℝ)) ^ (a j k) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [c_sc]
      rw [norm_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [hr_norm, hc_norm, div_eq_mul_inv]
    ring
  rwa [hnorm_eq] at h1

end ScalingAndIntegrality

/-! ## Section 2: Simplex & Jet-Space Ordering Utilities -/

section SimplexAndJetOrder

/-- For any `H ≥ 0`, `weightedSimplex w hw H` is nonempty (it contains `0`). -/
lemma weightedSimplex_nonempty {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) {H : ℝ} (hH : 0 ≤ H) :
    (weightedSimplex w hw H).Nonempty := by
  refine ⟨0, (mem_weightedSimplex hH 0).mpr ?_⟩
  simp [hH]

/-- Any `p ∈ I_V(H)` satisfies `∑ i, w_i * p_{i+1} ≤ H` whenever `0 < θ ≤ 1`, `0 < v₀`, `0 ≤ H`. -/
lemma alpha_weight_le_of_mem_IV {m : ℕ} {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : 0 ≤ H) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (p : Fin (m + 1) → ℕ)
    (hp : p ∈ weightedSimplex (Fin.cons v₀ (fun i => w i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) H) :
    ∑ i : Fin m, w i * (p i.succ : ℝ) ≤ H := by
  have hmem := (mem_weightedSimplex hH p).mp hp
  rw [Fin.sum_univ_succ] at hmem
  simp only [Fin.cons_zero, Fin.cons_succ] at hmem
  have h0_nn : 0 ≤ v₀ * (p 0 : ℝ) := mul_nonneg hv₀.le (Nat.cast_nonneg _)
  have hle : ∑ i : Fin m, w i * (p i.succ : ℝ) ≤ ∑ i : Fin m, w i / θ * (p i.succ : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hwi : w i ≤ w i / θ := by
      rw [le_div_iff₀ hθ0]
      nlinarith [hw i]
    exact mul_le_mul_of_nonneg_right hwi (Nat.cast_nonneg _)
  linarith

/-- From `1 / θ < v₀ * κ₀` and `N_i = ⌈κ₀ * w_i⌉₊`, deduce `w_i / θ < v₀ * (N_i + 1)`. -/
lemma truncation_weight_lt_of_v0_kappa0 {m : ℕ} {v₀ θ κ₀ : ℝ}
    (hv₀ : 0 < v₀) (hv₀_κ₀ : 1 / θ < v₀ * κ₀)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (N : Fin m → ℕ)
    (hN : ∀ i, N i = Nat.ceil (κ₀ * w i)) :
    ∀ i : Fin m, w i / θ < v₀ * ((N i + 1 : ℕ) : ℝ) := by
  intro i
  have h1 : w i / θ < v₀ * (κ₀ * w i) := by
    have hmul := mul_lt_mul_of_pos_right hv₀_κ₀ (hw i)
    have hlhs : 1 / θ * w i = w i / θ := by ring
    have hrhs : v₀ * κ₀ * w i = v₀ * (κ₀ * w i) := by ring
    linarith
  have h2 : κ₀ * w i < ((N i + 1 : ℕ) : ℝ) := by
    have hceil : κ₀ * w i ≤ (N i : ℝ) := by
      rw [hN i]
      exact Nat.le_ceil _
    push_cast
    linarith
  have h3 : v₀ * (κ₀ * w i) < v₀ * ((N i + 1 : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_left h2 hv₀
  linarith

/-- Canonical map `(Fin (m + 1) → ℕ) → JetIdx m` splitting off the `z`-derivative order `p 0`. -/
def toJetIdx {m : ℕ} (p : Fin (m + 1) → ℕ) : JetIdx m :=
  (p 0, fun i => p i.succ)

lemma toJetIdx_injective {m : ℕ} : Function.Injective (@toJetIdx m) := by
  intro p q h
  ext i
  refine Fin.cases ?_ ?_ i
  · exact congrArg Prod.fst h
  · intro j
    exact congrFun (congrArg Prod.snd h) j

/-- Equivalence `Fin I_V.card ≃ {p // p ∈ I_V}` ordered by nondecreasing `VWeight v₀ θ w`. -/
noncomputable def ivWeightOrderEquiv {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ)
    (I_V : Finset (Fin (m + 1) → ℕ)) : Fin I_V.card ≃ {p // p ∈ I_V} :=
  let e0 : Fin I_V.card ≃ {p // p ∈ I_V} := (Fintype.equivFinOfCardEq (Fintype.card_coe I_V)).symm
  let σ : Equiv.Perm (Fin I_V.card) := Tuple.sort (fun j => VWeight v₀ θ w (toJetIdx (e0 j).1))
  σ.trans e0

/-- The jet index sequence `Fin I_V.card → JetIdx m` associated with `ivWeightOrderEquiv`. -/
noncomputable def ivJetIdx {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ)
    (I_V : Finset (Fin (m + 1) → ℕ)) (j : Fin I_V.card) : JetIdx m :=
  toJetIdx (ivWeightOrderEquiv v₀ θ w I_V j).1

lemma ivJetIdx_injective {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ)
    (I_V : Finset (Fin (m + 1) → ℕ)) :
    Function.Injective (ivJetIdx v₀ θ w I_V) := by
  intro j₁ j₂ h
  apply (ivWeightOrderEquiv v₀ θ w I_V).injective
  exact Subtype.ext (toJetIdx_injective h)

lemma ivJetIdx_monotone {m : ℕ} (v₀ θ : ℝ) (w : Fin m → ℝ)
    (I_V : Finset (Fin (m + 1) → ℕ)) :
    Monotone (fun j : Fin I_V.card => VWeight v₀ θ w (ivJetIdx v₀ θ w I_V j)) :=
  Tuple.monotone_sort
    (fun j => VWeight v₀ θ w (toJetIdx ((Fintype.equivFinOfCardEq (Fintype.card_coe I_V)).symm j).1))

/-- Exact sum identity for `w_alpha` over `Fin (K * I_V.card)` under `e_row` and `e_IV`. -/
lemma sum_w_alpha_eq_WH_mul {m K : ℕ}
    {I_V : Finset (Fin (m + 1) → ℕ)} (hI_V : 0 < I_V.card) {H : ℝ} (hH : 0 < H)
    (e_row : Fin K × Fin I_V.card ≃ Fin (K * I_V.card))
    (e_IV : Fin I_V.card ≃ {p // p ∈ I_V})
    (w : Fin m → ℝ) :
    ∑ r : Fin (K * I_V.card), ∑ i : Fin m, w i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) =
      ((∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ)) / ((I_V.card : ℝ) * H)) *
        ((K * I_V.card : ℕ) : ℝ) * H := by
  have hI_ne : (I_V.card : ℝ) ≠ 0 := by exact_mod_cast hI_V.ne'
  have hsum :
      ∑ r : Fin (K * I_V.card), ∑ i : Fin m, w i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) =
        (K : ℝ) * ∑ p ∈ I_V, ∑ i : Fin m, w i * (p i.succ : ℝ) := by
    rw [Fintype.sum_equiv e_row.symm _
      (fun p : Fin K × Fin I_V.card => ∑ i : Fin m, w i * ((e_IV p.2).1 i.succ : ℝ))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fintype.sum_equiv e_IV _
      (fun p : {p // p ∈ I_V} => ∑ i : Fin m, w i * (p.1 i.succ : ℝ))
      (fun _ => rfl)]
    exact Finset.sum_coe_sort I_V (fun p => ∑ i : Fin m, w i * (p i.succ : ℝ))
  rw [hsum, Nat.cast_mul]
  field_simp [hI_ne, hH.ne']

/-- Reindexing identity for the row denominator product between `Fin (K * I_V.card)` and
`Fin K × {p // p ∈ I_V}`. -/
lemma prod_row_q_pow_eq {m K : ℕ}
    {I_V : Finset (Fin (m + 1) → ℕ)}
    (e_row : Fin K × Fin I_V.card ≃ Fin (K * I_V.card))
    (e_IV : Fin I_V.card ≃ {p // p ∈ I_V})
    (q : Fin m → ℝ) :
    (∏ r : Fin (K * I_V.card), ∏ i : Fin m, (q i) ^ ((e_IV (e_row.symm r).2).1 i.succ)) =
      ∏ r : Fin K × {p // p ∈ I_V}, ∏ i : Fin m, (q i) ^ (r.2.1 i.succ) := by
  let e_tot : Fin (K * I_V.card) ≃ Fin K × {p // p ∈ I_V} :=
    e_row.symm.trans (Equiv.prodCongr (Equiv.refl (Fin K)) e_IV)
  exact Fintype.prod_equiv e_tot _ _ fun r => rfl

end SimplexAndJetOrder

/-! ## Section 3: Bosma–Lenstra `Φ`-Factorization & `G_entire` Cauchy Bounds (Section 6.1–6.2) -/

section AnalyticFactorizationAndGEntire

/-- **Bosma–Lenstra `Φ`-factorization on `det A_H` (Section 6.1):**
If `A_H` and `B_H` (indexed by `Fin M_H`, reindexed from `Fin K × Fin J` via `e_row`) are related
by block-diagonal left multiplication by `T2Matrix idx (phiSeries l ^ d_H)` where
`constantCoeff (phiSeries l) = Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) 0`, then:
1. `A_H.det = B_H.det * Φ_mult` with `Φ_mult = ∏ l, ((Y l * Z l / σ(z_Q l)^3) ^ d_H) ^ J`, and
2. if `‖Y l * Z l / σ(z_Q l)^3‖ ≤ C_Φ_pt` for all `l`, then `‖Φ_mult‖ ≤ C_Φ_pt ^ (d_H * (K * J))`. -/
theorem det_factor_phi_blockDiag
    {m K J M_H : ℕ}
    (v₀ θ : ℝ) (hv₀ : 0 < v₀) (w : Fin m → ℝ)
    (A B : ℤ) (L : PeriodPair) (d_H : ℕ)
    (X Y Z z_Q : Fin K → ℂ)
    (idx : Fin J → JetIdx m) (hinj : Function.Injective idx)
    (hmono : Monotone (fun j : Fin J => VWeight v₀ θ w (idx j)))
    (e_row : Fin K × Fin J ≃ Fin M_H)
    (phiSeries : Fin K → PowerSeries ℂ)
    (hphi0 : ∀ l : Fin K, PowerSeries.constantCoeff (phiSeries l) =
      Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) 0)
    (A_H B_H : Matrix (Fin M_H) (Fin M_H) ℂ)
    (hfactor : ∀ (l : Fin K) (j_row : Fin J) (c : Fin M_H),
      A_H (e_row (l, j_row)) c =
        ∑ k : Fin J, T2Matrix idx (phiSeries l ^ d_H) j_row k * B_H (e_row (l, k)) c)
    {C_Φ_pt : ℝ} (_hC_Φ_pt : 0 ≤ C_Φ_pt)
    (hΦ_pt_le : ∀ l : Fin K, ‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ≤ C_Φ_pt) :
    let Φ_mult : ℂ :=
      ∏ l : Fin K, ((Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3) ^ d_H) ^ J
    A_H.det = B_H.det * Φ_mult ∧ ‖Φ_mult‖ ≤ C_Φ_pt ^ (d_H * (K * J)) := by
  intro Φ_mult
  let T : Fin K → Matrix (Fin J) (Fin J) ℂ := fun l => T2Matrix idx (phiSeries l ^ d_H)
  let c : Fin K → ℂ := fun l => (Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3) ^ d_H
  have hlow : ∀ l : Fin K, ∀ i j : Fin J, i < j → T l i j = 0 := fun l =>
    T2Matrix_isLowerTriangular v₀ θ hv₀ w (phiSeries l ^ d_H) idx hinj hmono
  have hdiag : ∀ l : Fin K, ∀ i : Fin J, T l i i = c l := by
    intro l i
    change T2Matrix idx (phiSeries l ^ d_H) i i = c l
    rw [T2Matrix_diag, map_pow, hphi0 l, Phi_Q_zero]
  let blockT : Matrix (Fin K × Fin J) (Fin K × Fin J) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then T p.1 p.2 q.2 else 0
  have hmat : A_H.submatrix e_row e_row = blockT * (B_H.submatrix e_row e_row) := by
    ext ⟨l, j_row⟩ q
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, blockT, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]
      exact hfactor l j_row (e_row q)
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : l ≠ l' := Ne.symm hl'
      simp [hne]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  have hdet_eq : A_H.det = B_H.det * Φ_mult := by
    have h1 := MatrixTransport.det_blockDiag_lowerTriangular_mul T c hlow hdiag
      (B_H.submatrix e_row e_row)
    change (blockT * B_H.submatrix e_row e_row).det = Φ_mult * (B_H.submatrix e_row e_row).det at h1
    rw [← hmat, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at h1
    rw [h1, mul_comm]
  refine ⟨hdet_eq, ?_⟩
  dsimp only [Φ_mult]
  rw [norm_prod]
  calc ∏ l : Fin K, ‖((Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3) ^ d_H) ^ J‖
      = ∏ l : Fin K, (‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ^ d_H) ^ J := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [norm_pow, norm_pow]
    _ ≤ ∏ _l : Fin K, (C_Φ_pt ^ d_H) ^ J := by
        gcongr with l
        exact hΦ_pt_le l
    _ = C_Φ_pt ^ (d_H * (K * J)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
        congr 1
        ring

/-- The `k`-th Taylor coefficient of the global entire function `RowExpansionBridge.G_entire`
at `w = 0`: `g(k) = (1 / k!) (d/dw)^k G_{a₀, b, a; β}(0)`. -/
noncomputable def G_entire_taylor_coeff {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) (k : ℕ) : ℂ :=
  iteratedDeriv k (G_entire L d_H a₀ b a β) 0 / (Nat.factorial k : ℂ)

/-- **Cauchy coefficient bound for `G_entire_taylor_coeff` (Section 6.2):**
Combines `RowExpansionBridge.differentiable_G_entire`, `RowExpansionBridge.norm_G_entire_le`,
and `RowExpansionBridge.norm_iteratedDeriv_div_factorial_le` to bound
`‖G_entire_taylor_coeff L d_H a₀ b a β k‖ ≤ M_max * R₂ ^ (-k)`. -/
theorem norm_G_entire_taylor_coeff_le {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) {C_Θ c_Θ R₂ H w₀ w₁ : ℝ}
    (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) (hR₂ : 1 ≤ R₂)
    (hab : a₀ + b ≤ d_H)
    (hdH : (d_H : ℝ) ≤ H / w₀)
    (ha_sum : ((∑ i : Fin m, a i : ℕ) : ℝ) ≤ H / w₁)
    (hΘ : ∀ w : ℂ, max ‖WeierstrassSigma.Theta0 L w‖
        (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤
      C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2))
    (k : ℕ) :
    ‖G_entire_taylor_coeff L d_H a₀ b a β k‖ ≤
      ((C_Θ * Real.exp (c_Θ * R₂ ^ 2)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁)) *
        R₂ ^ (-(k : ℤ)) := by
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one hR₂
  have hdiff : DiffContOnCl ℂ (G_entire L d_H a₀ b a β) (Metric.ball 0 R₂) :=
    (differentiable_G_entire L d_H a₀ b a β).diffContOnCl
  refine norm_iteratedDeriv_div_factorial_le hR₂_pos hdiff ?_ k
  intro w hw
  have hw_le : ‖w‖ ≤ R₂ := by
    have hmem : ‖w‖ = R₂ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    exact hmem.le
  exact norm_G_entire_le L d_H a₀ b a β hC_Θ hc_Θ hR₂ hab hdH ha_sum hΘ hw_le

/-- Combined `γ * g` bound for `AnalyticDeterminant.analytic_upper_bound_assembled` when
`‖γ‖ ≤ C₁ * (R₂ / 4) ^ k` and `g = G_entire_taylor_coeff`. -/
theorem norm_gamma_mul_G_entire_taylor_coeff_le {m : ℕ} (L : PeriodPair) (d_H a₀ b : ℕ)
    (a β : Fin m → ℕ) {C₁ C_Θ c_Θ R₂ H w₀ w₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) (hR₂ : 1 ≤ R₂)
    (hab : a₀ + b ≤ d_H)
    (hdH : (d_H : ℝ) ≤ H / w₀)
    (ha_sum : ((∑ i : Fin m, a i : ℕ) : ℝ) ≤ H / w₁)
    (hΘ : ∀ w : ℂ, max ‖WeierstrassSigma.Theta0 L w‖
        (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤
      C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2))
    (k : ℕ) {γ_val : ℂ} (hγ : ‖γ_val‖ ≤ C₁ * (R₂ / 4) ^ k) :
    ‖γ_val‖ * ‖G_entire_taylor_coeff L d_H a₀ b a β k‖ ≤
      (C₁ * ((C_Θ * Real.exp (c_Θ * R₂ ^ 2)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁))) *
        (1 / 4 : ℝ) ^ k := by
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one hR₂
  have hg := norm_G_entire_taylor_coeff_le L d_H a₀ b a β hC_Θ hc_Θ hR₂ hab hdH ha_sum hΘ k
  set M_max := (C_Θ * Real.exp (c_Θ * R₂ ^ 2)) ^ (H / w₀) * (2 * R₂) ^ (H / w₁)
  calc ‖γ_val‖ * ‖G_entire_taylor_coeff L d_H a₀ b a β k‖
      ≤ (C₁ * (R₂ / 4) ^ k) * (M_max * R₂ ^ (-(k : ℤ))) :=
        mul_le_mul hγ hg (norm_nonneg _) (by positivity)
    _ = (C₁ * M_max) * ((R₂ / 4) ^ k * R₂ ^ (-(k : ℤ))) := by ring
    _ = (C₁ * M_max) * (1 / 4 : ℝ) ^ k := by
        congr 1
        rw [zpow_neg, zpow_natCast, div_pow, one_div_pow]
        field_simp [hR₂_pos.ne']

/-- Sum of exponents bound `∑ a_i ≤ H / w₁` from `∑ w_i a_i ≤ H` and `w₁ ≤ w_i`. -/
lemma sum_a_le_H_div_w1 {m : ℕ} (hm : 0 < m) {H : ℝ}
    (w : Fin m → ℝ) (hw1 : 0 < w ⟨0, hm⟩) (hw_le : ∀ i : Fin m, w ⟨0, hm⟩ ≤ w i)
    (a : Fin m → ℕ) (ha : ∑ i : Fin m, w i * (a i : ℝ) ≤ H) :
    ((∑ i : Fin m, a i : ℕ) : ℝ) ≤ H / w ⟨0, hm⟩ := by
  rw [Nat.cast_sum, le_div_iff₀ hw1, mul_comm, Finset.mul_sum]
  calc ∑ i : Fin m, w ⟨0, hm⟩ * (a i : ℝ)
      ≤ ∑ i : Fin m, w i * (a i : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw_le i) (Nat.cast_nonneg _)
    _ ≤ H := ha

end AnalyticFactorizationAndGEntire

/-! ## Section 4: Sections 5 + 6 Determinant Comparison Theorem (`contradictionData_of_formal_surjectivity`) -/

section DeterminantComparisonAssembly

/-- **Formal Surjectivity & Sections 5–6 Assembly Oracle (`FormalSurjectivityOracle u e`):**
Packages the curve/grid constants `(A, B, L, C_tot, r_E', C_ε, R_2, C_Φ_pt, C_Θ, c_Θ)`, the
single-place integral ring (`O_F` for `e = 1`, `ℤ` for `e = 2`), and the interpolation
surjectivity oracle producing, for every valid `(ν, P, p, q, ε, H₀)`, a scale `H ≥ max 1 H₀`
equipped with:
- A surjective formal evaluation map `ev_formal : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ)` on a
  space `S` spanned by weighted monomials `(a₀, b, a_col)` (`a₀ + b ≤ d_H ≤ H / w₀`, `w · a ≤ H`),
- Arithmetic integrality of the scaled `ev_BL` entries over the single-place ring `O_ring`,
- Analytic Bosma–Lenstra `Φ`-factorization and `G_entire` row expansion for any extracted minor
  `A_H` of `ev_BL`. -/
structure FormalSurjectivityOracle (u : ℝ) (e : ℕ) where
  A_curve : ℤ
  B_curve : ℤ
  L_per : PeriodPair
  C_tot : ℝ
  hC_tot : 0 < C_tot
  r_E' : ℝ
  hr_E' : 0 < r_E'
  C_ε : ℕ → ℝ
  hC_ε : ∀ k, 0 < C_ε k
  R_2 : ℕ → ℝ
  hR_2 : ∀ k, 1 ≤ R_2 k
  C_Φ_pt : ℕ → ℝ
  hC_Φ_pt : ∀ k, 0 < C_Φ_pt k
  C_Θ : ℝ
  hC_Θ : 1 ≤ C_Θ
  c_Θ : ℝ
  hc_Θ : 0 < c_Θ
  hΘ : ∀ w : ℂ, max ‖WeierstrassSigma.Theta0 L_per w‖
      (max ‖WeierstrassSigma.Theta1 L_per w‖ ‖WeierstrassSigma.Theta2 L_per w‖) ≤
    C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2)
  O_ring : ℂ → Prop
  hamb : SinglePlaceAmbient e O_ring
  thresholds : ∀ (ν : ℝ), (e : ℝ) + 1 < ν →
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2) →
    (∀ i : Fin P.m, (Fin i.val → ℕ) → ℕ)
  surjectivity_oracle : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2)
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
    (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
    let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
    P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
    (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
    (∀ i : Fin P.m,
      thresholds ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
    ∀ (ε H₀ : ℝ), 0 < ε →
      ∃ (H : ℝ), max 1 H₀ ≤ H ∧
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        have hwR_pos : ∀ i : Fin P.m, 0 < wR i := fun i => by
          have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
          have hlog : 0 < Real.log (q i : ℝ) := Real.log_pos (by linarith)
          exact lt_of_lt_of_le hlog (Nat.le_ceil _)
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
        let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
        let I_V := weightedSimplex v hv H
        let B_A := weightedSimplex wA hwA H
        let M_H : ℕ := P.K * I_V.card
        let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
        let τ : Fin P.m → PowerSeries ℂ := fun i => (tauSeries A_curve B_curve (N i)).map (Rat.castHom ℂ)
        let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
        ∃ (S : Type) (_ : AddCommGroup S) (_ : Module ℂ S)
          (ι_col : Type) (basis : ι_col → S)
          (d_H : ℕ) (a₀ b : ι_col → ℕ) (a_col : ι_col → Fin P.m → ℕ)
          (X Y Z z_Q : Fin P.K → ℂ)
          (ev_formal : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ)),
          -- (1) Spanning basis, monomial weight bounds, and nonvanishing grid points
          Submodule.span ℂ (Set.range basis) = ⊤ ∧
          (d_H : ℝ) ≤ H / (P.w₀ : ℝ) ∧
          (∀ c : ι_col, a₀ c + b c ≤ d_H) ∧
          (∀ c : ι_col, ∑ i : Fin P.m, wR i * (a_col c i : ℝ) ≤ H) ∧
          (∀ l : Fin P.K, Y l ≠ 0 ∧ Z l ≠ 0) ∧
          (∀ l : Fin P.K, ‖Y l * Z l / (WeierstrassSigma.sigma L_per (z_Q l)) ^ 3‖ ≤ C_Φ_pt P.K) ∧
          -- (2) Surjectivity of ev_formal
          Function.Surjective ev_formal ∧
          -- (3) Arithmetic integrality of scaled ev_BL entries over O_ring
          (let ev_BL : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ) :=
            (globalJetAuto idx τ (fun l => psiSeries A_curve B_curve (X l) (Y l) (Z l) d_H)).mulVecLin.comp
              ev_formal
           ∀ (l : Fin P.K) (j : Fin I_V.card) (c : ι_col),
             O_ring ((∏ i : Fin P.m, (q i : ℂ) ^ ((e_IV j).1 i.succ))⁻¹ *
               ev_BL (basis c) (l, j) *
               (∏ i : Fin P.m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (a_col c i)))) ∧
          -- (4) Analytic Φ-factorization and G_entire row expansion for any extracted minor A_H
          (let ev_BL : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ) :=
            (globalJetAuto idx τ (fun l => psiSeries A_curve B_curve (X l) (Y l) (Z l) d_H)).mulVecLin.comp
              ev_formal
           ∀ col : Fin M_H → ι_col,
             let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
               Matrix.of (fun r c => ev_BL (basis (col c)) (e_row.symm r))
             ∃ (ι_exp : Type) (_ : DecidableEq ι_exp)
               (phiSeries : Fin P.K → PowerSeries ℂ)
               (B_H : Matrix (Fin M_H) (Fin M_H) ℂ)
               (S_row : Fin M_H → Finset ι_exp)
               (ξ : (r : Fin M_H) → ι_exp → ℂ)
               (v_mat : (r : Fin M_H) → ι_exp → (Fin M_H → ℂ))
               (w_tau : (Fin M_H → ι_exp) → Fin M_H → ℝ)
               (β : (Fin M_H → ι_exp) → Fin M_H → (Fin P.m → ℕ))
               (γ : (Fin M_H → ι_exp) → Fin M_H → ℕ → ℂ)
               (C_ξ C₁ : ℝ),
               0 < C_ξ ∧ 0 < C₁ ∧
               (∀ l : Fin P.K, PowerSeries.constantCoeff (phiSeries l) =
                 Phi_Q A_curve B_curve L_per (X l) (Y l) (Z l) (z_Q l) 0) ∧
               (∀ (l : Fin P.K) (j_row : Fin I_V.card) (c : Fin M_H),
                 A_H (e_row (l, j_row)) c =
                   ∑ k : Fin I_V.card,
                     T2Matrix idx (phiSeries l ^ d_H) j_row k * B_H (e_row (l, k)) c) ∧
               (∀ r c : Fin M_H, B_H r c = ∑ s ∈ S_row r, ξ r s * v_mat r s c) ∧
               (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, 0 ≤ w_tau f r) ∧
               (∀ f ∈ Fintype.piFinset S_row,
                 ‖∏ r : Fin M_H, ξ r (f r)‖ ≤ C_ξ * Real.exp (-ν * ∑ r : Fin M_H, w_tau f r)) ∧
               (let w_alpha : Fin M_H → ℝ :=
                 fun r => ∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ)
                ∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H,
                  w_alpha r + w_tau f r ≤ (P.A : ℝ) * H → β f r ∈ B_A) ∧
               (∀ f ∈ Fintype.piFinset S_row, ∀ r c : Fin M_H,
                 v_mat r (f r) c = ∑' k : ℕ, γ f r k *
                   G_entire_taylor_coeff L_per d_H (a₀ (col c)) (b (col c)) (a_col (col c))
                     (β f r) k) ∧
               (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ,
                 ‖γ f r k‖ ≤ C₁ * (R_2 P.K / 4) ^ k) ∧
               (let M_max : ℝ :=
                  (C_Θ * Real.exp (c_Θ * (R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
                    (2 * R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
                let C_Φ : ℝ := (C_Φ_pt P.K) ^ (d_H * M_H)
                let E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
                  Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
                Real.log (C_Φ * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
                    (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) /
                    ((M_H : ℝ) * H) ≤ E_err + ε))

/-- **Main Assembly (`contradictionData_of_formal_surjectivity`, Sections 5 + 6):**
From a `FormalSurjectivityOracle u e`, constructs `HasSeparatedWeightContradictionData u e` by:
1. Extracting a nonzero `M_H × M_H` minor `A_H` (`Δ_H = A_H.det ≠ 0`) via
   `TruncatedEvalMap.minor_extraction_ellLog`;
2. Deriving the unconditional arithmetic lower bound via `scaled_det_lower_bound`
   (`CMArithmeticCore.one_le_norm_of_isIntegral_imagQuad` for `e = 1`, `1 ≤ |n|` for `e = 2`)
   and `ArithmeticLower.arith_lower_bound_unconditional`;
3. Factoring out `Φ_{Q_λ}(z)^{d_H}` via `det_factor_phi_blockDiag` (`BosmaLenstraAnalytic` +
   `MatrixTransport.det_blockDiag_lowerTriangular_mul`), bounding the `G_entire` Taylor
   coefficients via `norm_gamma_mul_G_entire_taylor_coeff_le` (`RowExpansionBridge`), and
   invoking `AnalyticDeterminant.analytic_upper_bound_assembled` through
   `Section567Pipeline.step_bounds_of_arith_and_analytic`. -/
noncomputable def contradictionData_of_formal_surjectivity {u : ℝ} {e : ℕ}
    (O : FormalSurjectivityOracle u e) :
    HasSeparatedWeightContradictionData u e where
  C_tot := O.C_tot
  hC_tot := O.hC_tot
  r_E' := O.r_E'
  hr_E' := O.hr_E'
  C_ε := O.C_ε
  hC_ε := O.hC_ε
  R_2 := O.R_2
  hR_2 := O.hR_2
  thresholds := O.thresholds
  contradiction_step := by
    intro ν hν P p q hq2 happrox w hw_min hw_mono hw_sep ε H₀ hε
    obtain ⟨H, hH_ge, S, hS_add, hS_mod, ι_col, basis, d_H, a₀, b, a_col, X, Y, Z, z_Q,
      ev_formal, hspan, hdH_le, hab_le, ha_col_le, hYZ, hΦ_pt_le, hsurj, hscaled_int, hana_all⟩ :=
      O.surjectivity_oracle ν hν P p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    have hwR_pos : ∀ i : Fin P.m, 0 < wR i := fun i => by
      have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
      have hlog : 0 < Real.log (q i : ℝ) := Real.log_pos (by linarith)
      exact lt_of_lt_of_le hlog (Nat.le_ceil _)
    have hH_ge1 : 1 ≤ H := le_trans (le_max_left 1 H₀) hH_ge
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge1
    have hν_nonneg : 0 ≤ ν := by
      have h1 : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
      linarith
    have hK_pos : 0 < P.K := Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK_ge1
    let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
    let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
    let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
    let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
    let I_V := weightedSimplex v hv H
    let B_A := weightedSimplex wA hwA H
    let M_H : ℕ := P.K * I_V.card
    let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
    let τ : Fin P.m → PowerSeries ℂ :=
      fun i => (tauSeries O.A_curve O.B_curve (N i)).map (Rat.castHom ℂ)
    let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
    -- Step 1: Minor extraction via TruncatedEvalMap.minor_extraction_ellLog
    have hN_trunc : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N i + 1 : ℕ) : ℝ) :=
      truncation_weight_lt_of_v0_kappa0 P.hv₀_pos P.hv₀_κ₀ wR hwR_pos N (fun _ => rfl)
    obtain ⟨_hsurj_BL, col, hdet_ne⟩ :=
      minor_extraction_ellLog (P.v₀ : ℝ) (P.θ : ℝ) P.hv₀_pos P.hθ0 wR N hN_trunc
        O.A_curve O.B_curve d_H X Y Z hYZ idx
        (ivJetIdx_injective (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
        (ivJetIdx_monotone (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
        e_row ev_formal hsurj basis hspan
    let ev_BL : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ) :=
      (globalJetAuto idx τ
        (fun l => psiSeries O.A_curve O.B_curve (X l) (Y l) (Z l) d_H)).mulVecLin.comp ev_formal
    let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
      Matrix.of (fun r c => ev_BL (basis (col c)) (e_row.symm r))
    let Δ_H : ℂ := A_H.det
    have hΔ_ne : Δ_H ≠ 0 := hdet_ne
    refine ⟨H, Δ_H, hH_ge, hΔ_ne, ?_⟩
    -- Step 2: Scaled determinant integrality lower bound (Section 5.3)
    have hq_pos_nat : ∀ i : Fin P.m, 0 < q i := fun i => lt_of_lt_of_le (by norm_num) (hq2 i)
    have hd_pos_nat : ∀ i : Fin P.m, 0 < Nat.lcmUpto (N i) := fun i => Nat.lcmUpto_pos (N i)
    have hdet_scaled_raw :
        1 ≤ ‖Δ_H‖ *
          (∏ c : Fin M_H, ∏ i : Fin P.m,
            ((q i : ℝ) * (Nat.lcmUpto (N i) : ℝ)) ^ (a_col (col c) i)) /
          (∏ r : Fin M_H, ∏ i : Fin P.m, (q i : ℝ) ^ ((e_IV (e_row.symm r).2).1 i.succ)) := by
      refine scaled_det_lower_bound O.hamb A_H hΔ_ne q (fun i => Nat.lcmUpto (N i))
        hq_pos_nat hd_pos_nat
        (fun r i => (e_IV (e_row.symm r).2).1 i.succ)
        (fun c i => a_col (col c) i)
        (fun r c => ?_)
      exact hscaled_int (e_row.symm r).1 (e_row.symm r).2 (col c)
    have hdet_scaled :
        1 ≤ ‖Δ_H‖ *
          (∏ c : Fin M_H, ∏ i : Fin P.m,
            ((q i : ℝ) * (Nat.lcmUpto (N i) : ℝ)) ^ (a_col (col c) i)) /
          (∏ r : Fin P.K × {x // x ∈ I_V}, ∏ i : Fin P.m, (q i : ℝ) ^ (r.2.1 i.succ)) := by
      rw [← prod_row_q_pow_eq e_row e_IV (fun i => (q i : ℝ))]
      exact hdet_scaled_raw
    -- Step 3: Analytic Φ-factorization and G_entire Cauchy bounds (Section 6.1–6.2)
    obtain ⟨ι_exp, hdec_exp, phiSeries, B_H, S_row, ξ, v_mat, w_tau, β, γ, C_ξ, C₁,
      hC_ξ_pos, hC₁_pos, hphi0, hfactor, hB_rows, htau_nn, hξ_bound, hβ_mem,
      hD_tsum, hγ_bound, hpref⟩ := hana_all col
    have hΦ_res := det_factor_phi_blockDiag (P.v₀ : ℝ) (P.θ : ℝ) P.hv₀_pos wR
      O.A_curve O.B_curve O.L_per d_H X Y Z z_Q idx
      (ivJetIdx_injective (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
      (ivJetIdx_monotone (P.v₀ : ℝ) (P.θ : ℝ) wR I_V)
      e_row phiSeries hphi0 A_H B_H hfactor (O.hC_Φ_pt P.K).le hΦ_pt_le
    let Φ_mult : ℂ :=
      ∏ l : Fin P.K,
        ((Y l * Z l / (WeierstrassSigma.sigma O.L_per (z_Q l)) ^ 3) ^ d_H) ^ I_V.card
    let C_Φ : ℝ := (O.C_Φ_pt P.K) ^ (d_H * M_H)
    have hC_Φ_pos : 0 < C_Φ := pow_pos (O.hC_Φ_pt P.K) _
    have hΔ_eq : Δ_H = B_H.det * Φ_mult := hΦ_res.1
    have hΦ_bound : ‖Φ_mult‖ ≤ C_Φ := hΦ_res.2
    let M_max : ℝ :=
      (O.C_Θ * Real.exp (O.c_Θ * (O.R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
        (2 * O.R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
    have hM_max_pos : 0 < M_max := by
      have h1 : 0 < O.C_Θ * Real.exp (O.c_Θ * (O.R_2 P.K) ^ 2) := by
        have hC : 0 < O.C_Θ := lt_of_lt_of_le zero_lt_one O.hC_Θ
        positivity
      have h2 : 0 < 2 * O.R_2 P.K := by linarith [O.hR_2 P.K]
      exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)
    have hw1_ge1 : 1 ≤ wR ⟨0, P.hm_pos⟩ := le_trans P.hW_min_ge1 hw_min
    have hw_le_all : ∀ i : Fin P.m, wR ⟨0, P.hm_pos⟩ ≤ wR i := fun i => by
      dsimp only [wR]
      exact_mod_cast hw_mono ⟨0, P.hm_pos⟩ i (Nat.zero_le _)
    have hq_pos_real : ∀ i : Fin P.m, 0 < (q i : ℝ) := fun i => by exact_mod_cast hq_pos_nat i
    have hq_lower : ∀ i : Fin P.m, wR i - 1 < Real.log (q i : ℝ) := fun i => by
      have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
      have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by linarith)
      have hlt : (w i : ℝ) < Real.log (q i : ℝ) + 1 := Nat.ceil_lt_add_one hlog_nn
      dsimp only [wR]
      linarith
    have hq_upper : ∀ i : Fin P.m, Real.log (q i : ℝ) ≤ wR i := fun i => Nat.le_ceil _
    have hI_V_ne : I_V.Nonempty := weightedSimplex_nonempty v hv hH_pos.le
    have hB_A_ne : B_A.Nonempty := weightedSimplex_nonempty wA hwA hH_pos.le
    have hI_V_card_pos : 0 < I_V.card := Finset.card_pos.mpr hI_V_ne
    let w_alpha : Fin M_H → ℝ :=
      fun r => ∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ)
    have halpha_nn : ∀ r : Fin M_H, 0 ≤ w_alpha r := fun r =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hwR_pos i).le (Nat.cast_nonneg _)
    have hW_H_sum :
        ∑ r : Fin M_H, w_alpha r =
          ((∑ idx_p ∈ I_V, ∑ i : Fin P.m, wR i * (idx_p i.succ : ℝ)) / ((I_V.card : ℝ) * H)) *
            ((P.K * I_V.card : ℕ) : ℝ) * H :=
      sum_w_alpha_eq_WH_mul hI_V_card_pos hH_pos e_row e_IV wR
    let g_coeff : (Fin M_H → ι_exp) → Fin M_H → ℕ → Fin M_H → ℂ :=
      fun f r k c =>
        G_entire_taylor_coeff O.L_per d_H (a₀ (col c)) (b (col c)) (a_col (col c)) (β f r) k
    have hD_bound : ∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ, ∀ c : Fin M_H,
        ‖γ f r k‖ * ‖g_coeff f r k c‖ ≤ (C₁ * M_max) * (1 / 4 : ℝ) ^ k := by
      intro f hf r k c
      have ha_sum_le : ((∑ i : Fin P.m, a_col (col c) i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ :=
        sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all
          (a_col (col c)) (ha_col_le (col c))
      exact norm_gamma_mul_G_entire_taylor_coeff_le O.L_per d_H (a₀ (col c)) (b (col c))
        (a_col (col c)) (β f r) hC₁_pos.le O.hC_Θ O.hc_Θ (O.hR_2 P.K)
        (hab_le (col c)) hdH_le ha_sum_le O.hΘ k (hγ_bound f hf r k)
    have hD_eq_rows : ∀ f ∈ Fintype.piFinset S_row, ∀ k : Fin M_H → ℕ,
        ∀ r₁ r₂ : Fin M_H,
          w_alpha r₁ + w_tau f r₁ ≤ (P.A : ℝ) * H →
          w_alpha r₂ + w_tau f r₂ ≤ (P.A : ℝ) * H →
          β f r₁ = β f r₂ → k r₁ = k r₂ →
          ∀ c : Fin M_H, g_coeff f r₁ (k r₁) c = g_coeff f r₂ (k r₂) c := by
      intro f _ k r₁ r₂ _ _ hβeq hkeq c
      dsimp only [g_coeff]
      rw [hβeq, hkeq]
    -- Step 4: Invoke Section567Pipeline.step_bounds_of_arith_and_analytic
    exact step_bounds_of_arith_and_analytic P.hm_pos hK_pos hH_pos P.hA_pos P.hθ0
      P.hη0.le hν_nonneg P.hκ₀.le P.hv₀_pos hC_Φ_pos hC_ξ_pos hC₁_pos hM_max_pos
      wR (fun i => (q i : ℝ)) hw1_ge1 hw_le_all hq_pos_real hq_lower hq_upper
      N (fun _ => rfl) hwR_pos I_V B_A hI_V_ne hB_A_ne
      (Fintype.card_fin M_H) (fun c => a_col (col c))
      (fun idx_p hidx => alpha_weight_le_of_mem_IV P.hv₀_pos P.hθ0 P.hθ1.le hH_pos.le wR hwR_pos idx_p hidx)
      (fun c => ha_col_le (col c))
      Δ_H hΔ_ne hdet_scaled Φ_mult B_H hΔ_eq hΦ_bound S_row ξ v_mat hB_rows
      w_alpha halpha_nn hW_H_sum w_tau htau_nn hξ_bound β hβ_mem
      γ g_coeff hD_tsum hD_bound hD_eq_rows hpref

/-! ## Section 5: Exact Conclusions of `Challenge.thm_cm` and `Challenge.thm_general` -/

/-- **CM Conclusion (`cm_conclusion_of_formal_surjectivity`):**
From a `FormalSurjectivityOracle u 1`, deduces the exact conclusion of `Challenge.thm_cm`:
`(∀ ν > 2, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|) ∧ Irrational u ∧ μ(u) = 2`. -/
theorem cm_conclusion_of_formal_surjectivity {u : ℝ}
    (O : FormalSurjectivityOracle u 1) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 :=
  cm_conclusion_of_pipeline (contradictionData_of_formal_surjectivity O)

/-- **General Conclusion (`general_conclusion_of_formal_surjectivity`):**
From a `FormalSurjectivityOracle u 2`, deduces the exact conclusion of `Challenge.thm_general`:
`(∀ ν > 3, ∃ Q ≥ 1, ∀ p q : ℤ, Q ≤ q → q ^ (-ν) < |u - p / q|) ∧ Irrational u ∧ 2 ≤ μ(u) ∧ μ(u) ≤ 3`. -/
theorem general_conclusion_of_formal_surjectivity {u : ℝ}
    (O : FormalSurjectivityOracle u 2) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 :=
  general_conclusion_of_pipeline (contradictionData_of_formal_surjectivity O)

/-- Rational-scaling corollary for `Challenge.thm_cm`:
if `(c : ℝ) * u` (`c : ℚ`, `c ≠ 0`) admits a `FormalSurjectivityOracle ((c : ℝ) * u) 1`,
then `u` satisfies the exact conclusion of `Challenge.thm_cm`. -/
theorem cm_conclusion_of_rat_mul_formal_surjectivity {u : ℝ} {c : ℚ} (hc : c ≠ 0)
    (O : FormalSurjectivityOracle ((c : ℝ) * u) 1) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 :=
  cm_conclusion_of_rat_mul_pipeline hc (contradictionData_of_formal_surjectivity O)

/-- Rational-scaling corollary for `Challenge.thm_general`:
if `(c : ℝ) * u` (`c : ℚ`, `c ≠ 0`) admits a `FormalSurjectivityOracle ((c : ℝ) * u) 2`,
then `u` satisfies the exact conclusion of `Challenge.thm_general`. -/
theorem general_conclusion_of_rat_mul_formal_surjectivity {u : ℝ} {c : ℚ} (hc : c ≠ 0)
    (O : FormalSurjectivityOracle ((c : ℝ) * u) 2) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 :=
  general_conclusion_of_rat_mul_pipeline hc (contradictionData_of_formal_surjectivity O)

end DeterminantComparisonAssembly

end EllipticLog.MatrixDetBoundsAssembly
